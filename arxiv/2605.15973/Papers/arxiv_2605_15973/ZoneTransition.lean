module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.Characteristic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Explicit Zone Transition Matrices and Real-Axis Discriminant Regimes

Closed-form representations of the `2 × 2` zone transition matrices `M_i(λ) = exp(F_i(λ))`, the
real-`λ` discriminant roots `λ_{i,1}, λ_{i,2}` and the three real-`λ` root regimes (complex
conjugate roots, repeated real root, and distinct real roots), and reality of `M_i(λ)`, `C(λ)`,
and `Δ(λ)` on the real axis (`arXiv:2605.15973`, Appendix A.1).

## Main declarations

* **Complex closed-form `M_i(λ)`**: `fundamentalMatrix_eq_of_ne`, `fundamentalMatrix_eq_of_eq`.
* **Real-`λ` discriminant roots and regimes**: `zoneAlphaReal`, `zoneBetaReal`, `zoneRealA`,
  `zonePhiA`, `zoneScaledDiscReal`, `zoneDiscRoot1`, `zoneDiscRoot2`, `four_mul_zoneScaledDiscReal`,
  `zoneScaledDiscReal_eq_mul_roots`, `zoneDiscRoot1_lt_zero`, `zoneDiscRoot2_nonpos`,
  `zoneDiscRoot2_eq_zero_iff`, `zoneDiscRoot1_lt_zoneDiscRoot2`, `zoneEigenvalue_case1_iff`,
  `zoneEigenvalue_case2_iff`, `zoneEigenvalue_case3_iff`.
* **Real transition matrices, return map, and `Δ(λ)`**: `fundamentalMatrixReal`,
  `returnMatrixReal`, `charDeltaReal`, `fundamentalMatrixReal_map_ofReal`,
  `returnMatrixReal_map_ofReal`, `ofReal_charDeltaReal`,
  `hasRealEigenvalue_iff_charDeltaReal_eq_zero`, `zoneRealBImag`, `zoneRealB`,
  `fundamentalMatrixReal_eq_case1`, `fundamentalMatrixReal_eq_case2`,
  `fundamentalMatrixReal_eq_case3`.

## Source correspondence

* Appendix A.1, `\eqref{eq:Mi}`, `\eqref{eq:phiji}`, `\eqref{eq:Mi3}`:
  `fundamentalMatrix_eq_of_ne`, `fundamentalMatrix_eq_of_eq`, `zoneDiscRoot1`, `zoneDiscRoot2`,
  `zoneEigenvalue_case1_iff`, `zoneEigenvalue_case2_iff`, `zoneEigenvalue_case3_iff`,
  `fundamentalMatrixReal_eq_case1`, `fundamentalMatrixReal_eq_case2`,
  `fundamentalMatrixReal_eq_case3`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator Topology

/-! ### 1. Matrix Exponential Uniqueness and Closed-Form `M_i(λ)` -/

private noncomputable def modalEntryCLM (r c : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun B ↦ by change ‖B r c‖ ≤ 1 * ‖B‖; simpa using Matrix.norm_apply_le_linfty_opNorm B r c

private lemma hasDerivAt_neg_exp_smul_entry (F : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (r c : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • F) r c)
      (-((NormedSpace.exp ((-t) • F) * F) r c)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • F) r c)
      ((NormedSpace.exp ((-t) • F) * F) r c) (-t) :=
    (modalEntryCLM r c).hasFDerivAt.comp_hasDerivAt (-t) (hasDerivAt_exp_smul_const F (-t))
  have hlin : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
  have hc := h1.scomp t hlin
  exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

private lemma eq_exp_smul_of_hasDerivAt (F : Matrix (Fin 2) (Fin 2) ℂ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (h0 : M 0 = 1)
    (hd : ∀ (t : ℝ) (r c : Fin 2), HasDerivAt (fun s ↦ M s r c) ((F * M t) r c) t) (t : ℝ) :
    M t = NormedSpace.exp (t • F) := by
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ NormedSpace.exp ((-s) • F) * M s
  have hG_deriv : ∀ (r c : Fin 2) (s : ℝ), HasDerivAt (fun τ ↦ G τ r c) 0 s := fun r c s ↦ by
    have he0 := hasDerivAt_neg_exp_smul_entry F s r 0
    have he1 := hasDerivAt_neg_exp_smul_entry F s r 1
    have hm0 := hd s 0 c
    have hm1 := hd s 1 c
    have hsum := (he0.mul hm0).add (he1.mul hm1)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · simp [G, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hGt : G t = G 0 := by
    ext r c
    exact is_const_of_deriv_eq_zero (fun s ↦ (hG_deriv r c s).differentiableAt)
      (fun s ↦ (hG_deriv r c s).deriv) t 0
  have hG0 : G 0 = 1 := by simp [G, h0]
  have hinv : NormedSpace.exp (t • F) * NormedSpace.exp ((-t) • F) = 1 := by
    have hcomm : Commute (t • F) ((-t) • F) := ((Commute.refl F).smul_left t).smul_right (-t)
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc M t = (1 : Matrix (Fin 2) (Fin 2) ℂ) * M t := (Matrix.one_mul _).symm
    _ = (NormedSpace.exp (t • F) * NormedSpace.exp ((-t) • F)) * M t := by rw [hinv]
    _ = NormedSpace.exp (t • F) * G t := by simp [G, Matrix.mul_assoc]
    _ = NormedSpace.exp (t • F) := by rw [hGt, hG0, Matrix.mul_one]

private lemma zoneEigenvector1_zero (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvector1 v R P i lam 0 = zonePhi1 v R P i lam := rfl

private lemma zoneEigenvector1_one (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvector1 v R P i lam 1 = ((R * P : ℝ) : ℂ) := rfl

private lemma zoneEigenvector2_zero (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvector2 v R P i lam 0 = zonePhi2 v R P i lam := rfl

private lemma zoneEigenvector2_one (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvector2 v R P i lam 1 = ((R * P : ℝ) : ℂ) := rfl

/-- Explicit closed-form formula for the zone transition matrix `M_i(λ) = exp(F_i(λ))` whenever
the two characteristic roots `ν_{i,1}(λ)` and `ν_{i,2}(λ)` are distinct. -/
theorem fundamentalMatrix_eq_of_ne {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (i : Fin 4) {lam : ℂ}
    (hne : zoneEigenvalue1 v R P i lam ≠ zoneEigenvalue2 v R P i lam) :
    fundamentalMatrix v R P i lam =
      (1 / (zoneEigenvalue1 v R P i lam - zoneEigenvalue2 v R P i lam)) •
        Matrix.of
          ![![-zonePhi1 v R P i lam * Complex.exp (zoneEigenvalue1 v R P i lam) +
                zonePhi2 v R P i lam * Complex.exp (zoneEigenvalue2 v R P i lam),
              zonePhi1 v R P i lam * zonePhi2 v R P i lam *
                (Complex.exp (zoneEigenvalue1 v R P i lam) -
                  Complex.exp (zoneEigenvalue2 v R P i lam)) / ((R * P : ℝ) : ℂ)],
            ![(-Complex.exp (zoneEigenvalue1 v R P i lam) +
                Complex.exp (zoneEigenvalue2 v R P i lam)) * ((R * P : ℝ) : ℂ),
              zonePhi2 v R P i lam * Complex.exp (zoneEigenvalue1 v R P i lam) -
                zonePhi1 v R P i lam * Complex.exp (zoneEigenvalue2 v R P i lam)] ] := by
  let ν1 := zoneEigenvalue1 v R P i lam
  let ν2 := zoneEigenvalue2 v R P i lam
  let φ1 := zonePhi1 v R P i lam
  let φ2 := zonePhi2 v R P i lam
  let rp : ℂ := ((R * P : ℝ) : ℂ)
  have hvi : v i ≠ 0 := (hv i).ne'
  have hvc : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvi
  have hrp : rp ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hR hP).ne'
  have hsub : ν1 - ν2 ≠ 0 := sub_ne_zero.mpr hne
  have hphi_sub : φ2 - φ1 = ν1 - ν2 := by
    dsimp [φ1, φ2, ν1, ν2]; rw [zonePhi1_def, zonePhi2_def]; ring
  have hphi_mul : φ1 * φ2 = rp ^ 2 / (v i : ℂ) := zonePhi1_mul_zonePhi2 hvi R P lam
  have heig1 := zoneMatrix_mulVec_zoneEigenvector1 hvi R P lam
  have heig2 := zoneMatrix_mulVec_zoneEigenvector2 hvi R P lam
  have he1_0 : -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) * φ1 + rp / (v i : ℂ) * rp = ν1 * φ1 := by
    simpa [zoneEigenvector1_zero, zoneEigenvector1_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      φ1, rp, ν1] using congrFun heig1 0
  have he2_0 : -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) * φ2 + rp / (v i : ℂ) * rp = ν2 * φ2 := by
    simpa [zoneEigenvector2_zero, zoneEigenvector2_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      φ2, rp, ν2] using congrFun heig2 0
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
    (1 / (ν1 - ν2)) •
      Matrix.of
        ![![-φ1 * Complex.exp (ν1 * (t : ℂ)) + φ2 * Complex.exp (ν2 * (t : ℂ)),
            φ1 * φ2 * (Complex.exp (ν1 * (t : ℂ)) - Complex.exp (ν2 * (t : ℂ))) / rp],
          ![(-Complex.exp (ν1 * (t : ℂ)) + Complex.exp (ν2 * (t : ℂ))) * rp,
            φ2 * Complex.exp (ν1 * (t : ℂ)) - φ1 * Complex.exp (ν2 * (t : ℂ))] ]
  have hM0 : M 0 = 1 := by
    ext r c; fin_cases r <;> fin_cases c
    · simp only [M, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; dsimp
      rw [show -φ1 + φ2 = φ2 - φ1 by ring, hphi_sub]; field_simp [hsub]
    · simp [M]
    · simp [M]
    · simp only [M, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; dsimp
      rw [hphi_sub]; field_simp [hsub]
  have he1_poly : -((lam + ((R * P ^ 2 : ℝ) : ℂ)) * φ1) + rp * rp = (v i : ℂ) * (ν1 * φ1) := by
    have h := he1_0; field_simp [hvc] at h; linear_combination h
  have he2_poly : -((lam + ((R * P ^ 2 : ℝ) : ℂ)) * φ2) + rp * rp = (v i : ℂ) * (ν2 * φ2) := by
    have h := he2_0; field_simp [hvc] at h; linear_combination h
  have hMd : ∀ (t : ℝ) (r c : Fin 2),
      HasDerivAt (fun s ↦ M s r c) ((zoneMatrix v R P i lam * M t) r c) t := fun t r c ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (ν1 * (s : ℂ)))
        (Complex.exp (ν1 * (t : ℂ)) * ν1) t := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id t)).const_mul ν1).cexp
    have hd2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (ν2 * (s : ℂ)))
        (Complex.exp (ν2 * (t : ℂ)) * ν2) t := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id t)).const_mul ν2).cexp
    fin_cases r <;> fin_cases c
    · have hd := ((hd1.const_mul (-φ1)).add (hd2.const_mul φ2)).const_mul (1 / (ν1 - ν2))
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [M])
        ).congr_deriv ?_
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; dsimp
      change 1 / (ν1 - ν2) * (-φ1 * (Complex.exp (ν1 * (t : ℂ)) * ν1) +
          φ2 * (Complex.exp (ν2 * (t : ℂ)) * ν2)) =
        -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) *
          (1 / (ν1 - ν2) * (-φ1 * Complex.exp (ν1 * (t : ℂ)) +
            φ2 * Complex.exp (ν2 * (t : ℂ)))) +
        rp / (v i : ℂ) * (1 / (ν1 - ν2) *
          ((-Complex.exp (ν1 * (t : ℂ)) + Complex.exp (ν2 * (t : ℂ))) * rp))
      field_simp [hsub, hvc]
      linear_combination
        Complex.exp (ν1 * (t : ℂ)) * he1_poly - Complex.exp (ν2 * (t : ℂ)) * he2_poly
    · have hd := (((hd1.sub hd2).const_mul (φ1 * φ2)).div_const rp).const_mul (1 / (ν1 - ν2))
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [M])
        ).congr_deriv ?_
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; dsimp
      change 1 / (ν1 - ν2) * (φ1 * φ2 * (Complex.exp (ν1 * (t : ℂ)) * ν1 -
          Complex.exp (ν2 * (t : ℂ)) * ν2) / rp) =
        -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) *
          (1 / (ν1 - ν2) * (φ1 * φ2 * (Complex.exp (ν1 * (t : ℂ)) -
            Complex.exp (ν2 * (t : ℂ))) / rp)) +
        rp / (v i : ℂ) * (1 / (ν1 - ν2) *
          (φ2 * Complex.exp (ν1 * (t : ℂ)) - φ1 * Complex.exp (ν2 * (t : ℂ))))
      field_simp [hsub, hrp, hvc]
      linear_combination
        -φ2 * Complex.exp (ν1 * (t : ℂ)) * he1_poly +
          φ1 * Complex.exp (ν2 * (t : ℂ)) * he2_poly
    · have hd := ((hd1.neg.add hd2).mul_const rp).const_mul (1 / (ν1 - ν2))
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [M])
        ).congr_deriv ?_
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; dsimp
      change 1 / (ν1 - ν2) * ((-(Complex.exp (ν1 * (t : ℂ)) * ν1) +
          Complex.exp (ν2 * (t : ℂ)) * ν2) * rp) =
        -rp * (1 / (ν1 - ν2) * (-φ1 * Complex.exp (ν1 * (t : ℂ)) +
          φ2 * Complex.exp (ν2 * (t : ℂ)))) +
        (lam + (R : ℂ)) * (1 / (ν1 - ν2) *
          ((-Complex.exp (ν1 * (t : ℂ)) + Complex.exp (ν2 * (t : ℂ))) * rp))
      dsimp [φ1, φ2, ν1, ν2]; rw [zonePhi1_def, zonePhi2_def]; ring
    · have hd := ((hd1.const_mul φ2).sub (hd2.const_mul φ1)).const_mul (1 / (ν1 - ν2))
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [M])
        ).congr_deriv ?_
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; dsimp
      change 1 / (ν1 - ν2) * (φ2 * (Complex.exp (ν1 * (t : ℂ)) * ν1) -
          φ1 * (Complex.exp (ν2 * (t : ℂ)) * ν2)) =
        -rp * (1 / (ν1 - ν2) * (φ1 * φ2 * (Complex.exp (ν1 * (t : ℂ)) -
          Complex.exp (ν2 * (t : ℂ))) / rp)) +
        (lam + (R : ℂ)) * (1 / (ν1 - ν2) *
          (φ2 * Complex.exp (ν1 * (t : ℂ)) - φ1 * Complex.exp (ν2 * (t : ℂ))))
      field_simp [hsub, hrp]
      dsimp [φ1, φ2, ν1, ν2]; rw [zonePhi1_def, zonePhi2_def]; ring
  have h1 := eq_exp_smul_of_hasDerivAt (zoneMatrix v R P i lam) M hM0 hMd 1
  rw [one_smul, ← fundamentalMatrix_def] at h1
  simpa [M, ν1, ν2, φ1, φ2, rp] using h1.symm

/-- Degenerate closed-form formula for the zone transition matrix `M_i(λ) = exp(F_i(λ))` when the
characteristic roots coincide (`ν_{i,1}(λ) = ν_{i,2}(λ)`). -/
theorem fundamentalMatrix_eq_of_eq {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (i : Fin 4) {lam : ℂ}
    (heq : zoneEigenvalue1 v R P i lam = zoneEigenvalue2 v R P i lam) :
    fundamentalMatrix v R P i lam =
      Complex.exp (zoneEigenvalue1 v R P i lam) •
        Matrix.of
          ![![1 - zonePhi1 v R P i lam,
              zonePhi1 v R P i lam ^ 2 / ((R * P : ℝ) : ℂ)],
            ![-((R * P : ℝ) : ℂ),
              1 + zonePhi1 v R P i lam] ] := by
  let ν := zoneEigenvalue1 v R P i lam
  let φ := zonePhi1 v R P i lam
  let rp : ℂ := ((R * P : ℝ) : ℂ)
  have hvi : v i ≠ 0 := (hv i).ne'
  have hrp : rp ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hR hP).ne'
  have hphi_eq : zonePhi2 v R P i lam = φ := by
    dsimp [φ]; rw [zonePhi1_def, zonePhi2_def, heq]
  have h01_eq : rp / (v i : ℂ) = φ ^ 2 / rp := by
    have hm := zonePhi1_mul_zonePhi2 hvi R P lam
    rw [hphi_eq] at hm
    have hsq : φ ^ 2 = rp ^ 2 / (v i : ℂ) := by simpa [sq, φ, rp] using hm
    rw [hsq]; field_simp [hrp]
  have htr := zoneEigenvalue1_add_zoneEigenvalue2 hvi R P lam
  rw [← heq, Matrix.trace_fin_two, zoneMatrix_zero_zero, zoneMatrix_one_one] at htr
  have h00_eq : -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) = ν - φ := by
    dsimp [ν, φ]; rw [zonePhi1_def]; linear_combination -htr
  have h11_eq : lam + (R : ℂ) = ν + φ := by
    dsimp [ν, φ]; rw [zonePhi1_def]; ring
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
    Complex.exp (ν * (t : ℂ)) •
      Matrix.of ![![1 - (t : ℂ) * φ, (t : ℂ) * φ ^ 2 / rp], ![-(t : ℂ) * rp, 1 + (t : ℂ) * φ] ]
  have hM0 : M 0 = 1 := by ext r c; fin_cases r <;> fin_cases c <;> simp [M]
  have hMd : ∀ (t : ℝ) (r c : Fin 2),
      HasDerivAt (fun s ↦ M s r c) ((zoneMatrix v R P i lam * M t) r c) t := fun t r c ↦ by
    have hofR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (ν * (s : ℂ)))
        (Complex.exp (ν * (t : ℂ)) * ν) t := by simpa using (hofR.const_mul ν).cexp
    fin_cases r <;> fin_cases c
    · have hp : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * φ) (-φ) t := by
        simpa using (hofR.mul_const φ).const_sub 1
      refine ((hexp.mul hp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [M])).congr_deriv ?_
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; dsimp
      change Complex.exp (ν * (t : ℂ)) * ν * (1 - (t : ℂ) * φ) +
          Complex.exp (ν * (t : ℂ)) * (-φ) =
        -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) *
          (Complex.exp (ν * (t : ℂ)) * (1 - (t : ℂ) * φ)) +
        rp / (v i : ℂ) * (Complex.exp (ν * (t : ℂ)) * (-(t : ℂ) * rp))
      rw [h00_eq, h01_eq]; field_simp [hrp]; ring
    · have hp : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * φ ^ 2 / rp) (φ ^ 2 / rp) t := by
        simpa using (hofR.mul_const (φ ^ 2)).div_const rp
      refine ((hexp.mul hp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [M])).congr_deriv ?_
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; dsimp
      change Complex.exp (ν * (t : ℂ)) * ν * ((t : ℂ) * φ ^ 2 / rp) +
          Complex.exp (ν * (t : ℂ)) * (φ ^ 2 / rp) =
        -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) *
          (Complex.exp (ν * (t : ℂ)) * ((t : ℂ) * φ ^ 2 / rp)) +
        rp / (v i : ℂ) * (Complex.exp (ν * (t : ℂ)) * (1 + (t : ℂ) * φ))
      rw [h00_eq, h01_eq]; field_simp [hrp]; ring
    · have hp : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * rp) (-rp) t := by
        simpa using hofR.neg.mul_const rp
      refine ((hexp.mul hp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [M])).congr_deriv ?_
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; dsimp
      change Complex.exp (ν * (t : ℂ)) * ν * (-(t : ℂ) * rp) +
          Complex.exp (ν * (t : ℂ)) * (-rp) =
        -rp * (Complex.exp (ν * (t : ℂ)) * (1 - (t : ℂ) * φ)) +
        (lam + (R : ℂ)) * (Complex.exp (ν * (t : ℂ)) * (-(t : ℂ) * rp))
      rw [h11_eq]; ring
    · have hp : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * φ) φ t := by
        simpa using (hofR.mul_const φ).const_add 1
      refine ((hexp.mul hp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [M])).congr_deriv ?_
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]; dsimp
      change Complex.exp (ν * (t : ℂ)) * ν * (1 + (t : ℂ) * φ) +
          Complex.exp (ν * (t : ℂ)) * φ =
        -rp * (Complex.exp (ν * (t : ℂ)) * ((t : ℂ) * φ ^ 2 / rp)) +
        (lam + (R : ℂ)) * (Complex.exp (ν * (t : ℂ)) * (1 + (t : ℂ) * φ))
      rw [h11_eq]; field_simp [hrp]; ring
  have h1 := eq_exp_smul_of_hasDerivAt (zoneMatrix v R P i lam) M hM0 hMd 1
  rw [one_smul, ← fundamentalMatrix_def] at h1
  simpa [M, ν, φ, rp] using h1.symm

/-! ### 2. Real-`λ` Discriminant Roots `λ_{i,1}, λ_{i,2}` and Root Regimes -/

/-- Real linear polynomial `α_i(λ) = ((v_i - 1) λ + (v_i - P²) R) / 2` for `λ ∈ ℝ`. -/
noncomputable def zoneAlphaReal (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) : ℝ :=
  ((v i - 1) * lam + (v i - P ^ 2) * R) / 2

theorem zoneAlphaReal_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    zoneAlphaReal v R P i lam = ((v i - 1) * lam + (v i - P ^ 2) * R) / 2 := rfl

@[simp]
theorem ofReal_zoneAlphaReal (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    (zoneAlphaReal v R P i lam : ℂ) = zoneAlpha v R P i (lam : ℂ) := by
  simp [zoneAlphaReal_def, zoneAlpha_def]

/-- Real quadratic polynomial `β(λ) = λ² + λ R (1 + P²)` for `λ ∈ ℝ`. -/
noncomputable def zoneBetaReal (R P : ℝ) (lam : ℝ) : ℝ :=
  lam ^ 2 + lam * (R * (1 + P ^ 2))

theorem zoneBetaReal_def (R P : ℝ) (lam : ℝ) :
    zoneBetaReal R P lam = lam ^ 2 + lam * (R * (1 + P ^ 2)) := rfl

@[simp]
theorem ofReal_zoneBetaReal (R P : ℝ) (lam : ℝ) :
    (zoneBetaReal R P lam : ℂ) = zoneBeta R P (lam : ℂ) := by
  simp [zoneBetaReal_def, zoneBeta_def]

/-- Real half-trace quantity `a_i(λ) = α_i(λ) / v_i` of `F_i(λ)` for `λ ∈ ℝ`. -/
noncomputable def zoneRealA (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) : ℝ :=
  zoneAlphaReal v R P i lam / v i

theorem zoneRealA_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    zoneRealA v R P i lam = zoneAlphaReal v R P i lam / v i := rfl

/-- Real shifted quantity `φ_{a_i}(λ) = λ + R - a_i(λ)` appearing in the real formulas for
`M_i(λ)`. -/
noncomputable def zonePhiA (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) : ℝ :=
  lam + R - zoneRealA v R P i lam

theorem zonePhiA_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    zonePhiA v R P i lam = lam + R - zoneRealA v R P i lam := rfl

/-- Scaled real discriminant `α_i(λ)² + v_i β(λ)` whose sign governs the three real-`λ` cases for
`M_i(λ)`. -/
noncomputable def zoneScaledDiscReal (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) : ℝ :=
  zoneAlphaReal v R P i lam ^ 2 + v i * zoneBetaReal R P lam

theorem zoneScaledDiscReal_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    zoneScaledDiscReal v R P i lam =
      zoneAlphaReal v R P i lam ^ 2 + v i * zoneBetaReal R P lam := rfl

theorem zoneDiscriminant_ofReal {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0) (R P : ℝ) (lam : ℝ) :
    zoneDiscriminant v R P i (lam : ℂ) = ((zoneScaledDiscReal v R P i lam / v i ^ 2 : ℝ) : ℂ) := by
  have hvc : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvi
  rw [zoneDiscriminant_def, ← ofReal_zoneAlphaReal, ← ofReal_zoneBetaReal, zoneScaledDiscReal_def]
  push_cast; field_simp [hvc]

/-- Expanded quadratic form of `4 (α_i(λ)² + v_i β(λ))`. -/
theorem four_mul_zoneScaledDiscReal (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    4 * zoneScaledDiscReal v R P i lam =
      (v i + 1) ^ 2 * lam ^ 2 + 2 * lam * R * (v i + 1) * (v i + P ^ 2) +
        (v i - P ^ 2) ^ 2 * R ^ 2 := by
  rw [zoneScaledDiscReal_def, zoneAlphaReal_def, zoneBetaReal_def]; ring

/-- Lower discriminant root `λ_{i,1} = -R (√v_i + P)² / (v_i + 1)` of `α_i(λ)² + v_i β(λ) = 0`. -/
noncomputable def zoneDiscRoot1 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) : ℝ :=
  -R * (Real.sqrt (v i) + P) ^ 2 / (v i + 1)

theorem zoneDiscRoot1_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) :
    zoneDiscRoot1 v R P i = -R * (Real.sqrt (v i) + P) ^ 2 / (v i + 1) := rfl

/-- Upper discriminant root `λ_{i,2} = -R (√v_i - P)² / (v_i + 1)` of `α_i(λ)² + v_i β(λ) = 0`. -/
noncomputable def zoneDiscRoot2 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) : ℝ :=
  -R * (Real.sqrt (v i) - P) ^ 2 / (v i + 1)

theorem zoneDiscRoot2_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) :
    zoneDiscRoot2 v R P i = -R * (Real.sqrt (v i) - P) ^ 2 / (v i + 1) := rfl

/-- Factorization `4 (α_i(λ)² + v_i β(λ)) = (v_i + 1)² (λ - λ_{i,1}) (λ - λ_{i,2})`. -/
theorem zoneScaledDiscReal_eq_mul_roots {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 ≤ v i)
    (R P : ℝ) (lam : ℝ) :
    4 * zoneScaledDiscReal v R P i lam =
      (v i + 1) ^ 2 * (lam - zoneDiscRoot1 v R P i) * (lam - zoneDiscRoot2 v R P i) := by
  have hv1 : v i + 1 ≠ 0 := by linarith
  have hs : Real.sqrt (v i) ^ 2 = v i := Real.sq_sqrt hvi
  rw [four_mul_zoneScaledDiscReal, zoneDiscRoot1_def, zoneDiscRoot2_def]
  have hprod : (v i + 1) ^ 2 * (lam - -R * (Real.sqrt (v i) + P) ^ 2 / (v i + 1)) *
      (lam - -R * (Real.sqrt (v i) - P) ^ 2 / (v i + 1)) =
      ((v i + 1) * lam + R * (Real.sqrt (v i) + P) ^ 2) *
        ((v i + 1) * lam + R * (Real.sqrt (v i) - P) ^ 2) := by
    field_simp [hv1]; ring
  rw [hprod]
  calc (v i + 1) ^ 2 * lam ^ 2 + 2 * lam * R * (v i + 1) * (v i + P ^ 2) +
          (v i - P ^ 2) ^ 2 * R ^ 2
      = (Real.sqrt (v i) ^ 2 + 1) ^ 2 * lam ^ 2 +
          2 * lam * R * (Real.sqrt (v i) ^ 2 + 1) * (Real.sqrt (v i) ^ 2 + P ^ 2) +
          (Real.sqrt (v i) ^ 2 - P ^ 2) ^ 2 * R ^ 2 := by rw [hs]
    _ = ((Real.sqrt (v i) ^ 2 + 1) * lam + R * (Real.sqrt (v i) + P) ^ 2) *
          ((Real.sqrt (v i) ^ 2 + 1) * lam + R * (Real.sqrt (v i) - P) ^ 2) := by ring
    _ = ((v i + 1) * lam + R * (Real.sqrt (v i) + P) ^ 2) *
          ((v i + 1) * lam + R * (Real.sqrt (v i) - P) ^ 2) := by rw [hs]

/-- The lower discriminant root `λ_{i,1}` is strictly negative for `v_i > 0`, `R > 0`, `P ≥ 0`. -/
theorem zoneDiscRoot1_lt_zero {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i) {R P : ℝ}
    (hR : 0 < R) (hP : 0 ≤ P) :
    zoneDiscRoot1 v R P i < 0 := by
  rw [zoneDiscRoot1_def]
  have hsum : 0 < Real.sqrt (v i) + P := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hvi) hP
  exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hsum]) (by linarith)

/-- The upper discriminant root `λ_{i,2}` is nonpositive for `v_i ≥ 0` and `R > 0`. -/
theorem zoneDiscRoot2_nonpos {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 ≤ v i) {R : ℝ} (hR : 0 < R)
    (P : ℝ) :
    zoneDiscRoot2 v R P i ≤ 0 := by
  rw [zoneDiscRoot2_def]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.sqrt (v i) - P)])
    (by linarith)

/-- For `v_i ≥ 0`, `R > 0`, and `P ≥ 0`, `λ_{i,2} = 0` holds if and only if `v_i = P²`. -/
theorem zoneDiscRoot2_eq_zero_iff {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 ≤ v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 ≤ P) :
    zoneDiscRoot2 v R P i = 0 ↔ v i = P ^ 2 := by
  have hv1 : v i + 1 ≠ 0 := by linarith
  rw [zoneDiscRoot2_def, div_eq_zero_iff, or_iff_left hv1, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr hR.ne'), sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← Real.sq_sqrt hvi, h], fun h ↦ by rw [h, Real.sqrt_sq hP]⟩

/-- Strict ordering `λ_{i,1} < λ_{i,2}` of the two discriminant roots for positive parameters. -/
theorem zoneDiscRoot1_lt_zoneDiscRoot2 {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    zoneDiscRoot1 v R P i < zoneDiscRoot2 v R P i := by
  rw [zoneDiscRoot1_def, zoneDiscRoot2_def]
  apply div_lt_div_of_pos_right _ (by linarith)
  nlinarith [mul_pos (Real.sqrt_pos.mpr hvi) hP]

/-- Positive imaginary part `b_i(λ) = √(-(α_i(λ)² + v_i β(λ))) / v_i` in the complex-root regime
`λ ∈ (λ_{i,1}, λ_{i,2})`. -/
noncomputable def zoneRealBImag (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) : ℝ :=
  Real.sqrt (-zoneScaledDiscReal v R P i lam) / v i

theorem zoneRealBImag_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    zoneRealBImag v R P i lam = Real.sqrt (-zoneScaledDiscReal v R P i lam) / v i := rfl

/-- Nonnegative radical part `b_i(λ) = √(α_i(λ)² + v_i β(λ)) / v_i` in the real-root regime
`λ ∉ (λ_{i,1}, λ_{i,2})`. -/
noncomputable def zoneRealB (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) : ℝ :=
  Real.sqrt (zoneScaledDiscReal v R P i lam) / v i

theorem zoneRealB_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    zoneRealB v R P i lam = Real.sqrt (zoneScaledDiscReal v R P i lam) / v i := rfl

private lemma cpow_half_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt x : ℂ) := by
  have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  rw [h2, ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]
  norm_num

private lemma cpow_half_ofReal_nonpos {x : ℝ} (hx : x ≤ 0) :
    (x : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt (-x) : ℂ) * Complex.I := by
  rw [Complex.ofReal_cpow_of_nonpos hx, ← Complex.ofReal_neg,
    cpow_half_ofReal_nonneg (neg_nonneg.mpr hx)]
  congr 1
  have hexp : Real.pi * Complex.I * (2⁻¹ : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma zoneScaledDiscReal_neg_iff {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (lam : ℝ) :
    zoneScaledDiscReal v R P i lam < 0 ↔
      lam ∈ Set.Ioo (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i) := by
  have h12 := zoneDiscRoot1_lt_zoneDiscRoot2 hvi hR hP
  have hfac := zoneScaledDiscReal_eq_mul_roots hvi.le R P lam
  have hv1 : 0 < (v i + 1) ^ 2 := by positivity
  constructor
  · intro hneg
    have hmul : (lam - zoneDiscRoot1 v R P i) * (lam - zoneDiscRoot2 v R P i) < 0 := by nlinarith
    rcases mul_neg_iff.mp hmul with ⟨hpos, hlt⟩ | ⟨hlt, hpos⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨hl1, hl2⟩
    have hmul : (lam - zoneDiscRoot1 v R P i) * (lam - zoneDiscRoot2 v R P i) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith

private lemma zoneScaledDiscReal_eq_zero_iff {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    (R P : ℝ) (lam : ℝ) :
    zoneScaledDiscReal v R P i lam = 0 ↔
      lam = zoneDiscRoot1 v R P i ∨ lam = zoneDiscRoot2 v R P i := by
  have hfac := zoneScaledDiscReal_eq_mul_roots hvi.le R P lam
  have hv1 : (v i + 1) ^ 2 ≠ 0 := by positivity
  constructor
  · intro h0
    have hfac' := hfac.symm
    rw [h0, mul_zero, mul_assoc, mul_eq_zero, or_iff_right hv1, mul_eq_zero, sub_eq_zero,
      sub_eq_zero] at hfac'
    exact hfac'
  · rintro (rfl | rfl) <;> simp [sub_self] at hfac <;> linarith

private lemma zoneScaledDiscReal_pos_iff {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (lam : ℝ) :
    0 < zoneScaledDiscReal v R P i lam ↔
      lam ∉ Set.Icc (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i) := by
  have hneg := zoneScaledDiscReal_neg_iff hvi hR hP lam
  have hzero := zoneScaledDiscReal_eq_zero_iff hvi R P lam
  have h12 := zoneDiscRoot1_lt_zoneDiscRoot2 hvi hR hP
  constructor
  · intro hpos hmem
    rcases eq_or_lt_of_le hmem.1 with rfl | hgt
    · exact hpos.ne' (hzero.mpr (Or.inl rfl))
    · rcases eq_or_lt_of_le hmem.2 with rfl | hlt
      · exact hpos.ne' (hzero.mpr (Or.inr rfl))
      · exact (lt_asymm hpos) (hneg.mpr ⟨hgt, hlt⟩)
  · intro hnot
    rcases lt_trichotomy (zoneScaledDiscReal v R P i lam) 0 with hlt | heq | hgt
    · obtain ⟨h1, h2⟩ := hneg.mp hlt
      exact False.elim (hnot ⟨h1.le, h2.le⟩)
    · rcases hzero.mp heq with rfl | rfl
      · exact False.elim (hnot ⟨le_rfl, h12.le⟩)
      · exact False.elim (hnot ⟨h12.le, le_rfl⟩)
    · exact hgt

private lemma zoneEigenvalues_of_disc_nonneg {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    (R P : ℝ) {lam : ℝ} (hd : 0 ≤ zoneScaledDiscReal v R P i lam) :
    zoneEigenvalue1 v R P i (lam : ℂ) = ((zoneRealA v R P i lam + zoneRealB v R P i lam : ℝ) : ℂ) ∧
    zoneEigenvalue2 v R P i (lam : ℂ) =
      ((zoneRealA v R P i lam - zoneRealB v R P i lam : ℝ) : ℂ) := by
  have hrad : zoneDiscriminant v R P i (lam : ℂ) ^ (2⁻¹ : ℂ) = (zoneRealB v R P i lam : ℂ) := by
    rw [zoneDiscriminant_ofReal hvi.ne', cpow_half_ofReal_nonneg (div_nonneg hd (sq_nonneg _)),
      Real.sqrt_div hd, Real.sqrt_sq hvi.le, ← zoneRealB_def]
  have ha : zoneAlpha v R P i (lam : ℂ) / (v i : ℂ) = (zoneRealA v R P i lam : ℂ) := by
    rw [← ofReal_zoneAlphaReal, zoneRealA_def]; push_cast; rfl
  exact ⟨by rw [zoneEigenvalue1_def, ha, hrad]; push_cast; rfl,
    by rw [zoneEigenvalue2_def, ha, hrad]; push_cast; rfl⟩

private lemma zoneEigenvalues_of_disc_neg {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    (R P : ℝ) {lam : ℝ} (hd : zoneScaledDiscReal v R P i lam < 0) :
    zoneEigenvalue1 v R P i (lam : ℂ) =
      (zoneRealA v R P i lam : ℂ) + (zoneRealBImag v R P i lam : ℂ) * Complex.I ∧
    zoneEigenvalue2 v R P i (lam : ℂ) =
      (zoneRealA v R P i lam : ℂ) - (zoneRealBImag v R P i lam : ℂ) * Complex.I := by
  have hd_le : zoneScaledDiscReal v R P i lam / v i ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg _)
  have hrad : zoneDiscriminant v R P i (lam : ℂ) ^ (2⁻¹ : ℂ) =
      (zoneRealBImag v R P i lam : ℂ) * Complex.I := by
    rw [zoneDiscriminant_ofReal hvi.ne', cpow_half_ofReal_nonpos hd_le,
      show -(zoneScaledDiscReal v R P i lam / v i ^ 2) =
        -zoneScaledDiscReal v R P i lam / v i ^ 2 by ring,
      Real.sqrt_div (neg_nonneg.mpr hd.le), Real.sqrt_sq hvi.le, ← zoneRealBImag_def]
  have ha : zoneAlpha v R P i (lam : ℂ) / (v i : ℂ) = (zoneRealA v R P i lam : ℂ) := by
    rw [← ofReal_zoneAlphaReal, zoneRealA_def]; push_cast; rfl
  exact ⟨by rw [zoneEigenvalue1_def, ha, hrad], by rw [zoneEigenvalue2_def, ha, hrad]⟩

/-- For `λ ∈ ℝ`, `ν_{i,1}(λ) = conj(ν_{i,2}(λ)) ∈ ℂ \ ℝ` holds if and only if
`λ ∈ (λ_{i,1}, λ_{i,2})`. -/
theorem zoneEigenvalue_case1_iff {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (lam : ℝ) :
    (zoneEigenvalue1 v R P i (lam : ℂ) = star (zoneEigenvalue2 v R P i (lam : ℂ)) ∧
      (zoneEigenvalue1 v R P i (lam : ℂ)).im ≠ 0) ↔
    lam ∈ Set.Ioo (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i) := by
  rw [← zoneScaledDiscReal_neg_iff hvi hR hP lam]
  constructor
  · rintro ⟨_, him⟩
    by_contra hge
    have h1 := (zoneEigenvalues_of_disc_nonneg hvi R P (not_lt.mp hge)).1
    rw [h1, Complex.ofReal_im] at him
    exact him rfl
  · intro hneg
    obtain ⟨h1, h2⟩ := zoneEigenvalues_of_disc_neg hvi R P hneg
    have hb : 0 < zoneRealBImag v R P i lam :=
      div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hneg)) hvi
    rw [h1, h2]
    exact ⟨by simp, by simp [hb.ne']⟩

/-- For `λ ∈ ℝ`, `ν_{i,1}(λ) = ν_{i,2}(λ)` holds if and only if `λ = λ_{i,1}` or `λ = λ_{i,2}`,
in which case both roots equal the real number `a_i(λ)`. -/
theorem zoneEigenvalue_case2_iff {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    (R P : ℝ) (lam : ℝ) :
    zoneEigenvalue1 v R P i (lam : ℂ) = zoneEigenvalue2 v R P i (lam : ℂ) ↔
      lam = zoneDiscRoot1 v R P i ∨ lam = zoneDiscRoot2 v R P i := by
  rw [← zoneScaledDiscReal_eq_zero_iff hvi R P lam]
  constructor
  · intro heq
    have hrad0 : zoneDiscriminant v R P i (lam : ℂ) ^ (2⁻¹ : ℂ) = 0 := by
      rw [zoneEigenvalue1_def, zoneEigenvalue2_def] at heq
      linear_combination (1 / 2 : ℂ) * heq
    have hdisc0 : zoneDiscriminant v R P i (lam : ℂ) = 0 := by
      have hsq := Complex.cpow_ofNat_inv_pow (zoneDiscriminant v R P i (lam : ℂ)) 2
      rw [hrad0, zero_pow two_ne_zero] at hsq
      exact hsq.symm
    rw [zoneDiscriminant_ofReal hvi.ne', Complex.ofReal_eq_zero,
      div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hvi.ne')] at hdisc0
    exact hdisc0
  · intro hd0
    obtain ⟨h1, h2⟩ := zoneEigenvalues_of_disc_nonneg hvi R P hd0.ge
    have hb0 : zoneRealB v R P i lam = 0 := by simp [zoneRealB_def, hd0]
    rw [h1, h2, hb0, add_zero, sub_zero]

/-- For `λ ∈ ℝ`, `ν_{i,1}(λ)` and `ν_{i,2}(λ)` are distinct real numbers if and only if
`λ ∉ [λ_{i,1}, λ_{i,2}]`. -/
theorem zoneEigenvalue_case3_iff {v : Fin 4 → ℝ} {i : Fin 4} (hvi : 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (lam : ℝ) :
    (zoneEigenvalue1 v R P i (lam : ℂ) ≠ zoneEigenvalue2 v R P i (lam : ℂ) ∧
      (zoneEigenvalue1 v R P i (lam : ℂ)).im = 0 ∧
      (zoneEigenvalue2 v R P i (lam : ℂ)).im = 0) ↔
    lam ∉ Set.Icc (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i) := by
  rw [← zoneScaledDiscReal_pos_iff hvi hR hP lam]
  constructor
  · rintro ⟨hne, him1, _⟩
    rcases lt_trichotomy (zoneScaledDiscReal v R P i lam) 0 with hlt | heq | hgt
    · obtain ⟨h1, _⟩ := zoneEigenvalues_of_disc_neg hvi R P hlt
      have hb : 0 < zoneRealBImag v R P i lam :=
        div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hlt)) hvi
      rw [h1] at him1; simp [hb.ne'] at him1
    · exfalso
      apply hne
      exact (zoneEigenvalue_case2_iff hvi R P lam).mpr
        ((zoneScaledDiscReal_eq_zero_iff hvi R P lam).mp heq)
    · exact hgt
  · intro hpos
    obtain ⟨h1, h2⟩ := zoneEigenvalues_of_disc_nonneg hvi R P hpos.le
    have hb : 0 < zoneRealB v R P i lam := div_pos (Real.sqrt_pos.mpr hpos) hvi
    rw [h1, h2]
    refine ⟨?_, Complex.ofReal_im _, Complex.ofReal_im _⟩
    intro heq
    have hre := Complex.ofReal_injective heq
    linarith

/-! ### 3. Reality of `M_i(λ)`, `C(λ)`, and `Δ(λ)` for `λ ∈ ℝ` and Real Cases 1–3 -/

/-- Real-valued zone transition matrix `M_i(λ)` for `λ ∈ ℝ`. -/
noncomputable def fundamentalMatrixReal (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun r c ↦ (fundamentalMatrix v R P i (lam : ℂ) r c).re

/-- Real-valued Poincaré return matrix `C(λ)` for `λ ∈ ℝ`. -/
noncomputable def returnMatrixReal (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun r c ↦ (returnMatrix v R P (lam : ℂ) r c).re

/-- Real-valued characteristic function `Δ(λ)` for `λ ∈ ℝ`. -/
noncomputable def charDeltaReal (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℝ) : ℝ :=
  (charDelta v R P (lam : ℂ)).re

/-- For every `λ ∈ ℝ`, `M_i(λ)` has purely real entries, so `fundamentalMatrixReal` embeds back to
`fundamentalMatrix v R P i (λ : ℂ)`. -/
theorem fundamentalMatrixReal_map_ofReal (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℝ) :
    (fundamentalMatrixReal v R P i lam).map Complex.ofReal =
      fundamentalMatrix v R P i (lam : ℂ) := by
  let F := zoneMatrix v R P i (lam : ℂ)
  have hF_conj : F.map star = F := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [F, zoneMatrix_def]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ (NormedSpace.exp (t • F)).map star
  have hM0 : M 0 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [M]
  have hMd : ∀ (t : ℝ) (r c : Fin 2),
      HasDerivAt (fun s ↦ M s r c) ((F * M t) r c) t := fun t r c ↦ by
    have hraw : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • F) r c)
        ((F * NormedSpace.exp (t • F)) r c) t :=
      (modalEntryCLM r c).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' F t)
    have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hraw
    refine (hconj.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
    have hFc : ∀ a b : Fin 2, star (F a b) = F a b := fun a b ↦
      congrFun (congrFun hF_conj a) b
    change star ((F * NormedSpace.exp (t • F)) r c) = (F * M t) r c
    simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Complex.star_def] at hFc ⊢
    simp [hFc]
  have hconj1 := eq_exp_smul_of_hasDerivAt F M hM0 hMd 1
  rw [one_smul] at hconj1
  ext r c
  have hentry : star (fundamentalMatrix v R P i (lam : ℂ) r c) =
      fundamentalMatrix v R P i (lam : ℂ) r c := by
    simpa [M, fundamentalMatrix_def, F] using congrFun (congrFun hconj1 r) c
  have him0 : (fundamentalMatrix v R P i (lam : ℂ) r c).im = 0 :=
    Complex.conj_eq_iff_im.mp hentry
  simp [fundamentalMatrixReal, Complex.ext_iff, him0]

/-- Real port jump matrix `diag(v_i / v_j, 1)` on `ℝ²`. -/
noncomputable def portJumpMatrixReal (v : Fin 4 → ℝ) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![v i / v j, 1]

@[simp]
theorem portJumpMatrixReal_map_ofReal (v : Fin 4 → ℝ) (i j : Fin 4) :
    (portJumpMatrixReal v i j).map Complex.ofReal = portJumpMatrix v i j := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [portJumpMatrixReal]

private lemma map_ofReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Product representation of `returnMatrixReal` and exact agreement with `returnMatrix` on the
real axis. -/
theorem returnMatrixReal_map_ofReal (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℝ) :
    (returnMatrixReal v R P lam).map Complex.ofReal = returnMatrix v R P (lam : ℂ) := by
  let C_R : Matrix (Fin 2) (Fin 2) ℝ :=
    fundamentalMatrixReal v R P 0 lam * portJumpMatrixReal v 3 0 *
      fundamentalMatrixReal v R P 3 lam * fundamentalMatrixReal v R P 2 lam *
      portJumpMatrixReal v 1 2 * fundamentalMatrixReal v R P 1 lam
  have hCR : C_R.map Complex.ofReal = returnMatrix v R P (lam : ℂ) := by
    dsimp [C_R]
    simp only [map_ofReal_mul, fundamentalMatrixReal_map_ofReal, portJumpMatrixReal_map_ofReal,
      returnMatrix_def]
  have hEq : returnMatrixReal v R P lam = C_R := by
    ext r c
    simpa [returnMatrixReal] using (congrArg Complex.re (congrFun (congrFun hCR r) c)).symm
  rw [hEq, hCR]

/-- Explicit matrix product formula for `returnMatrixReal`. -/
theorem returnMatrixReal_eq (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℝ) :
    returnMatrixReal v R P lam =
      fundamentalMatrixReal v R P 0 lam * portJumpMatrixReal v 3 0 *
        fundamentalMatrixReal v R P 3 lam * fundamentalMatrixReal v R P 2 lam *
        portJumpMatrixReal v 1 2 * fundamentalMatrixReal v R P 1 lam := by
  apply Matrix.map_injective Complex.ofReal_injective; dsimp only
  simp only [returnMatrixReal_map_ofReal, map_ofReal_mul, fundamentalMatrixReal_map_ofReal,
    portJumpMatrixReal_map_ofReal, returnMatrix_def]

/-- For every `λ ∈ ℝ`, `charDelta v R P (λ : ℂ)` is real and equals `(charDeltaReal v R P λ : ℂ)`.
-/
@[simp]
theorem ofReal_charDeltaReal (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℝ) :
    (charDeltaReal v R P lam : ℂ) = charDelta v R P (lam : ℂ) := by
  have hC := (returnMatrixReal_map_ofReal v R P lam).symm
  have hval : charDelta v R P (lam : ℂ) =
      ((Matrix.trace (returnMatrixReal v R P lam) -
        Matrix.det (returnMatrixReal v R P lam) - 1 : ℝ) : ℂ) := by
    rw [charDelta_def, hC]; simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  have hre : charDeltaReal v R P lam =
      Matrix.trace (returnMatrixReal v R P lam) -
        Matrix.det (returnMatrixReal v R P lam) - 1 := by
    simpa [charDeltaReal] using congrArg Complex.re hval
  rw [hre, hval]

/-- Expresses `charDeltaReal` directly in terms of `returnMatrixReal`. -/
theorem charDeltaReal_eq (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℝ) :
    charDeltaReal v R P lam =
      Matrix.trace (returnMatrixReal v R P lam) -
        Matrix.det (returnMatrixReal v R P lam) - 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_charDeltaReal, charDelta_def, ← returnMatrixReal_map_ofReal]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Explicit exponential formula for `det(returnMatrixReal v R P λ)` on the real axis. -/
theorem det_returnMatrixReal {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ) (lam : ℝ) :
    (returnMatrixReal v R P lam).det =
      (v 1 * v 3) / (v 0 * v 2) *
        Real.exp (lam * (4 - ∑ i : Fin 4, 1 / v i) +
          R * (4 - P ^ 2 * ∑ i : Fin 4, 1 / v i)) := by
  apply Complex.ofReal_injective
  have hdet : ((returnMatrixReal v R P lam).det : ℂ) = (returnMatrix v R P (lam : ℂ)).det := by
    rw [← returnMatrixReal_map_ofReal]; simp [Matrix.det_fin_two]
  rw [hdet, det_returnMatrix hv]
  push_cast [Complex.ofReal_exp]; ring

/-- Real eigenvalue equivalence in terms of `charDeltaReal v R P λ = 0`. -/
theorem hasRealEigenvalue_iff_charDeltaReal_eq_zero {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    (R P : ℝ) (lam : ℝ) :
    (∃ u : (tmbOperatorReal v R P).domain,
      (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = lam • (u : TMBRealSpace)) ↔
    charDeltaReal v R P lam = 0 := by
  rw [hasRealEigenvalue_iff_charDelta_eq_zero hv R P lam, ← ofReal_charDeltaReal,
    Complex.ofReal_eq_zero]

/-- Real trigonometric closed form for `M_i(λ)` in Case 1 (`λ ∈ (λ_{i,1}, λ_{i,2})`). -/
theorem fundamentalMatrixReal_eq_case1 {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (i : Fin 4) {lam : ℝ}
    (hmem : lam ∈ Set.Ioo (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i)) :
    fundamentalMatrixReal v R P i lam =
      (Real.exp (zoneRealA v R P i lam) / zoneRealBImag v R P i lam) •
        Matrix.of
          ![![-zonePhiA v R P i lam * Real.sin (zoneRealBImag v R P i lam) +
                zoneRealBImag v R P i lam * Real.cos (zoneRealBImag v R P i lam),
              R * P * Real.sin (zoneRealBImag v R P i lam) / v i],
            ![-R * P * Real.sin (zoneRealBImag v R P i lam),
              zonePhiA v R P i lam * Real.sin (zoneRealBImag v R P i lam) +
                zoneRealBImag v R P i lam * Real.cos (zoneRealBImag v R P i lam)] ] := by
  apply Matrix.map_injective Complex.ofReal_injective; dsimp only
  rw [fundamentalMatrixReal_map_ofReal]
  have hneg := (zoneScaledDiscReal_neg_iff (hv i) hR hP lam).mpr hmem
  obtain ⟨hν1, hν2⟩ := zoneEigenvalues_of_disc_neg (hv i) R P hneg
  let a := zoneRealA v R P i lam
  let b := zoneRealBImag v R P i lam
  let φa := zonePhiA v R P i lam
  have hb : b ≠ 0 := (div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hneg)) (hv i)).ne'
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hvi : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  have hrp : ((R * P : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hR hP).ne'
  have hne : zoneEigenvalue1 v R P i (lam : ℂ) ≠ zoneEigenvalue2 v R P i (lam : ℂ) := by
    rw [hν1, hν2]; intro heq
    have h0 : 2 * (b : ℂ) * Complex.I = 0 := by linear_combination heq
    rcases mul_eq_zero.mp h0 with h2b | hI
    · exact hbc ((mul_eq_zero.mp h2b).resolve_left two_ne_zero)
    · exact Complex.I_ne_zero hI
  rw [fundamentalMatrix_eq_of_ne hv hR hP i hne]
  have hphi_mul := zonePhi1_mul_zonePhi2 (hv i).ne' R P (lam : ℂ)
  have hφ1 : zonePhi1 v R P i (lam : ℂ) = (φa : ℂ) - (b : ℂ) * Complex.I := by
    rw [zonePhi1_def, hν1]; dsimp [φa, a, b]; rw [zonePhiA_def]; push_cast; ring
  have hφ2 : zonePhi2 v R P i (lam : ℂ) = (φa : ℂ) + (b : ℂ) * Complex.I := by
    rw [zonePhi2_def, hν2]; dsimp [φa, a, b]; rw [zonePhiA_def]; push_cast; ring
  have hexp1 : Complex.exp (zoneEigenvalue1 v R P i (lam : ℂ)) =
      (Real.exp a : ℂ) * ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) := by
    rw [hν1, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (zoneEigenvalue2 v R P i (lam : ℂ)) =
      (Real.exp a : ℂ) * ((Real.cos b : ℂ) - (Real.sin b : ℂ) * Complex.I) := by
    have hsub_eq : (a : ℂ) - (b : ℂ) * Complex.I = (a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hν2, hsub_eq, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hdiff : zoneEigenvalue1 v R P i (lam : ℂ) - zoneEigenvalue2 v R P i (lam : ℂ) =
      2 * (b : ℂ) * Complex.I := by rw [hν1, hν2]; ring
  rw [hphi_mul, hφ1, hφ2, hexp1, hexp2, hdiff]
  ext r c; fin_cases r <;> fin_cases c
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.map_apply]
    dsimp only [a, b, φa] at hbc ⊢; push_cast
    field_simp [hbc, Complex.I_ne_zero]; ring
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.map_apply]
    dsimp only [a, b, φa] at hbc ⊢; push_cast at hrp ⊢
    field_simp [hbc, hvi, hrp, Complex.I_ne_zero]; ring
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.map_apply]
    dsimp only [a, b, φa] at hbc ⊢; push_cast
    field_simp [hbc, Complex.I_ne_zero]; ring
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.map_apply]
    dsimp only [a, b, φa] at hbc ⊢; push_cast
    field_simp [hbc, Complex.I_ne_zero]; ring

/-- Real closed form for `M_i(λ)` in Case 2 (`λ = λ_{i,1}` or `λ = λ_{i,2}`). -/
theorem fundamentalMatrixReal_eq_case2 {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (i : Fin 4) {lam : ℝ}
    (hmem : lam = zoneDiscRoot1 v R P i ∨ lam = zoneDiscRoot2 v R P i) :
    fundamentalMatrixReal v R P i lam =
      Real.exp (zoneRealA v R P i lam) •
        Matrix.of
          ![![1 - zonePhiA v R P i lam, zonePhiA v R P i lam ^ 2 / (R * P)],
            ![-R * P, 1 + zonePhiA v R P i lam] ] := by
  apply Matrix.map_injective Complex.ofReal_injective; dsimp only
  rw [fundamentalMatrixReal_map_ofReal]
  have heq := (zoneEigenvalue_case2_iff (hv i) R P lam).mpr hmem
  have hd0 := (zoneScaledDiscReal_eq_zero_iff (hv i) R P lam).mpr hmem
  obtain ⟨hν1, _⟩ := zoneEigenvalues_of_disc_nonneg (hv i) R P hd0.ge
  have hb0 : zoneRealB v R P i lam = 0 := by simp [zoneRealB_def, hd0]
  rw [hb0, add_zero] at hν1
  have hφ : zonePhi1 v R P i (lam : ℂ) = (zonePhiA v R P i lam : ℂ) := by
    rw [zonePhi1_def, hν1, zonePhiA_def]; push_cast; rfl
  rw [fundamentalMatrix_eq_of_eq hv hR hP i heq, hν1, hφ, ← Complex.ofReal_exp]
  ext r c; fin_cases r <;> fin_cases c <;> simp

/-- Real hyperbolic closed form for `M_i(λ)` in Case 3 (`λ ∉ [λ_{i,1}, λ_{i,2}]`). -/
theorem fundamentalMatrixReal_eq_case3 {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (i : Fin 4) {lam : ℝ}
    (hmem : lam ∉ Set.Icc (zoneDiscRoot1 v R P i) (zoneDiscRoot2 v R P i)) :
    fundamentalMatrixReal v R P i lam =
      (Real.exp (zoneRealA v R P i lam) / zoneRealB v R P i lam) •
        Matrix.of
          ![![-zonePhiA v R P i lam * Real.sinh (zoneRealB v R P i lam) +
                zoneRealB v R P i lam * Real.cosh (zoneRealB v R P i lam),
              R * P * Real.sinh (zoneRealB v R P i lam) / v i],
            ![-R * P * Real.sinh (zoneRealB v R P i lam),
              zonePhiA v R P i lam * Real.sinh (zoneRealB v R P i lam) +
                zoneRealB v R P i lam * Real.cosh (zoneRealB v R P i lam)] ] := by
  apply Matrix.map_injective Complex.ofReal_injective; dsimp only
  rw [fundamentalMatrixReal_map_ofReal]
  have hpos := (zoneScaledDiscReal_pos_iff (hv i) hR hP lam).mpr hmem
  have hne := ((zoneEigenvalue_case3_iff (hv i) hR hP lam).mpr hmem).1
  obtain ⟨hν1, hν2⟩ := zoneEigenvalues_of_disc_nonneg (hv i) R P hpos.le
  let a := zoneRealA v R P i lam
  let b := zoneRealB v R P i lam
  let φa := zonePhiA v R P i lam
  have hb : b ≠ 0 := (div_pos (Real.sqrt_pos.mpr hpos) (hv i)).ne'
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hvi : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  have hrp : ((R * P : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hR hP).ne'
  rw [fundamentalMatrix_eq_of_ne hv hR hP i hne]
  have hphi_mul := zonePhi1_mul_zonePhi2 (hv i).ne' R P (lam : ℂ)
  have hφ1 : zonePhi1 v R P i (lam : ℂ) = ((φa - b : ℝ) : ℂ) := by
    rw [zonePhi1_def, hν1]; dsimp [φa, a, b]; rw [zonePhiA_def]; push_cast; ring
  have hφ2 : zonePhi2 v R P i (lam : ℂ) = ((φa + b : ℝ) : ℂ) := by
    rw [zonePhi2_def, hν2]; dsimp [φa, a, b]; rw [zonePhiA_def]; push_cast; ring
  have hexp1 : Complex.exp (zoneEigenvalue1 v R P i (lam : ℂ)) =
      ((Real.exp a * Real.exp b : ℝ) : ℂ) := by
    rw [hν1, ← Complex.ofReal_exp, Real.exp_add, Complex.ofReal_mul]
  have hexp2 : Complex.exp (zoneEigenvalue2 v R P i (lam : ℂ)) =
      ((Real.exp a * Real.exp (-b) : ℝ) : ℂ) := by
    rw [hν2, ← Complex.ofReal_exp, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
  have hdiff : zoneEigenvalue1 v R P i (lam : ℂ) - zoneEigenvalue2 v R P i (lam : ℂ) =
      ((2 * b : ℝ) : ℂ) := by rw [hν1, hν2]; push_cast; ring
  rw [hphi_mul, hφ1, hφ2, hexp1, hexp2, hdiff]
  ext r c; fin_cases r <;> fin_cases c
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.map_apply, Real.sinh_eq,
      Real.cosh_eq]
    dsimp only [a, b, φa] at hbc ⊢; push_cast; field_simp [hbc]; ring
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.map_apply, Real.sinh_eq]
    dsimp only [a, b, φa] at hbc ⊢; push_cast at hrp ⊢; field_simp [hbc, hvi, hrp]
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.map_apply, Real.sinh_eq]
    dsimp only [a, b, φa] at hbc ⊢; push_cast; field_simp [hbc]; ring
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.map_apply, Real.sinh_eq,
      Real.cosh_eq]
    dsimp only [a, b, φa] at hbc ⊢; push_cast; field_simp [hbc]; ring


end Papers.arxiv_2605_15973
