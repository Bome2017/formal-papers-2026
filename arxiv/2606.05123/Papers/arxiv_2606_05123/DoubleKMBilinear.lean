module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05123.DoubleKMDecomp

/-!
# Double Kuznetsov–Ma Breather Bilinear Verification (`Sec. 2.4`)

This module establishes the symbolic polynomial representation, equal-wavenumber reduction to
`kmBreatherHirota`, and exact verification of both scalar Hirota bilinear equations
`scalarHirotaH1` and `scalarHirotaH2` (for both distinct `k₁ ≠ k₂` and equal `k₁ = k₂`
wavenumbers) for the fourth-order double Kuznetsov–Ma breather (`doubleKMG`, `doubleKMF`,
`doubleKMSol`) of `arXiv:2606.05123v1` (Section 2.4) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.doubleKMG_eq_poly`, `doubleKMFRaw_eq_poly`: exact polynomial
  identities connecting `doubleKMG` and `doubleKMFRaw` to `doubleKMPolyG` and `doubleKMPolyF`.
* `Papers.arxiv_2606_05123.doubleKMSol_self_eq_kmBreatherHirota`: single-mode collapse at
  equal mode parameters `k₂ = k₁, n₂ = n₁, t₂ = t₁`.
* `Papers.arxiv_2606_05123.scalarHirotaH1_doubleKMHirota`,
  `scalarHirotaH2_doubleKMHirota`, `isDefocusingALAt_doubleKMSol`: exact verification of both
  scalar Hirota equations on `ℤ × ℝ` and pointwise `IsDefocusingALAt` away from denominator
  zeros for all supercritical wavenumbers (`k₁ ≠ k₂` and `k₁ = k₂`).

## Source correspondence

* `paper.tex:766-818`: `doubleKMG_eq_poly`,
  `doubleKMSol_self_eq_kmBreatherHirota`, `scalarHirotaH1_doubleKMHirota`,
  `scalarHirotaH2_doubleKMHirota`, `isDefocusingALAt_doubleKMSol`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

/-! ### Exact polynomial representations and complex time derivatives -/

/-- Exact polynomial representation of `doubleKMG` in terms of `doubleKMPolyG`. -/
theorem doubleKMG_eq_poly (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let W₁ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
    let W₂ := (Real.exp (2 * kmPhi ρ k₂) : ℂ)
    let a₁₁ := (doubleKMA11 ρ k₁ : ℂ)
    let a₂₂ := (doubleKMA22 ρ k₂ : ℂ)
    let a₁₂ := (doubleKMA12 ρ k₁ k₂ : ℂ)
    let a₂₁ := (doubleKMA21 ρ k₁ k₂ : ℂ)
    let X₁ := Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)
    let Y₁ := Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t))
    let X₂ := Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)
    let Y₂ := Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t))
    doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
      doubleKMPolyG W₁ W₂ a₁₁ a₂₂ a₁₂ a₂₁ (ε : ℂ) X₁ Y₁ X₂ Y₂ := by
  dsimp only
  have hw₁ : Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) = (Real.exp (2 * kmPhi ρ k₁) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hw₂ : Complex.exp (2 * (kmPhi ρ k₂ : ℂ)) = (Real.exp (2 * kmPhi ρ k₂) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hw₁n : Complex.exp (-(2 * (kmPhi ρ k₁ : ℂ))) =
      (Real.exp (2 * kmPhi ρ k₁) : ℂ)⁻¹ := by rw [Complex.exp_neg, hw₁]
  have hw₂n : Complex.exp (-(2 * (kmPhi ρ k₂ : ℂ))) =
      (Real.exp (2 * kmPhi ρ k₂) : ℂ)⁻¹ := by rw [Complex.exp_neg, hw₂]
  have hwp : Complex.exp (2 * ((kmPhi ρ k₁ + kmPhi ρ k₂ : ℝ) : ℂ)) =
      (Real.exp (2 * kmPhi ρ k₁) : ℂ) * (Real.exp (2 * kmPhi ρ k₂) : ℂ) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hw₁, hw₂]
  have hwpn : Complex.exp (-(2 * ((kmPhi ρ k₁ + kmPhi ρ k₂ : ℝ) : ℂ))) =
      (Real.exp (2 * kmPhi ρ k₁) : ℂ)⁻¹ * (Real.exp (2 * kmPhi ρ k₂) : ℂ)⁻¹ := by
    rw [Complex.exp_neg, hwp, mul_inv]
  have hwm : Complex.exp (2 * ((kmPhi ρ k₁ - kmPhi ρ k₂ : ℝ) : ℂ)) =
      (Real.exp (2 * kmPhi ρ k₁) : ℂ) * (Real.exp (2 * kmPhi ρ k₂) : ℂ)⁻¹ := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hw₁, hw₂, div_eq_mul_inv]
  have hwmn : Complex.exp (-(2 * ((kmPhi ρ k₁ - kmPhi ρ k₂ : ℝ) : ℂ))) =
      (Real.exp (2 * kmPhi ρ k₁) : ℂ)⁻¹ * (Real.exp (2 * kmPhi ρ k₂) : ℂ) := by
    rw [Complex.exp_neg, hwm, mul_inv, inv_inv]
  simp only [doubleKMG_apply, doubleKMG1_apply, doubleKMG2_apply, doubleKMG3_apply,
    doubleKMG4_apply, doubleKMPolyG_apply]
  simp only [sub_eq_add_neg (starRingEnd ℂ _),
    sub_eq_add_neg (_ + starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)),
    sub_eq_add_neg (_ + doubleKMZ ρ k₀ k₂ n₂ t₂ n t)]
  simp only [Complex.exp_add, hw₁, hw₂, hw₁n, hw₂n, hwp, hwpn, hwm, hwmn]
  push_cast
  ring

/-- Exact polynomial representation of `doubleKMFRaw` in terms of `doubleKMPolyF`. -/
theorem doubleKMFRaw_eq_poly (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let a₁₁ := (doubleKMA11 ρ k₁ : ℂ)
    let a₂₂ := (doubleKMA22 ρ k₂ : ℂ)
    let a₁₂ := (doubleKMA12 ρ k₁ k₂ : ℂ)
    let a₂₁ := (doubleKMA21 ρ k₁ k₂ : ℂ)
    let X₁ := Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)
    let Y₁ := Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t))
    let X₂ := Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)
    let Y₂ := Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t))
    doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
      doubleKMPolyF a₁₁ a₂₂ a₁₂ a₂₁ (ε : ℂ) X₁ Y₁ X₂ Y₂ := by
  dsimp only
  simp only [doubleKMFRaw_apply, doubleKMPolyF_apply, Complex.exp_add]
  push_cast
  ring

private lemma doubleKMZ_hasDerivAt (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n)
      ((-kmSigmaR ρ k₀ kⱼ : ℂ) + I * (kmSigmaI ρ k₀ kⱼ : ℂ)) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ kⱼ * ((n : ℝ) - nⱼ) - kmSigmaR ρ k₀ kⱼ * s)
      (-kmSigmaR ρ k₀ kⱼ) t :=
    (((hasDerivAt_id t).const_mul (kmSigmaR ρ k₀ kⱼ)).const_sub
      (kⱼ * ((n : ℝ) - nⱼ))).congr_deriv (by ring)
  have him : HasDerivAt (fun s : ℝ ↦ kmSigmaI ρ k₀ kⱼ * (s - tⱼ)) (kmSigmaI ρ k₀ kⱼ) t :=
    (((hasDerivAt_id t).sub_const tⱼ).const_mul (kmSigmaI ρ k₀ kⱼ)).congr_deriv (by ring)
  exact ((hre.ofReal_comp.add (him.ofReal_comp.const_mul I)).congr_deriv
    (by push_cast; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp only [doubleKMZ_apply, Pi.add_apply])

private lemma doubleKM_mode_monomials_hasDerivAt (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n s))
        (((-kmSigmaR ρ k₀ kⱼ : ℂ) + I * (kmSigmaI ρ k₀ kⱼ : ℂ)) *
          Complex.exp (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t)) t ∧
      HasDerivAt (fun s : ℝ ↦ Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n s)))
        (((-kmSigmaR ρ k₀ kⱼ : ℂ) - I * (kmSigmaI ρ k₀ kⱼ : ℂ)) *
          Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t))) t := by
  have hz := doubleKMZ_hasDerivAt ρ k₀ kⱼ nⱼ tⱼ n t
  have hzc : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n s))
      ((-kmSigmaR ρ k₀ kⱼ : ℂ) - I * (kmSigmaI ρ k₀ kⱼ : ℂ)) t := by
    refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hz).congr_deriv ?_
    change starRingEnd ℂ ((-kmSigmaR ρ k₀ kⱼ : ℂ) + I * (kmSigmaI ρ k₀ kⱼ : ℂ)) = _
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  exact ⟨hz.cexp.congr_deriv (mul_comm _ _), hzc.cexp.congr_deriv (mul_comm _ _)⟩

private lemma hasDerivAt_doubleKMFRaw (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let α₁ := (-kmSigmaR ρ k₀ k₁ : ℂ) + I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let β₁ := (-kmSigmaR ρ k₀ k₁ : ℂ) - I * (kmSigmaI ρ k₀ k₁ : ℂ)
    let α₂ := (-kmSigmaR ρ k₀ k₂ : ℂ) + I * (kmSigmaI ρ k₀ k₂ : ℂ)
    let β₂ := (-kmSigmaR ρ k₀ k₂ : ℂ) - I * (kmSigmaI ρ k₀ k₂ : ℂ)
    let X₁ := Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)
    let Y₁ := Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t))
    let X₂ := Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)
    let Y₂ := Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t))
    HasDerivAt (doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n)
      (doubleKMPolyDF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
        (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
        α₁ β₁ α₂ β₂ X₁ Y₁ X₂ Y₂) t := by
  dsimp only
  rcases doubleKM_mode_monomials_hasDerivAt ρ k₀ k₁ n₁ t₁ n t with ⟨hx₁, hy₁⟩
  rcases doubleKM_mode_monomials_hasDerivAt ρ k₀ k₂ n₂ t₂ n t with ⟨hx₂, hy₂⟩
  set e := (ε : ℂ)
  set a₁₁ := (doubleKMA11 ρ k₁ : ℂ); set a₂₂ := (doubleKMA22 ρ k₂ : ℂ)
  set a₁₂ := (doubleKMA12 ρ k₁ k₂ : ℂ); set a₂₁ := (doubleKMA21 ρ k₁ k₂ : ℂ)
  have hd := ((((((((hasDerivAt_const t (1 : ℂ)).add
    ((((hx₁.add hy₁).add hx₂).add hy₂).const_mul e)).add
    ((hx₁.mul hy₁).const_mul (e ^ 2 * a₁₁))).add
    ((hx₂.mul hy₂).const_mul (e ^ 2 * a₂₂))).add
    (((hx₁.mul hx₂).add (hy₁.mul hy₂)).const_mul (e ^ 2 * a₁₂))).add
    (((hx₁.mul hy₂).add (hy₁.mul hx₂)).const_mul (e ^ 2 * a₂₁))).add
    ((((hx₁.mul hy₁).mul hx₂).add ((hx₁.mul hy₁).mul hy₂)).const_mul
      (e ^ 3 * (a₁₁ * a₁₂ * a₂₁)))).add
    ((((hx₁.mul hx₂).mul hy₂).add ((hy₁.mul hx₂).mul hy₂)).const_mul
      (e ^ 3 * (a₂₂ * a₁₂ * a₂₁)))).add
    (((hx₁.mul hy₁).mul (hx₂.mul hy₂)).const_mul
      (e ^ 4 * (a₁₁ * a₂₂ * a₁₂ ^ 2 * a₂₁ ^ 2)))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · rw [doubleKMPolyDF_apply]; simp only [Pi.mul_apply]; ring
  · simp only [Pi.add_apply, Pi.mul_apply, doubleKMFRaw_eq_poly, doubleKMPolyF_apply]
    ring

private lemma deriv_ofReal_doubleKMF_eq_deriv_doubleKMFRaw
    (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    Complex.ofReal (deriv (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n) t) =
      deriv (doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n) t := by
  have hF := (hasDerivAt_doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t).ofReal_comp
  have hRaw := hasDerivAt_doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t
  have hF' : HasDerivAt (doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n)
      (Complex.ofReal (deriv (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n) t)) t := by
    rw [(hasDerivAt_doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t).deriv]
    refine hF.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (doubleKMFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n s).1
  rw [hRaw.deriv]
  exact hF'.unique hRaw

private lemma doubleKMZ_exp_shift (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) :
    let U : ℂ := (Real.exp kⱼ : ℂ)
    let X := Complex.exp (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t)
    let Y := Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t))
    Complex.exp (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ (n + 1) t) = U * X ∧
      Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ (n + 1) t)) = U * Y ∧
      Complex.exp (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ (n - 1) t) = U⁻¹ * X ∧
      Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ (n - 1) t)) = U⁻¹ * Y := by
  have hp : doubleKMZ ρ k₀ kⱼ nⱼ tⱼ (n + 1) t = (kⱼ : ℂ) + doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t := by
    simp only [doubleKMZ_apply, Int.cast_add, Int.cast_one]; push_cast; ring
  have hm : doubleKMZ ρ k₀ kⱼ nⱼ tⱼ (n - 1) t = -(kⱼ : ℂ) + doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t := by
    simp only [doubleKMZ_apply, Int.cast_sub, Int.cast_one]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp, Complex.exp_add, Complex.ofReal_exp]
  · rw [hp, map_add, conj_ofReal, Complex.exp_add, Complex.ofReal_exp]
  · rw [hm, Complex.exp_add, Complex.exp_neg, Complex.ofReal_exp]
  · rw [hm, map_add, map_neg, conj_ofReal, Complex.exp_add, Complex.exp_neg, Complex.ofReal_exp]

/-! ### Parameter specialization to the orbit hypotheses -/

private lemma kmPhi_lt_kmPhi_of_lt {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    kmPhi ρ k₁ < kmPhi ρ k₂ := by
  have hsh : Real.sinh (k₁ / 2) < Real.sinh (k₂ / 2) := Real.sinh_strictMono (by linarith)
  have hdel : kmDelta ρ k₁ < kmDelta ρ k₂ := by
    rw [kmDelta_apply, kmDelta_apply, abs_of_pos hk₁, abs_of_pos (by linarith)]
    exact mul_lt_mul_of_pos_left hsh (div_pos (Real.sqrt_pos.mpr (by nlinarith)) hρ0)
  rw [← cosh_kmPhi hδ₁, ← cosh_kmPhi hδ₂] at hdel
  have habs := Real.cosh_lt_cosh.mp hdel
  rwa [abs_of_pos (kmPhi_pos hδ₁), abs_of_pos (kmPhi_pos hδ₂)] at habs

private noncomputable def dkmU (k : ℝ) : ℂ := (Real.exp k : ℂ)

private noncomputable def dkmW (ρ k : ℝ) : ℂ := (Real.exp (2 * kmPhi ρ k) : ℂ)

private noncomputable def dkmX (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t)

private noncomputable def dkmY (ρ k₀ kⱼ nⱼ tⱼ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ kⱼ nⱼ tⱼ n t))

private lemma doubleKM_mode_poly {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 1 < kmDelta ρ k) :
    dkmU k ≠ 0 ∧ dkmW ρ k ≠ 0 ∧ dkmU k + 1 ≠ 0 ∧
      (dkmU k + dkmW ρ k) * (dkmU k * dkmW ρ k + 1) ≠ 0 ∧
      doubleKM_D ((ρ : ℂ) ^ 2) (dkmU k) (dkmW ρ k) = 0 ∧
      (kmA11 ρ k : ℂ) * dkmW ρ k * (dkmU k + 1) ^ 2 = -dkmU k * (dkmW ρ k - 1) ^ 2 ∧
      doubleKM_K11 ((ρ : ℂ) ^ 2) (dkmU k) (dkmW ρ k) (kmA11 ρ k : ℂ) = 0 := by
  dsimp only [dkmU, dkmW]
  set R : ℂ := (ρ : ℂ) ^ 2
  set U : ℂ := (Real.exp k : ℂ)
  set W : ℂ := (Real.exp (2 * kmPhi ρ k) : ℂ)
  set a : ℂ := (kmA11 ρ k : ℂ)
  have hU : U ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hW : W ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hU₁ : U + 1 ≠ 0 := by
    have hp : (0 : ℝ) < Real.exp k + 1 := by positivity
    rw [show U + 1 = ((Real.exp k + 1 : ℝ) : ℂ) by dsimp only [U]; push_cast; rfl]
    exact_mod_cast hp.ne'
  have hA : (U + W) * (U * W + 1) ≠ 0 := by
    have hp : (0 : ℝ) < (Real.exp k + Real.exp (2 * kmPhi ρ k)) *
        (Real.exp k * Real.exp (2 * kmPhi ρ k) + 1) := by positivity
    rw [show (U + W) * (U * W + 1) =
        (((Real.exp k + Real.exp (2 * kmPhi ρ k)) *
          (Real.exp k * Real.exp (2 * kmPhi ρ k) + 1) : ℝ) : ℂ) by
      dsimp only [U, W]; push_cast; rfl]
    exact_mod_cast hp.ne'
  have hD : doubleKM_D R U W = 0 := by
    have hdisp := km_dispersion_sq hρ0 hρ1 hδ
    set u := Real.exp (k / 2); set w := Real.exp (kmPhi ρ k)
    have hu_ne : u ≠ 0 := (Real.exp_pos _).ne'
    have hw_ne : w ≠ 0 := (Real.exp_pos _).ne'
    have hu2 : u ^ 2 = Real.exp k := by rw [sq, ← Real.exp_add, add_halves]
    have hw2 : w ^ 2 = Real.exp (2 * kmPhi ρ k) := by rw [sq, ← Real.exp_add, ← two_mul]
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at hdisp
    change (1 - ρ ^ 2) * ((u - u⁻¹) / 2) ^ 2 = ρ ^ 2 * ((w + w⁻¹) / 2) ^ 2 at hdisp
    have hmul := congrArg (· * (4 * u ^ 2 * w ^ 2)) hdisp
    have h1 : (1 - ρ ^ 2) * ((u - u⁻¹) / 2) ^ 2 * (4 * u ^ 2 * w ^ 2) =
        (1 - ρ ^ 2) * w ^ 2 * (u ^ 2 - 1) ^ 2 := by field_simp [hu_ne, hw_ne]; ring
    have h2 : ρ ^ 2 * ((w + w⁻¹) / 2) ^ 2 * (4 * u ^ 2 * w ^ 2) =
        ρ ^ 2 * u ^ 2 * (w ^ 2 + 1) ^ 2 := by field_simp [hu_ne, hw_ne]; ring
    rw [h1, h2, hu2, hw2] at hmul
    have hreal : ρ ^ 2 * (Real.exp k + Real.exp (2 * kmPhi ρ k)) *
        (Real.exp k * Real.exp (2 * kmPhi ρ k) + 1) -
        Real.exp (2 * kmPhi ρ k) * (Real.exp k - 1) ^ 2 = 0 := by linear_combination -hmul
    rw [doubleKM_D_apply]
    have hC := congrArg Complex.ofReal hreal
    simpa only [R, U, W, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_zero] using hC
  have ha : a * W * (U + 1) ^ 2 = -U * (W - 1) ^ 2 := by
    set u := Real.exp (k / 2); set w := Real.exp (kmPhi ρ k)
    have hu_ne : u ≠ 0 := (Real.exp_pos _).ne'
    have hw_ne : w ≠ 0 := (Real.exp_pos _).ne'
    have hu2 : u ^ 2 = Real.exp k := by rw [sq, ← Real.exp_add, add_halves]
    have hw2 : w ^ 2 = Real.exp (2 * kmPhi ρ k) := by rw [sq, ← Real.exp_add, ← two_mul]
    have hreal : kmA11 ρ k * Real.exp (2 * kmPhi ρ k) * (Real.exp k + 1) ^ 2 =
        -Real.exp k * (Real.exp (2 * kmPhi ρ k) - 1) ^ 2 := by
      rw [kmA11_apply, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, ← hu2, ← hw2]
      field_simp [hu_ne, hw_ne, (show 0 < u ^ 2 + 1 by positivity).ne']; ring
    have hC := congrArg Complex.ofReal hreal
    simpa only [a, U, W, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_neg] using hC
  have hK : doubleKM_K11 R U W a = 0 := doubleKM_K11_vanish hU₁ hD ha
  exact ⟨hU, hW, hU₁, hA, hD, ha, hK⟩

private lemma doubleKM_params_poly {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk_ne : k₁ ≠ k₂) :
    dkmU k₁ ≠ 0 ∧ dkmU k₂ ≠ 0 ∧ dkmW ρ k₁ ≠ 0 ∧ dkmW ρ k₂ ≠ 0 ∧
      dkmU k₁ + 1 ≠ 0 ∧ dkmU k₂ + 1 ≠ 0 ∧
      dkmU k₁ * dkmU k₂ - 1 ≠ 0 ∧ dkmW ρ k₁ * dkmW ρ k₂ - 1 ≠ 0 ∧
      dkmW ρ k₁ - dkmW ρ k₂ ≠ 0 ∧
      (dkmU k₁ + dkmW ρ k₁) * (dkmU k₁ * dkmW ρ k₁ + 1) ≠ 0 ∧
      (dkmU k₂ + dkmW ρ k₂) * (dkmU k₂ * dkmW ρ k₂ + 1) ≠ 0 ∧
      doubleKM_D ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmW ρ k₁) = 0 ∧
      doubleKM_D ((ρ : ℂ) ^ 2) (dkmU k₂) (dkmW ρ k₂) = 0 ∧
      (doubleKMA11 ρ k₁ : ℂ) * dkmW ρ k₁ * (dkmU k₁ + 1) ^ 2 = -dkmU k₁ * (dkmW ρ k₁ - 1) ^ 2 ∧
      (doubleKMA22 ρ k₂ : ℂ) * dkmW ρ k₂ * (dkmU k₂ + 1) ^ 2 = -dkmU k₂ * (dkmW ρ k₂ - 1) ^ 2 ∧
      (doubleKMA12 ρ k₁ k₂ : ℂ) * (dkmU k₁ * dkmU k₂ - 1) * (dkmW ρ k₁ * dkmW ρ k₂ - 1) =
        -(dkmU k₁ - dkmU k₂) * (dkmW ρ k₁ - dkmW ρ k₂) ∧
      (doubleKMA21 ρ k₁ k₂ : ℂ) * (dkmU k₁ * dkmU k₂ - 1) * (dkmW ρ k₁ - dkmW ρ k₂) =
        -(dkmU k₁ - dkmU k₂) * (dkmW ρ k₁ * dkmW ρ k₂ - 1) := by
  rcases doubleKM_mode_poly hρ0 hρ1 hδ₁ with ⟨hU₁, hW₁, hU₁₁, hA₁, hD₁, ha₁₁, _⟩
  rcases doubleKM_mode_poly hρ0 hρ1 hδ₂ with ⟨hU₂, hW₂, hU₂₁, hA₂, hD₂, ha₂₂, _⟩
  dsimp only [dkmU, dkmW] at hU₁ hW₁ hU₁₁ hA₁ hD₁ ha₁₁ hU₂ hW₂ hU₂₁ hA₂ hD₂ ha₂₂ ⊢
  set U₁ : ℂ := (Real.exp k₁ : ℂ); set U₂ : ℂ := (Real.exp k₂ : ℂ)
  set W₁ : ℂ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
  set W₂ : ℂ := (Real.exp (2 * kmPhi ρ k₂) : ℂ)
  set a₁₂ : ℂ := (doubleKMA12 ρ k₁ k₂ : ℂ); set a₂₁ : ℂ := (doubleKMA21 ρ k₁ k₂ : ℂ)
  have hU₁₂ : U₁ * U₂ - 1 ≠ 0 := by
    have h1 : 1 < Real.exp k₁ * Real.exp k₂ := by
      rw [← Real.exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith)
    rw [show U₁ * U₂ - 1 = ((Real.exp k₁ * Real.exp k₂ - 1 : ℝ) : ℂ) by
      dsimp only [U₁, U₂]; push_cast; rfl]
    exact_mod_cast (by linarith : Real.exp k₁ * Real.exp k₂ - 1 ≠ 0)
  have hW₁₂ : W₁ * W₂ - 1 ≠ 0 := by
    have h1 : 1 < Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) := by
      rw [← Real.exp_add]
      exact Real.one_lt_exp_iff.mpr (by linarith [kmPhi_pos hδ₁, kmPhi_pos hδ₂])
    rw [show W₁ * W₂ - 1 =
        ((Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) - 1 : ℝ) : ℂ) by
      dsimp only [W₁, W₂]; push_cast; rfl]
    exact_mod_cast (by linarith :
      Real.exp (2 * kmPhi ρ k₁) * Real.exp (2 * kmPhi ρ k₂) - 1 ≠ 0)
  have hW₁m₂ : W₁ - W₂ ≠ 0 := by
    have hr : Real.exp (2 * kmPhi ρ k₁) - Real.exp (2 * kmPhi ρ k₂) ≠ 0 := by
      intro h0
      have hphi : kmPhi ρ k₁ = kmPhi ρ k₂ := by
        linarith [Real.exp_injective (sub_eq_zero.mp h0)]
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · exact (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₁ hδ₂ hk₁ hlt).ne hphi
      · exact (kmPhi_lt_kmPhi_of_lt hρ0 hρ1 hδ₂ hδ₁ hk₂ hgt).ne' hphi
    rw [show W₁ - W₂ =
        ((Real.exp (2 * kmPhi ρ k₁) - Real.exp (2 * kmPhi ρ k₂) : ℝ) : ℂ) by
      dsimp only [W₁, W₂]; push_cast; rfl]
    exact_mod_cast hr
  have ha₁₂ : a₁₂ * (U₁ * U₂ - 1) * (W₁ * W₂ - 1) = -(U₁ - U₂) * (W₁ - W₂) := by
    have hfac := doubleKMA12_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂
    have hfacC : a₁₂ = -((U₁ - U₂) * (W₁ - W₂)) / ((U₁ * U₂ - 1) * (W₁ * W₂ - 1)) := by
      have h0 := congrArg Complex.ofReal hfac
      simpa only [a₁₂, U₁, U₂, W₁, W₂, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] using h0
    rw [hfacC]
    field_simp [hU₁₂, hW₁₂]
  have ha₂₁ : a₂₁ * (U₁ * U₂ - 1) * (W₁ - W₂) = -(U₁ - U₂) * (W₁ * W₂ - 1) := by
    have hfac := doubleKMA21_eq_factored hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hk_ne
    have hfacC : a₂₁ = -((U₁ - U₂) * (W₁ * W₂ - 1)) / ((U₁ * U₂ - 1) * (W₁ - W₂)) := by
      have h0 := congrArg Complex.ofReal hfac
      simpa only [a₂₁, U₁, U₂, W₁, W₂, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] using h0
    rw [hfacC]
    field_simp [hU₁₂, hW₁m₂]
  exact ⟨hU₁, hU₂, hW₁, hW₂, hU₁₁, hU₂₁, hU₁₂, hW₁₂, hW₁m₂, hA₁, hA₂,
    hD₁, hD₂, by rwa [doubleKMA11_apply], by rwa [doubleKMA22_apply], ha₁₂, ha₂₁⟩

private lemma doubleKM_distinct_orbits {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk_ne : k₁ ≠ k₂) :
    dkmU k₁ ≠ 0 ∧ dkmU k₂ ≠ 0 ∧ dkmW ρ k₁ ≠ 0 ∧ dkmW ρ k₂ ≠ 0 ∧
      doubleKM_D ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmW ρ k₁) = 0 ∧
      doubleKM_D ((ρ : ℂ) ^ 2) (dkmU k₂) (dkmW ρ k₂) = 0 ∧
      doubleKM_K11 ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmW ρ k₁) (doubleKMA11 ρ k₁ : ℂ) = 0 ∧
      doubleKM_K11 ((ρ : ℂ) ^ 2) (dkmU k₂) (dkmW ρ k₂) (doubleKMA22 ρ k₂ : ℂ) = 0 ∧
      doubleKM_K12 ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA12 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_K12c ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_L12 ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA12 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_L12c ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_J12 (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA12 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_J12c (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_Q0111 ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA22 ρ k₂ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_Q0111 ((ρ : ℂ) ^ 2) (dkmU k₂) (dkmU k₁) (dkmW ρ k₂) (dkmW ρ k₁)
        (doubleKMA11 ρ k₁ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_d0111 ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_d0111 ((ρ : ℂ) ^ 2) (dkmU k₂) (dkmW ρ k₂) (dkmW ρ k₁)
        (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_Q1111 ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
        (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      doubleKM_d1111 ((ρ : ℂ) ^ 2) (dkmU k₁) (dkmU k₂) (dkmW ρ k₁) (dkmW ρ k₂)
        (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
        (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) = 0 ∧
      (doubleKMA12 ρ k₁ k₂ : ℂ) * (doubleKMA21 ρ k₁ k₂ : ℂ) *
        (dkmU k₁ * dkmU k₂ - 1) ^ 2 - (dkmU k₁ - dkmU k₂) ^ 2 = 0 := by
  rcases doubleKM_params_poly hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hk_ne with
    ⟨hU₁, hU₂, hW₁, hW₂, hU₁₁, hU₂₁, hU₁₂, hW₁₂, hW₁m₂, hA₁, hA₂,
      hD₁, hD₂, ha₁₁, ha₂₂, ha₁₂, ha₂₁⟩
  have hK₁₁ := doubleKM_K11_vanish hU₁₁ hD₁ ha₁₁
  have hK₂₂ := doubleKM_K11_vanish hU₂₁ hD₂ ha₂₂
  have hK₁₂ := doubleKM_K12_vanish hU₁₂ hW₁₂ hD₁ hD₂ ha₁₂
  have hK₁₂c := doubleKM_K12c_vanish hU₁₂ hW₁m₂ hD₁ hD₂ ha₂₁
  have hL₁₂ := doubleKM_L12_vanish hU₁₂ hW₁₂ hD₁ hD₂ ha₁₂
  have hL₁₂c := doubleKM_L12c_vanish hU₁₂ hW₁m₂ hD₁ hD₂ ha₂₁
  have hJ₁₂ := doubleKM_J12_vanish ha₁₂
  have hJ₁₂c := doubleKM_J12c_vanish ha₂₁
  have hQ₀₁₁₁ := doubleKM_Q0111_vanish hU₂₁ hU₁₂ hW₂ hW₁₂ hW₁m₂ hA₁ hD₁ hD₂ ha₂₂ ha₁₂ ha₂₁
  have hW₂₁ : dkmW ρ k₂ * dkmW ρ k₁ - 1 ≠ 0 := by rwa [mul_comm (dkmW ρ k₂) (dkmW ρ k₁)]
  have hW₂m₁ : dkmW ρ k₂ - dkmW ρ k₁ ≠ 0 := fun h ↦ hW₁m₂ (by linear_combination -h)
  have hU₂₁' : dkmU k₂ * dkmU k₁ - 1 ≠ 0 := by rwa [mul_comm (dkmU k₂) (dkmU k₁)]
  have ha₁₂' : (doubleKMA12 ρ k₁ k₂ : ℂ) * (dkmU k₂ * dkmU k₁ - 1) *
      (dkmW ρ k₂ * dkmW ρ k₁ - 1) = -(dkmU k₂ - dkmU k₁) * (dkmW ρ k₂ - dkmW ρ k₁) := by
    linear_combination ha₁₂
  have ha₂₁' : (doubleKMA21 ρ k₁ k₂ : ℂ) * (dkmU k₂ * dkmU k₁ - 1) *
      (dkmW ρ k₂ - dkmW ρ k₁) = -(dkmU k₂ - dkmU k₁) * (dkmW ρ k₂ * dkmW ρ k₁ - 1) := by
    linear_combination -ha₂₁
  have hQ₁₀₁₁ := doubleKM_Q0111_vanish hU₁₁ hU₂₁' hW₁ hW₂₁ hW₂m₁ hA₂ hD₂ hD₁ ha₁₁ ha₁₂' ha₂₁'
  have hd₀₁₁₁ := doubleKM_d0111_vanish hU₁₂ hA₁ hD₁ ha₁₂ ha₂₁
  have hd₁₀₁₁ := doubleKM_d0111_vanish hU₂₁' hA₂ hD₂ ha₁₂' ha₂₁'
  have hQ₁₁₁₁ := doubleKM_Q1111_vanish hW₁ hW₂ hU₁₁ hU₂₁ hU₁₂ hW₁₂ hW₁m₂ hA₂
    hD₁ hD₂ ha₁₁ ha₂₂ ha₁₂ ha₂₁
  have hd₁₁₁₁ := doubleKM_d1111_vanish hU₁₂ hW₁₂ hW₁m₂ hA₂ hD₁ hD₂ ha₁₁ ha₂₂ ha₁₂ ha₂₁
  have ha12p := doubleKM_a12_mul_a21 hW₁₂ hW₁m₂ ha₁₂ ha₂₁
  exact ⟨hU₁, hU₂, hW₁, hW₂, hD₁, hD₂, hK₁₁, hK₂₂, hK₁₂, hK₁₂c, hL₁₂, hL₁₂c,
    hJ₁₂, hJ₁₂c, hQ₀₁₁₁, hQ₁₀₁₁, hd₀₁₁₁, hd₁₀₁₁, hQ₁₁₁₁, hd₁₁₁₁, ha12p⟩

/-! ### Single-mode collapse at equal parameters -/

private lemma doubleKMZ_self_exp (ρ k₀ k₁ n₁ t₁ : ℝ) (n : ℤ) (t : ℝ) :
    Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) =
      ((Real.exp (-k₁ * n₁) * Real.exp (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) : ℝ) : ℂ) *
        Complex.exp (I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ)) := by
  have harg : doubleKMZ ρ k₀ k₁ n₁ t₁ n t =
      ((-k₁ * n₁ : ℝ) : ℂ) + ((k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t : ℝ) : ℂ) +
        I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ) := by
    rw [doubleKMZ_apply]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul]

/-- When `k₂ = k₁, n₂ = n₁, t₂ = t₁`, `doubleKMG` collapses to `kmHirotaG` with amplitude
`2 * ε * exp (-k₁ * n₁)`. -/
theorem doubleKMG_self_eq_kmHirotaG {ρ k₀ k₁ : ℝ} (n₁ t₁ ε : ℝ) (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hk₁ : 0 < k₁) :
    doubleKMG ρ k₀ k₁ k₁ n₁ t₁ n₁ t₁ ε n t =
      kmHirotaG ρ k₀ k₁ t₁ (2 * ε * Real.exp (-k₁ * n₁)) n t := by
  rw [doubleKMG_eq_poly]
  have hW_ne : (Real.exp (2 * kmPhi ρ k₁) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [doubleKMA12_eq_zero_self, doubleKMA21_eq_self hρ0 hρ1 hδ₁ hk₁,
    doubleKMA11_apply, doubleKMA22_apply, Complex.ofReal_zero]
  rw [doubleKMPolyG_apply]
  set W := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
  set X := Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)
  set Y := Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t))
  set a := (kmA11 ρ k₁ : ℂ)
  set e := (ε : ℂ)
  have hpoly : 1 - e * (W * X + W⁻¹ * Y + W * X + W⁻¹ * Y) +
        e ^ 2 * (a * X * Y + a * X * Y + 0 * (W * W * X * X + W⁻¹ * W⁻¹ * Y * Y) +
          a * (W * W⁻¹ * X * Y + W⁻¹ * W * Y * X)) -
        e ^ 3 * (a * 0 * a * (W * X * Y * X + W⁻¹ * X * Y * Y) +
          a * 0 * a * (W * X * X * Y + W⁻¹ * Y * X * Y)) +
        e ^ 4 * (a * a * 0 ^ 2 * a ^ 2 * X * Y * X * Y) =
      1 - (2 * e) * (W * X + W⁻¹ * Y) + a * (2 * e) ^ 2 * (X * Y) := by
    field_simp [hW_ne]; ring
  rw [hpoly, kmHirotaG_apply]
  have hX : X = ((Real.exp (-k₁ * n₁) * Real.exp (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) : ℝ) :
      ℂ) * Complex.exp (I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ)) :=
    doubleKMZ_self_exp ρ k₀ k₁ n₁ t₁ n t
  have hY : Y = ((Real.exp (-k₁ * n₁) * Real.exp (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) : ℝ) :
      ℂ) * Complex.exp (-(I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ))) := by
    have hconj := congrArg (starRingEnd ℂ) hX
    have hc : starRingEnd ℂ (Complex.exp (I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ))) =
        Complex.exp (-(I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ))) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
    rw [← Complex.exp_conj] at hconj
    dsimp only [Y]
    rw [hconj, map_mul, Complex.conj_ofReal, hc]
  have hXY : X * Y = ((Real.exp (-k₁ * n₁) ^ 2 *
      Real.exp (2 * (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t)) : ℝ) : ℂ) := by
    rw [hX, hY]
    have h1 : Complex.exp (I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ)) *
        Complex.exp (-(I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [mul_mul_mul_comm, h1, mul_one, ← Complex.ofReal_mul]
    congr 1
    rw [show 2 * (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) =
        (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) + (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) by ring,
      Real.exp_add]
    ring
  have hW : W = Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) := by
    dsimp only [W]; rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hWi : W⁻¹ = Complex.exp (-(2 * (kmPhi ρ k₁ : ℂ))) := by rw [hW, Complex.exp_neg]
  have hp1 : Complex.exp (2 * (kmPhi ρ k₁ : ℂ)) *
      Complex.exp (I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ)) =
      Complex.exp (I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ) + 2 * (kmPhi ρ k₁ : ℂ)) := by
    rw [← Complex.exp_add, add_comm]
  have hp2 : Complex.exp (-(2 * (kmPhi ρ k₁ : ℂ))) *
      Complex.exp (-(I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ))) =
      Complex.exp (-(I * ((kmSigmaI ρ k₀ k₁ * (t - t₁) : ℝ) : ℂ) + 2 * (kmPhi ρ k₁ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hXY, hX, hY, hWi, hW, mul_left_comm (Complex.exp (2 * _)), hp1,
    mul_left_comm (Complex.exp (-(2 * _))), hp2]
  dsimp only [e, a]
  push_cast
  ring

/-- When `k₂ = k₁, n₂ = n₁, t₂ = t₁`, `doubleKMF` collapses to `kmHirotaF` with amplitude
`2 * ε * exp (-k₁ * n₁)`. -/
theorem doubleKMF_self_eq_kmHirotaF {ρ k₀ k₁ : ℝ} (n₁ t₁ ε : ℝ) (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hk₁ : 0 < k₁) :
    doubleKMF ρ k₀ k₁ k₁ n₁ t₁ n₁ t₁ ε n t =
      kmHirotaF ρ k₀ k₁ t₁ (2 * ε * Real.exp (-k₁ * n₁)) n t := by
  simp only [doubleKMF_apply, doubleKMF1_apply, doubleKMF2_apply, doubleKMF3_apply,
    doubleKMF4_apply, kmHirotaF_apply, doubleKMA11_apply, doubleKMA22_apply,
    doubleKMA12_eq_zero_self, doubleKMA21_eq_self hρ0 hρ1 hδ₁ hk₁]
  have he1 : Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) =
      Real.exp (-k₁ * n₁) * Real.exp (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) =
      Real.exp (-k₁ * n₁) ^ 2 * Real.exp (2 * (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hex : Real.exp ((k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) +
      (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) =
      Real.exp (-k₁ * n₁) ^ 2 * Real.exp (2 * (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t)) := by
    rw [← he2]; congr 1; ring
  rw [sub_self, Real.cos_zero, mul_one, hex, he1, he2]
  ring

/-- Single-mode collapse theorem: when `k₂ = k₁, n₂ = n₁, t₂ = t₁`, `doubleKMSol` equals
`kmBreatherHirota` with effective amplitude `2 * ε * exp (-k₁ * n₁)`. -/
theorem doubleKMSol_self_eq_kmBreatherHirota {ρ k₀ k₁ : ℝ} (n₁ t₁ ε : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hk₁ : 0 < k₁) :
    doubleKMSol ρ k₀ k₁ k₁ n₁ t₁ n₁ t₁ ε =
      kmBreatherHirota ρ k₀ k₁ t₁ (2 * ε * Real.exp (-k₁ * n₁)) := by
  ext n t
  simp only [doubleKMSol_apply, kmBreatherHirota_apply, scalarHirotaAnsatz_apply,
    doubleKMG_self_eq_kmHirotaG n₁ t₁ ε n t hρ0 hρ1 hδ₁ hk₁,
    doubleKMF_self_eq_kmHirotaF n₁ t₁ ε n t hρ0 hρ1 hδ₁ hk₁]

/-! ### Bilinear equation verification (`k₁ ≠ k₂` and `k₁ = k₂`) -/

private lemma doubleKM_Idz_eq (ρ k₀ kⱼ : ℝ) :
    let R : ℂ := (ρ : ℂ) ^ 2
    let U : ℂ := (Real.exp kⱼ : ℂ)
    let W : ℂ := (Real.exp (2 * kmPhi ρ kⱼ) : ℂ)
    let c₀ : ℂ := (Real.cos k₀ : ℂ)
    let J : ℂ := I * (Real.sin k₀ : ℂ)
    I * ((-kmSigmaR ρ k₀ kⱼ : ℂ) + I * (kmSigmaI ρ k₀ kⱼ : ℂ)) =
        -(1 - R) * (U - U⁻¹) * J - R * (W - W⁻¹) * c₀ ∧
      I * ((-kmSigmaR ρ k₀ kⱼ : ℂ) - I * (kmSigmaI ρ k₀ kⱼ : ℂ)) =
        -(1 - R) * (U - U⁻¹) * J + R * (W - W⁻¹) * c₀ := by
  intro R U W c₀ J
  have hsk : (Real.sinh kⱼ : ℂ) = (U - U⁻¹) / 2 := by
    simp only [U, Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_ofNat, Real.exp_neg, Complex.ofReal_inv]
  have hsp : (Real.sinh (2 * kmPhi ρ kⱼ) : ℂ) = (W - W⁻¹) / 2 := by
    simp only [W, Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_ofNat, Real.exp_neg, Complex.ofReal_inv]
  have hI2 : I * I = (-1 : ℂ) := I_mul_I
  constructor
  · rw [kmSigmaR_apply, kmSigmaI_apply]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_ofNat, hsk, hsp]
    dsimp only [R, c₀, J]
    linear_combination (2 * (ρ : ℂ) ^ 2 * ((W - W⁻¹) / 2) * (Real.cos k₀ : ℂ)) * hI2
  · rw [kmSigmaR_apply, kmSigmaI_apply]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_ofNat, hsk, hsp]
    dsimp only [R, c₀, J]
    linear_combination -(2 * (ρ : ℂ) ^ 2 * ((W - W⁻¹) / 2) * (Real.cos k₀ : ℂ)) * hI2

private lemma doubleKM_eval_polys (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t : ℂ) =
        doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
          (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
          (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) ∧
      (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n + 1) t : ℂ) =
        doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
          (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          (dkmU k₁ * dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmU k₁ * dkmY ρ k₀ k₁ n₁ t₁ n t)
          (dkmU k₂ * dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmU k₂ * dkmY ρ k₀ k₂ n₂ t₂ n t) ∧
      (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n - 1) t : ℂ) =
        doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
          (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          ((dkmU k₁)⁻¹ * dkmX ρ k₀ k₁ n₁ t₁ n t)
          ((dkmU k₁)⁻¹ * dkmY ρ k₀ k₁ n₁ t₁ n t)
          ((dkmU k₂)⁻¹ * dkmX ρ k₀ k₂ n₂ t₂ n t)
          ((dkmU k₂)⁻¹ * dkmY ρ k₀ k₂ n₂ t₂ n t) ∧
      doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
        doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ)
          (doubleKMA22 ρ k₂ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
          (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) ∧
      doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n + 1) t =
        doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ)
          (doubleKMA22 ρ k₂ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          (dkmU k₁ * dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmU k₁ * dkmY ρ k₀ k₁ n₁ t₁ n t)
          (dkmU k₂ * dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmU k₂ * dkmY ρ k₀ k₂ n₂ t₂ n t) ∧
      doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n - 1) t =
        doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ)
          (doubleKMA22 ρ k₂ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          ((dkmU k₁)⁻¹ * dkmX ρ k₀ k₁ n₁ t₁ n t)
          ((dkmU k₁)⁻¹ * dkmY ρ k₀ k₁ n₁ t₁ n t)
          ((dkmU k₂)⁻¹ * dkmX ρ k₀ k₂ n₂ t₂ n t)
          ((dkmU k₂)⁻¹ * dkmY ρ k₀ k₂ n₂ t₂ n t) ∧
      starRingEnd ℂ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t) =
        doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ)
          (doubleKMA22 ρ k₂ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          (dkmY ρ k₀ k₁ n₁ t₁ n t) (dkmX ρ k₀ k₁ n₁ t₁ n t)
          (dkmY ρ k₀ k₂ n₂ t₂ n t) (dkmX ρ k₀ k₂ n₂ t₂ n t) := by
  have hsh₁ := doubleKMZ_exp_shift ρ k₀ k₁ n₁ t₁ n t
  have hsh₂ := doubleKMZ_exp_shift ρ k₀ k₂ n₂ t₂ n t
  dsimp only [dkmU, dkmW, dkmX, dkmY]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← (doubleKMFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t).1, doubleKMFRaw_eq_poly]
  · rw [← (doubleKMFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n + 1) t).1,
      doubleKMFRaw_eq_poly, hsh₁.1, hsh₁.2.1, hsh₂.1, hsh₂.2.1]
  · rw [← (doubleKMFRaw_eq_ofReal ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n - 1) t).1,
      doubleKMFRaw_eq_poly, hsh₁.2.2.1, hsh₁.2.2.2, hsh₂.2.2.1, hsh₂.2.2.2]
  · exact doubleKMG_eq_poly ..
  · rw [doubleKMG_eq_poly, hsh₁.1, hsh₁.2.1, hsh₂.1, hsh₂.2.1]
  · rw [doubleKMG_eq_poly, hsh₁.2.2.1, hsh₁.2.2.2, hsh₂.2.2.1, hsh₂.2.2.2]
  · rw [doubleKMG_eq_poly]
    rw [doubleKMPolyG_apply, doubleKMPolyG_apply]
    have hX₁c : starRingEnd ℂ (Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)) =
        Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t)) := by
      rw [← Complex.exp_conj]
    have hY₁c : starRingEnd ℂ (Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₁ n₁ t₁ n t))) =
        Complex.exp (doubleKMZ ρ k₀ k₁ n₁ t₁ n t) := by
      rw [← Complex.exp_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hX₂c : starRingEnd ℂ (Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)) =
        Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t)) := by
      rw [← Complex.exp_conj]
    have hY₂c : starRingEnd ℂ (Complex.exp (starRingEnd ℂ (doubleKMZ ρ k₀ k₂ n₂ t₂ n t))) =
        Complex.exp (doubleKMZ ρ k₀ k₂ n₂ t₂ n t) := by
      rw [← Complex.exp_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_inv₀,
      conj_ofReal, hX₁c, hY₁c, hX₂c, hY₂c]

private lemma scalarHirotaH1_doubleKM_eq_poly (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let R : ℂ := (ρ : ℂ) ^ 2
    let c₀ : ℂ := (Real.cos k₀ : ℂ); let J : ℂ := I * (Real.sin k₀ : ℂ)
    let Idz₁ :=
      -(1 - R) * (dkmU k₁ - (dkmU k₁)⁻¹) * J - R * (dkmW ρ k₁ - (dkmW ρ k₁)⁻¹) * c₀
    let Idz₁c :=
      -(1 - R) * (dkmU k₁ - (dkmU k₁)⁻¹) * J + R * (dkmW ρ k₁ - (dkmW ρ k₁)⁻¹) * c₀
    let Idz₂ :=
      -(1 - R) * (dkmU k₂ - (dkmU k₂)⁻¹) * J - R * (dkmW ρ k₂ - (dkmW ρ k₂)⁻¹) * c₀
    let Idz₂c :=
      -(1 - R) * (dkmU k₂ - (dkmU k₂)⁻¹) * J + R * (dkmW ρ k₂ - (dkmW ρ k₂)⁻¹) * c₀
    scalarHirotaH1 ρ k₀ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε)
        (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε) n t =
      doubleKMPolyDG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
          (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          Idz₁ Idz₁c Idz₂ Idz₂c
          (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
          (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) *
          doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
            (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
            (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
            (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) -
        doubleKMPolyDF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
            (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
            Idz₁ Idz₁c Idz₂ Idz₂c
            (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
            (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) *
          doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
            (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
            (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
            (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) +
        (1 - R) *
          ((c₀ + J) *
              doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ)
                (doubleKMA22 ρ k₂ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ)
                (ε : ℂ) (dkmU k₁ * dkmX ρ k₀ k₁ n₁ t₁ n t)
                (dkmU k₁ * dkmY ρ k₀ k₁ n₁ t₁ n t)
                (dkmU k₂ * dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmU k₂ * dkmY ρ k₀ k₂ n₂ t₂ n t) *
              doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
                (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
                ((dkmU k₁)⁻¹ * dkmX ρ k₀ k₁ n₁ t₁ n t)
                ((dkmU k₁)⁻¹ * dkmY ρ k₀ k₁ n₁ t₁ n t)
                ((dkmU k₂)⁻¹ * dkmX ρ k₀ k₂ n₂ t₂ n t)
                ((dkmU k₂)⁻¹ * dkmY ρ k₀ k₂ n₂ t₂ n t) +
            (c₀ - J) *
              doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ)
                (doubleKMA22 ρ k₂ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ)
                (ε : ℂ) ((dkmU k₁)⁻¹ * dkmX ρ k₀ k₁ n₁ t₁ n t)
                ((dkmU k₁)⁻¹ * dkmY ρ k₀ k₁ n₁ t₁ n t)
                ((dkmU k₂)⁻¹ * dkmX ρ k₀ k₂ n₂ t₂ n t)
                ((dkmU k₂)⁻¹ * dkmY ρ k₀ k₂ n₂ t₂ n t) *
              doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
                (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
                (dkmU k₁ * dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmU k₁ * dkmY ρ k₀ k₁ n₁ t₁ n t)
                (dkmU k₂ * dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmU k₂ * dkmY ρ k₀ k₂ n₂ t₂ n t) -
            2 * c₀ *
              doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ)
                (doubleKMA22 ρ k₂ : ℂ) (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ)
                (ε : ℂ) (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
                (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) *
              doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
                (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
                (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
                (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t)) := by
  dsimp only
  rcases doubleKM_eval_polys ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t with
    ⟨hf_n, hf_p, hf_m, hg_n, hg_p, hg_m, _⟩
  have hdz₁ := doubleKM_Idz_eq ρ k₀ k₁
  have hdz₂ := doubleKM_Idz_eq ρ k₀ k₂
  have hI_Idg :
      I * deriv (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n) t =
        doubleKMPolyDG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
          (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          (-(1 - (ρ : ℂ) ^ 2) * (dkmU k₁ - (dkmU k₁)⁻¹) * (I * (Real.sin k₀ : ℂ)) -
            (ρ : ℂ) ^ 2 * (dkmW ρ k₁ - (dkmW ρ k₁)⁻¹) * (Real.cos k₀ : ℂ))
          (-(1 - (ρ : ℂ) ^ 2) * (dkmU k₁ - (dkmU k₁)⁻¹) * (I * (Real.sin k₀ : ℂ)) +
            (ρ : ℂ) ^ 2 * (dkmW ρ k₁ - (dkmW ρ k₁)⁻¹) * (Real.cos k₀ : ℂ))
          (-(1 - (ρ : ℂ) ^ 2) * (dkmU k₂ - (dkmU k₂)⁻¹) * (I * (Real.sin k₀ : ℂ)) -
            (ρ : ℂ) ^ 2 * (dkmW ρ k₂ - (dkmW ρ k₂)⁻¹) * (Real.cos k₀ : ℂ))
          (-(1 - (ρ : ℂ) ^ 2) * (dkmU k₂ - (dkmU k₂)⁻¹) * (I * (Real.sin k₀ : ℂ)) +
            (ρ : ℂ) ^ 2 * (dkmW ρ k₂ - (dkmW ρ k₂)⁻¹) * (Real.cos k₀ : ℂ))
          (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
          (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) := by
    dsimp only [dkmU, dkmW, dkmX, dkmY]
    rw [(hasDerivAt_doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t).deriv,
      doubleKMPolyDG_apply, ← hdz₁.1, ← hdz₁.2, ← hdz₂.1, ← hdz₂.2]
    ring
  have hI_Idf :
      I * Complex.ofReal (deriv (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n) t) =
        doubleKMPolyDF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
          (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          (-(1 - (ρ : ℂ) ^ 2) * (dkmU k₁ - (dkmU k₁)⁻¹) * (I * (Real.sin k₀ : ℂ)) -
            (ρ : ℂ) ^ 2 * (dkmW ρ k₁ - (dkmW ρ k₁)⁻¹) * (Real.cos k₀ : ℂ))
          (-(1 - (ρ : ℂ) ^ 2) * (dkmU k₁ - (dkmU k₁)⁻¹) * (I * (Real.sin k₀ : ℂ)) +
            (ρ : ℂ) ^ 2 * (dkmW ρ k₁ - (dkmW ρ k₁)⁻¹) * (Real.cos k₀ : ℂ))
          (-(1 - (ρ : ℂ) ^ 2) * (dkmU k₂ - (dkmU k₂)⁻¹) * (I * (Real.sin k₀ : ℂ)) -
            (ρ : ℂ) ^ 2 * (dkmW ρ k₂ - (dkmW ρ k₂)⁻¹) * (Real.cos k₀ : ℂ))
          (-(1 - (ρ : ℂ) ^ 2) * (dkmU k₂ - (dkmU k₂)⁻¹) * (I * (Real.sin k₀ : ℂ)) +
            (ρ : ℂ) ^ 2 * (dkmW ρ k₂ - (dkmW ρ k₂)⁻¹) * (Real.cos k₀ : ℂ))
          (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
          (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) := by
    dsimp only [dkmU, dkmW, dkmX, dkmY]
    rw [deriv_ofReal_doubleKMF_eq_deriv_doubleKMFRaw,
      (hasDerivAt_doubleKMFRaw ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t).deriv,
      doubleKMPolyDF_apply, doubleKMPolyDF_apply, ← hdz₁.1, ← hdz₁.2, ← hdz₂.1, ← hdz₂.2]
    ring
  have hexpp : Complex.exp (I * (k₀ : ℂ)) = (Real.cos k₀ : ℂ) + I * (Real.sin k₀ : ℂ) := by
    rw [mul_comm I (k₀ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hexpm : Complex.exp (-I * (k₀ : ℂ)) = (Real.cos k₀ : ℂ) - I * (Real.sin k₀ : ℂ) := by
    rw [show -I * (k₀ : ℂ) = ((-k₀ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    rw [Complex.ofReal_neg]; ring
  rw [scalarHirotaH1_apply, mul_sub, ← mul_assoc, ← mul_assoc, hI_Idg, hI_Idf,
    hf_n, hf_p, hf_m, hg_n, hg_p, hg_m, hexpp, hexpm,
    show ((1 - ρ ^ 2 : ℝ) : ℂ) = 1 - (ρ : ℂ) ^ 2 by push_cast; rfl]

private lemma scalarHirotaH2_doubleKM_eq_poly (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    (scalarHirotaH2 ρ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε)
        (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε) n t : ℂ) =
      doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
          (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
          (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
          (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) ^ 2 -
        (ρ : ℂ) ^ 2 *
          (doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
              (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
              (dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmY ρ k₀ k₁ n₁ t₁ n t)
              (dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmY ρ k₀ k₂ n₂ t₂ n t) *
            doubleKMPolyG (dkmW ρ k₁) (dkmW ρ k₂) (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
              (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
              (dkmY ρ k₀ k₁ n₁ t₁ n t) (dkmX ρ k₀ k₁ n₁ t₁ n t)
              (dkmY ρ k₀ k₂ n₂ t₂ n t) (dkmX ρ k₀ k₂ n₂ t₂ n t)) -
        (1 - (ρ : ℂ) ^ 2) *
          (doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
              (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
              ((dkmU k₁)⁻¹ * dkmX ρ k₀ k₁ n₁ t₁ n t)
              ((dkmU k₁)⁻¹ * dkmY ρ k₀ k₁ n₁ t₁ n t)
              ((dkmU k₂)⁻¹ * dkmX ρ k₀ k₂ n₂ t₂ n t)
              ((dkmU k₂)⁻¹ * dkmY ρ k₀ k₂ n₂ t₂ n t) *
            doubleKMPolyF (doubleKMA11 ρ k₁ : ℂ) (doubleKMA22 ρ k₂ : ℂ)
              (doubleKMA12 ρ k₁ k₂ : ℂ) (doubleKMA21 ρ k₁ k₂ : ℂ) (ε : ℂ)
              (dkmU k₁ * dkmX ρ k₀ k₁ n₁ t₁ n t) (dkmU k₁ * dkmY ρ k₀ k₁ n₁ t₁ n t)
              (dkmU k₂ * dkmX ρ k₀ k₂ n₂ t₂ n t) (dkmU k₂ * dkmY ρ k₀ k₂ n₂ t₂ n t)) := by
  rcases doubleKM_eval_polys ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t with
    ⟨hf_n, hf_p, hf_m, hg_n, _, _, hgb⟩
  have hns : ((‖doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t‖ : ℂ) ^ 2) =
      doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t *
        starRingEnd ℂ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [scalarHirotaH2_apply]
  push_cast
  rw [hns, hf_n, hf_p, hf_m, hgb, hg_n]

/-- Exact satisfaction `H₁[g, f] = 0` of the first scalar Hirota bilinear equation by the
fourth-order double KM breather `(doubleKMG, doubleKMF)` on `0 < ρ < 1` with `kmDelta ρ k₁ > 1`,
`kmDelta ρ k₂ > 1`, `0 < k₁`, `0 < k₂` (for both distinct `k₁ ≠ k₂` and equal `k₁ = k₂`). -/
theorem scalarHirotaH1_doubleKMHirota {ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    scalarHirotaH1 ρ k₀ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε)
      (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε) n t = 0 := by
  rw [scalarHirotaH1_doubleKM_eq_poly]
  by_cases hk : k₁ = k₂
  · subst hk; rcases doubleKM_mode_poly hρ0 hρ1 hδ₁ with ⟨hU, hW, _, _, hD, _, hK⟩
    rw [doubleKMA12_eq_zero_self, doubleKMA21_eq_self hρ0 hρ1 hδ₁ hk₁,
      doubleKMA11_apply, doubleKMA22_apply, Complex.ofReal_zero]
    exact doubleKM_H1_self hU hW hD hK
  · rcases doubleKM_distinct_orbits hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hk with
      ⟨hU₁, hU₂, hW₁, hW₂, hD₁, hD₂, hK₁₁, hK₂₂, _, _, hL₁₂, hL₁₂c,
        hJ₁₂, hJ₁₂c, hQ₀₁₁₁, hQ₁₀₁₁, hd₀₁₁₁, hd₁₀₁₁, hQ₁₁₁₁, hd₁₁₁₁, ha12p⟩
    exact doubleKM_H1_decomp hU₁ hU₂ hW₁ hW₂ hD₁ hD₂ hK₁₁ hK₂₂ hL₁₂ hL₁₂c hJ₁₂ hJ₁₂c
      hQ₀₁₁₁ hQ₁₀₁₁ hd₀₁₁₁ hd₁₀₁₁ hQ₁₁₁₁ hd₁₁₁₁ ha12p

/-- Exact satisfaction `H₂[g, f] = 0` of the second scalar Hirota bilinear equation by the
fourth-order double KM breather `(doubleKMG, doubleKMF)` on `0 < ρ < 1` with `kmDelta ρ k₁ > 1`,
`kmDelta ρ k₂ > 1`, `0 < k₁`, `0 < k₂` (for both distinct `k₁ ≠ k₂` and equal `k₁ = k₂`). -/
theorem scalarHirotaH2_doubleKMHirota {ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    scalarHirotaH2 ρ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε)
      (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε) n t = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, scalarHirotaH2_doubleKM_eq_poly]
  by_cases hk : k₁ = k₂
  · subst hk; rcases doubleKM_mode_poly hρ0 hρ1 hδ₁ with ⟨hU, hW, _, _, hD, _, hK⟩
    rw [doubleKMA12_eq_zero_self, doubleKMA21_eq_self hρ0 hρ1 hδ₁ hk₁,
      doubleKMA11_apply, doubleKMA22_apply, Complex.ofReal_zero]
    exact doubleKM_H2_self hU hW hD hK
  · rcases doubleKM_distinct_orbits hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hk with
      ⟨hU₁, hU₂, hW₁, hW₂, hD₁, hD₂, hK₁₁, hK₂₂, hK₁₂, hK₁₂c, _, _,
        _, _, hQ₀₁₁₁, hQ₁₀₁₁, _, _, hQ₁₁₁₁, _, _⟩
    exact doubleKM_H2_decomp hU₁ hU₂ hW₁ hW₂ hD₁ hD₂ hK₁₁ hK₂₂ hK₁₂ hK₁₂c
      hQ₀₁₁₁ hQ₁₀₁₁ hQ₁₁₁₁

/-- Pointwise solution theorem: `doubleKMSol` solves `IsDefocusingALAt` at `(n, t)` whenever
`doubleKMF` is nonzero at `n - 1, n, n + 1` (for both `k₁ ≠ k₂` and `k₁ = k₂`). -/
theorem isDefocusingALAt_doubleKMSol {ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} {n : ℤ} {t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hfm : doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n - 1) t ≠ 0)
    (hfn : doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t ≠ 0)
    (hfp : doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n + 1) t ≠ 0) :
    IsDefocusingALAt (doubleKMSol ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε) n t := by
  have hsol_eq : doubleKMSol ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε =
      scalarHirotaAnsatz ρ k₀ (doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε)
        (doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε) :=
    funext₂ fun m s ↦ doubleKMSol_apply ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε m s
  rw [hsol_eq]
  exact isDefocusingALAt_scalarHirotaAnsatz
    (hasDerivAt_doubleKMG ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t).differentiableAt
    (hasDerivAt_doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t).differentiableAt hfm hfn hfp
    (scalarHirotaH1_doubleKMHirota n t hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂)
    (scalarHirotaH2_doubleKMHirota n t hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂)

end Papers.arxiv_2606_05123

end
