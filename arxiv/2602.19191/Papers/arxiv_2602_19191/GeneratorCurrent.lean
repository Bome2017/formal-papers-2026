module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "An attractive analytic
   solution of the Maxwell's equation", arXiv:2602.19191, https://arxiv.org/abs/2602.19191.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2602_19191.EigenDecomposition
public import «Papers».arxiv_2602_19191.SeriesCalculus

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Stationary Generator Current Reduction (`\eqref{maxsys a-2}`, Theorem `\ref{theorem-main-3}`)

Formalizes Section 3 (`\label{sec:jg}`, lines 559--601) of
`MAXWELL_CloseFormSolution_vacuum.tex` (`arXiv:2602.19191v2`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`currentPhiC`, `currentPsiC`, `currentPhiR`, `currentPsiR` ($\phi, \psi$), reality
(`currentPhiC_eq_realToComplexVec`, `currentPsiC_eq_realToComplexVec`), spatial derivatives and
curls (`differentiableAt_currentPhiR`, `differentiableAt_currentPsiR`,
`realCurl3D_currentPhiR_eq_zero`, `realCurl3D_currentPsiR_eq_sub`), Theorem `\ref{theorem-main-3}`
(`currentReduction_solves`), `currentReduction_singleMode_solves`, and
`exists_currentReduction_nontrivial`.

## Formalization notes

* `MAXWELL_CloseFormSolution_vacuum.tex:568--587` (`Theorem \ref{theorem-main-3}`,
  `arXiv:2602.19191v2`) assumes only that $J^g$ is $C^1$ and represented by its Fourier series
  (omitting the Section 2 weighted-$\ell^1$ condition `\eqref{eq:abs_convergence_condition}`).
  Because `currentPhiR` applies a 2D Riesz-type Fourier multiplier that does not preserve $C^1$
  even under $\sum_m \|a_m\| < \infty$ (refuted in `GeneratorCounterexample.lean`),
  `currentReduction_solves` and `currentReduction_singleMode_solves` adopt the sharp Case-1
  repair `hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖`, while
  `differentiableAt_currentPsiR` and `realCurl3D_currentPsiR_eq_sub` assume only
  `ha : Summable fun m ↦ ‖a m‖`.
-/

public section

namespace Papers.arxiv_2602_19191

open Electromagnetism

/-! ### Generator Decomposition Fields $\phi$ and $\psi$ -/

/-- Complex irrotational generator component $\phi(\mathbf{x})$ (`\label{sec:jg}`, L575). -/
@[expose] noncomputable def currentPhiC (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (x : Vec3R) : Vec3C :=
  a 0 + ∑' m : Fin 3 → ℤ, if m = 0 then 0 else
    modeCoeff (latticeWaveVec b m) (a m) 0 •
      (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) 0)

lemma currentPhiC_def (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    currentPhiC b a x = a 0 + ∑' m : Fin 3 → ℤ, if m = 0 then 0 else
      modeCoeff (latticeWaveVec b m) (a m) 0 •
        (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) 0) := rfl

/-- Complex curl-potential generator component $\psi(\mathbf{x})$ (`\label{sec:jg}`, L575). -/
@[expose] noncomputable def currentPsiC (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (x : Vec3R) : Vec3C :=
  ∑' m : Fin 3 → ℤ, if m = 0 then 0 else
    ∑ d ∈ ({1, 2} : Finset (Fin 3)),
      ((curlEigVal (latticeWaveVec b m) d : ℂ)⁻¹) •
        (modeCoeff (latticeWaveVec b m) (a m) d •
          (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) d))

lemma currentPsiC_def (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    currentPsiC b a x = ∑' m : Fin 3 → ℤ, if m = 0 then 0 else
      ∑ d ∈ ({1, 2} : Finset (Fin 3)),
        ((curlEigVal (latticeWaveVec b m) d : ℂ)⁻¹) •
          (modeCoeff (latticeWaveVec b m) (a m) d •
            (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) d)) := rfl

/-- Real longitudinal generator component $\mathrm{Re}\,\phi(\mathbf{x})$. -/
@[expose] noncomputable def currentPhiR (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (x : Vec3R) : Vec3R := complexFieldRe (currentPhiC b a x)
lemma currentPhiR_def (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    currentPhiR b a x = complexFieldRe (currentPhiC b a x) := rfl
@[simp, grind =] lemma currentPhiR_apply (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (x : Vec3R) (i : Fin 3) : currentPhiR b a x i = (currentPhiC b a x i).re := rfl

/-- Real curl-potential generator component $\mathrm{Re}\,\psi(\mathbf{x})$. -/
@[expose] noncomputable def currentPsiR (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (x : Vec3R) : Vec3R := complexFieldRe (currentPsiC b a x)
lemma currentPsiR_def (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    currentPsiR b a x = complexFieldRe (currentPsiC b a x) := rfl
@[simp, grind =] lemma currentPsiR_apply (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (x : Vec3R) (i : Fin 3) : currentPsiR b a x i = (currentPsiC b a x i).re := rfl

/-! ### Modal Bounds, Summability, and Reality -/

private noncomputable def phiVec (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (m : Fin 3 → ℤ) : Vec3C :=
  if m = 0 then 0 else modeCoeff (latticeWaveVec b m) (a m) 0 • curlEigVec (latticeWaveVec b m) 0

private noncomputable def psiVec (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (m : Fin 3 → ℤ) : Vec3C :=
  if m = 0 then 0 else
    ∑ d ∈ ({1, 2} : Finset (Fin 3)), ((curlEigVal (latticeWaveVec b m) d : ℂ)⁻¹) •
      (modeCoeff (latticeWaveVec b m) (a m) d • curlEigVec (latticeWaveVec b m) d)

private lemma currentPhiC_eq_add_tsum (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    currentPhiC b a x = a 0 + ∑' m, modePlaneWave (latticeWaveVec b m) x • phiVec b a m := by
  rw [currentPhiC_def]; congr 1; refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0; · simp [hm, phiVec]
  · simp only [hm, ↓reduceIte, phiVec]; rw [smul_comm (modeCoeff _ _ 0)]

private lemma currentPsiC_eq_tsum (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    currentPsiC b a x = ∑' m, modePlaneWave (latticeWaveVec b m) x • psiVec b a m := by
  rw [currentPsiC_def]; refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0; · simp [hm, psiVec]
  · simp only [hm, ↓reduceIte, psiVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_comm (modePlaneWave (latticeWaveVec b m) x) ((curlEigVal _ d : ℂ)⁻¹),
      smul_comm (modePlaneWave (latticeWaveVec b m) x)]

private lemma norm_phiVec_le (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (m : Fin 3 → ℤ) :
    ‖phiVec b a m‖ ≤ 3 * ‖a m‖ := by
  by_cases hm : m = 0; · simp [phiVec, hm]
  · simp only [phiVec, hm, ↓reduceIte]; exact norm_modeCoeff_smul_curlEigVec_le _ _ 0

private lemma norm_psiVec_le_of_ne_zero (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    ‖psiVec b a m‖ ≤ 2 * ((euclidNormR (latticeWaveVec b m))⁻¹ * (3 * ‖a m‖)) := by
  simp only [psiVec, hm, ↓reduceIte]
  have hterm : ∀ d ∈ ({1, 2} : Finset (Fin 3)),
      ‖((curlEigVal (latticeWaveVec b m) d : ℂ)⁻¹) • (modeCoeff (latticeWaveVec b m) (a m) d •
        curlEigVec (latticeWaveVec b m) d)‖ ≤ (euclidNormR (latticeWaveVec b m))⁻¹ *
          (3 * ‖a m‖) := fun d hd ↦ by
    have hnorm : ‖(curlEigVal (latticeWaveVec b m) d : ℂ)⁻¹‖ =
        (euclidNormR (latticeWaveVec b m))⁻¹ := by
      simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      rcases Finset.mem_insert.mp hd with rfl | hd2
      · rw [curlEigVal_one, abs_neg, abs_of_nonneg (euclidNormR_nonneg _)]
      · rw [Finset.mem_singleton.mp hd2, curlEigVal_two, abs_of_nonneg (euclidNormR_nonneg _)]
    rw [norm_smul, hnorm]
    exact mul_le_mul_of_nonneg_left (norm_modeCoeff_smul_curlEigVec_le _ _ _)
      (inv_nonneg.mpr (euclidNormR_nonneg _))
  simpa [Finset.sum_const, Finset.card_pair (by decide : (1 : Fin 3) ≠ 2), nsmul_eq_mul] using
    (norm_sum_le ({1, 2} : Finset (Fin 3)) _).trans (Finset.sum_le_sum hterm)

private lemma summable_phiTerm {a : (Fin 3 → ℤ) → Vec3C} (ha : Summable fun m ↦ ‖a m‖)
    (b x : Vec3R) : Summable fun m ↦ modePlaneWave (latticeWaveVec b m) x • phiVec b a m :=
  .of_norm_bounded (ha.mul_left 3) fun m ↦ by
    rw [norm_smul, norm_modePlaneWave, one_mul]; exact norm_phiVec_le b a m

private lemma summable_psiTerm {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (ha : Summable fun m ↦ ‖a m‖) (x : Vec3R) :
    Summable fun m ↦ modePlaneWave (latticeWaveVec b m) x • psiVec b a m := by
  let B : ℝ := max (b 0) (max (b 1) (b 2))
  have hB : 0 < B := lt_of_lt_of_le (hb 0) (le_max_left _ _)
  refine .of_norm_bounded (ha.mul_left (6 * (B / (2 * Real.pi)))) fun m ↦ ?_
  rw [norm_smul, norm_modePlaneWave, one_mul]
  by_cases hm : m = 0; · simp only [psiVec, hm, ↓reduceIte, norm_zero]; positivity
  · have hinv : (euclidNormR (latticeWaveVec b m))⁻¹ ≤ B / (2 * Real.pi) := by
      rw [← one_div, show B / (2 * Real.pi) = 1 / (2 * Real.pi / B) by
        field_simp [hB.ne', Real.pi_ne_zero]]
      exact one_div_le_one_div_of_le (by positivity)
        (le_euclidNormR_latticeWaveVec_of_ne_zero hb hm)
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hinv (show 0 ≤ 3 * ‖a m‖ by positivity))
      (show (0 : ℝ) ≤ 2 by norm_num)
    linarith [norm_psiVec_le_of_ne_zero b a hm]

private lemma star_modePlaneWave (w x : Vec3R) :
    star (modePlaneWave w x) = modePlaneWave (-w) x := by
  rw [modePlaneWave_apply, modePlaneWave_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [neg_dotProduct]

private lemma complexFieldIm_tsum_eq_zero {f : (Fin 3 → ℤ) → Vec3C} (hsum : Summable f)
    (hsym : ∀ m, f (-m) = star (f m)) : complexFieldIm (∑' m, f m) = 0 := by
  ext i; rw [complexFieldIm_apply, Pi.zero_apply, ← Complex.conj_eq_iff_im, ← Complex.star_def]
  let P : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i
  have hPi : Summable fun m ↦ f m i := P.summable hsum
  have htsum_i : (∑' m, f m) i = ∑' m, f m i := P.map_tsum hsum
  rw [htsum_i]; change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∑' m, f m i) = ∑' m, f m i
  rw [(Complex.conjCLE : ℂ →L[ℝ] ℂ).map_tsum hPi, show (fun m ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (f m i)) = fun m ↦ f (-m) i from funext fun m ↦ (congr_fun (hsym m) i).symm]
  exact (Equiv.neg (Fin 3 → ℤ)).tsum_eq (fun m ↦ f m i)

private lemma eq_realToComplexVec_of_im_zero {F : Vec3C} (h : complexFieldIm F = 0) :
    F = realToComplexVec (complexFieldRe F) := by
  ext i; exact Complex.ext rfl (congr_fun h i)

/-- Vanishing of the imaginary part of `currentPhiC` when the Fourier series represents `Jg`. -/
theorem complexFieldIm_currentPhiC_eq_zero {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C} (ha : Summable fun m ↦ ‖a m‖) {Jg : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x))
    (x : Vec3R) : complexFieldIm (currentPhiC b a x) = 0 := by
  have hstar := fourierCoeff_neg_eq_star_of_real hb ha hJg
  have h0_im : complexFieldIm (a 0) = 0 := by ext i; exact fourierCoeff_zero_im_of_real hb ha hJg i
  have hsym : ∀ m, modePlaneWave (latticeWaveVec b (-m)) x • phiVec b a (-m) =
      star (modePlaneWave (latticeWaveVec b m) x • phiVec b a m) := fun m ↦ by
    by_cases hm : m = 0; · subst hm; simp [phiVec]
    · have hw := (latticeWaveVec_eq_zero_iff (fun i ↦ (hb i).ne') m).not.mpr hm
      simp only [phiVec, hm, neg_ne_zero.mpr hm, ↓reduceIte, latticeWaveVec_neg,
        ← star_modePlaneWave, hstar m, modeCoeff_neg_vec_zero hw, curlEigVec_zero_neg_vec hw]
      ext i; have h0i : star (curlEigVec (latticeWaveVec b m) 0 i) =
          curlEigVec (latticeWaveVec b m) 0 i := Complex.conj_eq_iff_im.mpr (curlEigVec_zero_im _ i)
      simp only [Pi.smul_apply, Pi.neg_apply, Pi.star_apply, smul_eq_mul, star_mul']; rw [h0i]; ring
  rw [currentPhiC_eq_add_tsum, complexFieldIm_add, h0_im,
    complexFieldIm_tsum_eq_zero (summable_phiTerm ha b x) hsym, zero_add]

/-- Reality identity `currentPhiC b a x = realToComplexVec (currentPhiR b a x)`. -/
theorem currentPhiC_eq_realToComplexVec {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C} (ha : Summable fun m ↦ ‖a m‖) {Jg : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x))
    (x : Vec3R) : currentPhiC b a x = realToComplexVec (currentPhiR b a x) :=
  eq_realToComplexVec_of_im_zero (complexFieldIm_currentPhiC_eq_zero hb ha hJg x)

/-- Vanishing of the imaginary part of `currentPsiC` when the Fourier series represents `Jg`. -/
theorem complexFieldIm_currentPsiC_eq_zero {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C} (ha : Summable fun m ↦ ‖a m‖) {Jg : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x))
    (x : Vec3R) : complexFieldIm (currentPsiC b a x) = 0 := by
  have hstar := fourierCoeff_neg_eq_star_of_real hb ha hJg
  have hsym : ∀ m, modePlaneWave (latticeWaveVec b (-m)) x • psiVec b a (-m) =
      star (modePlaneWave (latticeWaveVec b m) x • psiVec b a m) := fun m ↦ by
    by_cases hm : m = 0; · subst hm; simp [psiVec]
    · have hw := (latticeWaveVec_eq_zero_iff (fun i ↦ (hb i).ne') m).not.mpr hm
      simp only [psiVec, hm, neg_ne_zero.mpr hm, ↓reduceIte, latticeWaveVec_neg,
        ← star_modePlaneWave, hstar m, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        curlEigVal_neg_vec, modeCoeff_neg_vec_one hw, modeCoeff_neg_vec_two hw,
        curlEigVec_one_neg_vec hw, curlEigVec_two_neg_vec hw]
      ext i
      have h12 : (starRingEnd ℂ) (curlEigVec (latticeWaveVec b m) 1 i) =
          curlEigVec (latticeWaveVec b m) 2 i := (curlEigVec_two_eq_conj hw i).symm
      have h21 : (starRingEnd ℂ) (curlEigVec (latticeWaveVec b m) 2 i) =
          curlEigVec (latticeWaveVec b m) 1 i := by rw [← h12, starRingEnd_self_apply]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul',
        Complex.star_def, map_inv₀, Complex.conj_ofReal, h12, h21]
  rw [currentPsiC_eq_tsum]; exact complexFieldIm_tsum_eq_zero (summable_psiTerm hb ha x) hsym

/-- Reality identity `currentPsiC b a x = realToComplexVec (currentPsiR b a x)`. -/
theorem currentPsiC_eq_realToComplexVec {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C} (ha : Summable fun m ↦ ‖a m‖) {Jg : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x))
    (x : Vec3R) : currentPsiC b a x = realToComplexVec (currentPsiR b a x) :=
  eq_realToComplexVec_of_im_zero (complexFieldIm_currentPsiC_eq_zero hb ha hJg x)

/-! ### Differentiability and Spatial Curl Identities for $\phi$ and $\psi$ -/

private lemma differentiableAt_complexFieldRe {F : Vec3R → Vec3C} {x : Vec3R}
    (hF : DifferentiableAt ℝ F x) : DifferentiableAt ℝ (fun y ↦ complexFieldRe (F y)) x :=
  differentiableAt_pi.mpr fun i ↦ Complex.reCLM.differentiableAt.comp x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).differentiableAt.comp x hF)

private lemma realCurl3D_complexFieldRe {F : Vec3R → Vec3C} {x : Vec3R}
    (hF : DifferentiableAt ℝ F x) :
    realCurl3D (fun y ↦ complexFieldRe (F y)) x = complexFieldRe (curl3DC F x) := by
  have hpd : ∀ i j : Fin 3, partialDerivC i (fun y ↦ ((F y j).re : ℂ)) x =
      ((partialDerivC i (fun y ↦ F y j) x).re : ℂ) := fun i j ↦ by
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp x hF
    have hcomp : HasFDerivAt (fun y ↦ ((F y j).re : ℂ))
        ((Complex.ofRealCLM.comp Complex.reCLM).comp (fderiv ℝ (fun y ↦ F y j) x)) x :=
      (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp x hFj.hasFDerivAt
    rw [partialDerivC_def, hcomp.fderiv]; rfl
  ext k; rw [realCurl3D_def, complexFieldRe_apply, complexFieldRe_apply]
  fin_cases k <;> simp [curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two, hpd]

private lemma differentiableAt_realToComplex {u : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) : DifferentiableAt ℝ (fun y ↦ realToComplexVec (u y)) x :=
  differentiableAt_pi.mpr fun i ↦
    Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_pi.mp hu i)

private lemma realCurl3D_sub {u v : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    realCurl3D (fun y ↦ u y - v y) x = realCurl3D u x - realCurl3D v x := by
  rw [realCurl3D_def, show (fun y ↦ realToComplexVec (u y - v y)) = fun y ↦ realToComplexVec (u y)
      - realToComplexVec (v y) from funext fun _ ↦ realToComplexVec_sub _ _, curl3DC_sub
      (differentiableAt_realToComplex hu) (differentiableAt_realToComplex hv), complexFieldRe_sub,
    ← realCurl3D_def, ← realCurl3D_def]

private lemma realCurl3D_add {u v : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    realCurl3D (fun y ↦ u y + v y) x = realCurl3D u x + realCurl3D v x := by
  rw [realCurl3D_def, show (fun y ↦ realToComplexVec (u y + v y)) = fun y ↦ realToComplexVec (u y)
      + realToComplexVec (v y) from funext fun _ ↦ realToComplexVec_add _ _, curl3DC_add
      (differentiableAt_realToComplex hu) (differentiableAt_realToComplex hv), complexFieldRe_add,
    ← realCurl3D_def, ← realCurl3D_def]

private lemma realCurl3D_smul (c : ℝ) {u : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) : realCurl3D (fun y ↦ c • u y) x = c • realCurl3D u x := by
  rw [realCurl3D_def, show (fun y ↦ realToComplexVec (c • u y)) = fun y ↦ (c : ℂ) •
      realToComplexVec (u y) from funext fun _ ↦ realToComplexVec_smul _ _,
    curl3DC_smul (c : ℂ) (differentiableAt_realToComplex hu)]; ext i; simp [realCurl3D_def]

private lemma norm_phiFDeriv_le (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (m : Fin 3 → ℤ)
    (x : Vec3R) : ‖(modePlaneWave (latticeWaveVec b m) x • waveDotCLM
      (latticeWaveVec b m)).smulRight (phiVec b a m)‖ ≤
        6 * (euclidNormR (latticeWaveVec b m) * ‖a m‖) :=
  (norm_modePlaneWave_smul_fderiv_le _ _ _).trans <| by
    linarith [mul_le_mul_of_nonneg_left (norm_phiVec_le b a m)
      (euclidNormR_nonneg (latticeWaveVec b m))]

private lemma norm_psiFDeriv_le {b : Vec3R} (hb : ∀ i, 0 < b i) (a : (Fin 3 → ℤ) → Vec3C)
    (m : Fin 3 → ℤ) (x : Vec3R) : ‖(modePlaneWave (latticeWaveVec b m) x • waveDotCLM
      (latticeWaveVec b m)).smulRight (psiVec b a m)‖ ≤ 12 * ‖a m‖ :=
  (norm_modePlaneWave_smul_fderiv_le _ _ _).trans <| by
    by_cases hm : m = 0; · simp [psiVec, hm]
    · have hw_pos : 0 < euclidNormR (latticeWaveVec b m) := lt_of_lt_of_le
        (div_pos (by positivity) (lt_of_lt_of_le (hb 0) (le_max_left _ _)))
        (le_euclidNormR_latticeWaveVec_of_ne_zero hb hm)
      have h1 := mul_le_mul_of_nonneg_left (norm_psiVec_le_of_ne_zero b a hm) hw_pos.le
      have h2 : euclidNormR (latticeWaveVec b m) * (2 * ((euclidNormR (latticeWaveVec b m))⁻¹ *
          (3 * ‖a m‖))) = 6 * ‖a m‖ := by field_simp [hw_pos.ne']; ring
      linarith

private lemma hasFDerivAt_phiTsum {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) (x : Vec3R) :
    HasFDerivAt (fun y ↦ ∑' m, modePlaneWave (latticeWaveVec b m) y • phiVec b a m)
      (∑' m, (modePlaneWave (latticeWaveVec b m) x • waveDotCLM
        (latticeWaveVec b m)).smulRight (phiVec b a m)) x :=
  hasFDerivAt_tsum (hwa.mul_left 6) (fun _ y ↦ hasFDerivAt_modePlaneWave_smul _ _ y)
    (norm_phiFDeriv_le b a)
    (summable_phiTerm (summable_norm_of_summable_waveVec_mul_norm hb hwa) b 0) x

/-- Spatial differentiability of `currentPhiC` under weighted $\ell^1$ summability. -/
theorem differentiableAt_currentPhiC {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) (x : Vec3R) :
    DifferentiableAt ℝ (currentPhiC b a) x := by
  rw [show currentPhiC b a = fun y ↦ a 0 + ∑' m, modePlaneWave (latticeWaveVec b m) y • phiVec b a m
    from funext (currentPhiC_eq_add_tsum b a)]
  exact (differentiableAt_const _).add (hasFDerivAt_phiTsum hb hwa x).differentiableAt

/-- Spatial differentiability of `currentPhiR` under weighted $\ell^1$ summability. -/
theorem differentiableAt_currentPhiR {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) (x : Vec3R) :
    DifferentiableAt ℝ (currentPhiR b a) x :=
  differentiableAt_complexFieldRe (differentiableAt_currentPhiC hb hwa x)

/-- Spatial differentiability of `currentPsiC` under $\sum_m \|a_m\| < \infty$. -/
theorem differentiableAt_currentPsiC {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (ha : Summable fun m ↦ ‖a m‖) (x : Vec3R) : DifferentiableAt ℝ (currentPsiC b a) x := by
  rw [show currentPsiC b a = fun y ↦ ∑' m, modePlaneWave (latticeWaveVec b m) y • psiVec b a m from
    funext (currentPsiC_eq_tsum b a)]
  exact (hasFDerivAt_tsum (ha.mul_left 12) (fun _ y ↦ hasFDerivAt_modePlaneWave_smul _ _ y)
    (norm_psiFDeriv_le hb a) (summable_psiTerm hb ha 0) x).differentiableAt

/-- Spatial differentiability of `currentPsiR` under $\sum_m \|a_m\| < \infty$. -/
theorem differentiableAt_currentPsiR {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (ha : Summable fun m ↦ ‖a m‖) (x : Vec3R) : DifferentiableAt ℝ (currentPsiR b a) x :=
  differentiableAt_complexFieldRe (differentiableAt_currentPsiC hb ha x)

/-- Vanishing curl $\mathbf{curl}\,\phi = 0$ (`\label{sec:jg}`, L591). -/
theorem realCurl3D_currentPhiR_eq_zero {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) (x : Vec3R) :
    realCurl3D (currentPhiR b a) x = 0 := by
  have ha := summable_norm_of_summable_waveVec_mul_norm hb hwa
  have hcurlC : curl3DC (currentPhiC b a) x = 0 := by
    rw [show currentPhiC b a = fun y ↦ a 0 + ∑' m, modePlaneWave (latticeWaveVec b m) y •
        phiVec b a m from funext (currentPhiC_eq_add_tsum b a),
      curl3DC_add (differentiableAt_const _) (hasFDerivAt_phiTsum hb hwa x).differentiableAt,
      curl3DC_const, zero_add, curl3DC_tsum (hwa.mul_left 6)
        (fun _ y ↦ hasFDerivAt_modePlaneWave_smul _ _ y) (norm_phiFDeriv_le b a)
        (summable_phiTerm ha b 0) x]
    have hterm_zero : ∀ m, curl3DC (fun y ↦ modePlaneWave (latticeWaveVec b m) y • phiVec b a m) x =
        0 := fun m ↦ by
      by_cases hm : m = 0; · simp [phiVec, hm]
      · have hd0 : DifferentiableAt ℝ (fun y ↦ modePlaneWave (latticeWaveVec b m) y •
            curlEigVec (latticeWaveVec b m) 0) x :=
          (differentiableAt_planeWavePhase 1 (latticeWaveVec b m) x).smul_const _
        rw [show (fun y ↦ modePlaneWave (latticeWaveVec b m) y • phiVec b a m) = fun y ↦
            modeCoeff (latticeWaveVec b m) (a m) 0 • (modePlaneWave (latticeWaveVec b m) y •
              curlEigVec (latticeWaveVec b m) 0) from funext fun y ↦ by
            simp only [phiVec, hm, ↓reduceIte]; rw [smul_comm (modeCoeff _ _ 0)],
          curl3DC_smul _ hd0, curl3DC_curlEigVec_modePlaneWave, curlEigVal_zero]; simp
    simp_rw [hterm_zero]; simp
  change realCurl3D (fun y ↦ complexFieldRe (currentPhiC b a y)) x = 0
  rw [realCurl3D_complexFieldRe (differentiableAt_currentPhiC hb hwa x), hcurlC,
    complexFieldRe_zero]

private lemma curl3DC_psiMode {b : Vec3R} (hb : ∀ i, 0 < b i) (a : (Fin 3 → ℤ) → Vec3C)
    (m : Fin 3 → ℤ) (x : Vec3R) :
    curl3DC (fun y ↦ modePlaneWave (latticeWaveVec b m) y • psiVec b a m) x =
      (if m = 0 then 0 else modePlaneWave (latticeWaveVec b m) x • a m) -
        modePlaneWave (latticeWaveVec b m) x • phiVec b a m := by
  by_cases hm : m = 0; · simp [psiVec, phiVec, hm]
  · have hw := (latticeWaveVec_eq_zero_iff (fun i ↦ (hb i).ne') m).not.mpr hm
    have hd : ∀ d : Fin 3, DifferentiableAt ℝ (fun y ↦ modePlaneWave (latticeWaveVec b m) y •
        curlEigVec (latticeWaveVec b m) d) x :=
      fun _ ↦ (differentiableAt_planeWavePhase 1 (latticeWaveVec b m) x).smul_const _
    have ht : ∀ d : Fin 3, DifferentiableAt ℝ (fun y ↦ modeCoeff (latticeWaveVec b m) (a m) d •
        (modePlaneWave (latticeWaveVec b m) y • curlEigVec (latticeWaveVec b m) d)) x :=
      fun d ↦ (hd d).const_smul (modeCoeff (latticeWaveVec b m) (a m) d)
    have hdc : ∀ d : Fin 3, DifferentiableAt ℝ (fun y ↦ ((curlEigVal (latticeWaveVec b m) d : ℂ)⁻¹)
        • (modeCoeff (latticeWaveVec b m) (a m) d •
          (modePlaneWave (latticeWaveVec b m) y • curlEigVec (latticeWaveVec b m) d))) x :=
      fun d ↦ (ht d).const_smul ((curlEigVal (latticeWaveVec b m) d : ℂ)⁻¹)
    have hrew : (fun y ↦ modePlaneWave (latticeWaveVec b m) y • psiVec b a m) = fun y ↦
        ((curlEigVal (latticeWaveVec b m) 1 : ℂ)⁻¹) • (modeCoeff (latticeWaveVec b m) (a m) 1 •
          (modePlaneWave (latticeWaveVec b m) y • curlEigVec (latticeWaveVec b m) 1)) +
        ((curlEigVal (latticeWaveVec b m) 2 : ℂ)⁻¹) • (modeCoeff (latticeWaveVec b m) (a m) 2 •
          (modePlaneWave (latticeWaveVec b m) y • curlEigVec (latticeWaveVec b m) 2)) :=
      funext fun y ↦ by
        simp only [psiVec, hm, ↓reduceIte, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), smul_add]
        congr 1 <;> rw [smul_comm (modePlaneWave (latticeWaveVec b m) y),
          smul_comm (modePlaneWave (latticeWaveVec b m) y)]
    have hmul : ∀ d : Fin 3, d ≠ 0 → ((curlEigVal (latticeWaveVec b m) d : ℂ)⁻¹) •
        (modeCoeff (latticeWaveVec b m) (a m) d • ((curlEigVal (latticeWaveVec b m) d : ℂ) •
          (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) d))) =
        modeCoeff (latticeWaveVec b m) (a m) d • (modePlaneWave (latticeWaveVec b m) x •
          curlEigVec (latticeWaveVec b m) d) := fun d hd0 ↦ by
      have hne : (curlEigVal (latticeWaveVec b m) d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
        fin_cases d <;>
          first | exact absurd rfl hd0 | simp [curlEigVal_one, curlEigVal_two,
            (euclidNormR_pos hw).ne']
      rw [smul_comm (modeCoeff _ _ d), smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hrew, curl3DC_add (hdc 1) (hdc 2), curl3DC_smul _ (ht 1), curl3DC_smul _ (hd 1),
      curl3DC_smul _ (ht 2), curl3DC_smul _ (hd 2), curl3DC_curlEigVec_modePlaneWave,
      curl3DC_curlEigVec_modePlaneWave, hmul 1 (by decide), hmul 2 (by decide)]
    have hrecon := sum_modeCoeff_smul_curlEigVec (latticeWaveVec b m) (a m)
    rw [Fin.sum_univ_three, add_assoc, ← eq_sub_iff_add_eq'] at hrecon
    have hsub := congr_arg (fun v : Vec3C ↦ modePlaneWave (latticeWaveVec b m) x • v) hrecon
    rw [smul_add, smul_sub, smul_comm (modePlaneWave (latticeWaveVec b m) x) (modeCoeff _ _ 1),
      smul_comm (modePlaneWave (latticeWaveVec b m) x) (modeCoeff _ _ 2)] at hsub
    simpa [phiVec, hm] using hsub

/-- Curl equation $\mathbf{curl}\,\psi = J^g - \phi$ (`\label{sec:jg}`, L593). -/
theorem realCurl3D_currentPsiR_eq_sub {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (ha : Summable fun m ↦ ‖a m‖) {Jg : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x))
    (x : Vec3R) : realCurl3D (currentPsiR b a) x = Jg x - currentPhiR b a x := by
  have hcurl_tsum := curl3DC_tsum (ha.mul_left 12) (fun _ y ↦ hasFDerivAt_modePlaneWave_smul _ _ y)
    (norm_psiFDeriv_le hb a) (summable_psiTerm hb ha 0) x
  have hsum_nz : Summable fun m ↦ if m = 0 then 0 else modePlaneWave (latticeWaveVec b m) x • a m :=
    .of_norm_bounded ha fun m ↦ by
      by_cases hm : m = 0; · simp [hm]
      · simp only [hm, ↓reduceIte, norm_smul, norm_modePlaneWave, one_mul, le_rfl]
  have hsum_a : (∑' m, if m = 0 then 0 else modePlaneWave (latticeWaveVec b m) x • a m) =
      realToComplexVec (Jg x) - a 0 := by
    have hsplit := (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp [Finset.notMem_singleton.mp hm] : Summable fun m : Fin 3 → ℤ ↦
        if m = 0 then a 0 else (0 : Vec3C)).tsum_add hsum_nz
    rw [show (fun m : Fin 3 → ℤ ↦ (if m = 0 then a 0 else (0 : Vec3C)) + (if m = 0 then 0 else
        modePlaneWave (latticeWaveVec b m) x • a m)) = fun m ↦ modePlaneWave (latticeWaveVec b m) x
        • a m from funext fun m ↦ by by_cases hm : m = 0 <;> simp [hm], hJg x, tsum_ite_eq]
      at hsplit
    exact eq_sub_of_add_eq' hsplit.symm
  have hcurlC : curl3DC (currentPsiC b a) x = realToComplexVec (Jg x) - currentPhiC b a x := by
    rw [show currentPsiC b a = fun y ↦ ∑' m, modePlaneWave (latticeWaveVec b m) y • psiVec b a m
      from funext (currentPsiC_eq_tsum b a), hcurl_tsum]
    simp_rw [curl3DC_psiMode hb a _ x]
    rw [hsum_nz.tsum_sub (summable_phiTerm ha b x), hsum_a, currentPhiC_eq_add_tsum]; abel
  change realCurl3D (fun y ↦ complexFieldRe (currentPsiC b a y)) x = Jg x - currentPhiR b a x
  rw [realCurl3D_complexFieldRe (differentiableAt_currentPsiC hb ha x), hcurlC, complexFieldRe_sub,
    complexFieldRe_realToComplexVec, currentPhiR_def]

/-! ### Theorem `\ref{theorem-main-3}` and Non-Vacuity -/

/-- Theorem `\ref{theorem-main-3}` (`\label{sec:jg}`, L568--587): reduction from
`\eqref{maxsys a-2}`--`\eqref{IV-2}` to `IsRealMaxwellSolution 1 1`, proved under the Case-1
weighted-$\ell^1$ repair `hwa` (literal $C^1$ + Fourier hypothesis is refuted in
`GeneratorCounterexample.lean`). -/
theorem currentReduction_solves {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖)
    {Jg H₀ E₀ : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x))
    {V U : ℝ → Vec3R → Vec3R}
    (hVU : IsRealMaxwellSolution 1 1 V U (fun x ↦ H₀ x - currentPsiR b a x) E₀) :
    IsRealMaxwellSolutionWithCurrent 1 1 (fun _ ↦ Jg) (fun t x ↦ V t x + currentPsiR b a x)
      (fun t x ↦ U t x - t • currentPhiR b a x) H₀ E₀ := by
  have ha := summable_norm_of_summable_waveVec_mul_norm hb hwa
  obtain ⟨hV_sp, hU_sp, hV_tm, hU_tm, hV_eq, hU_eq, hV0, hU0⟩ :=
    (isRealMaxwellSolution_def _ _ _ _ _ _).mp hVU
  refine ⟨fun t x ↦ (hV_sp t x).add (differentiableAt_currentPsiR hb ha x),
    fun t x ↦ (hU_sp t x).sub ((differentiableAt_currentPhiR hb hwa x).const_smul t),
    fun t x ↦ (hV_tm t x).add (differentiableAt_const _),
    fun t x ↦ (hU_tm t x).sub (differentiableAt_id.smul_const (currentPhiR b a x)),
    fun t x ↦ ?_, fun t x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hdt : HasDerivAt (fun s ↦ V s x + currentPsiR b a x) (timeDerivR V t x + 0) t :=
      (hV_tm t x).hasDerivAt.add (hasDerivAt_const t _)
    have hphi_smul : DifferentiableAt ℝ (fun y ↦ t • currentPhiR b a y) x :=
      (differentiableAt_currentPhiR hb hwa x).const_smul t
    change timeDerivR (fun s y ↦ V s y + currentPsiR b a y) t x =
      (-1⁻¹) • realCurl3D (fun y ↦ U t y - t • currentPhiR b a y) x
    rw [timeDerivR_def, hdt.deriv, add_zero, hV_eq t x, realCurl3D_sub (hU_sp t x) hphi_smul,
      realCurl3D_smul t (differentiableAt_currentPhiR hb hwa x),
      realCurl3D_currentPhiR_eq_zero hb hwa x, smul_zero, sub_zero]
  · have hdt : HasDerivAt (fun s ↦ U s x - s • currentPhiR b a x)
        (timeDerivR U t x - (1 : ℝ) • currentPhiR b a x) t :=
      (hU_tm t x).hasDerivAt.sub ((hasDerivAt_id t).smul_const (currentPhiR b a x))
    change timeDerivR (fun s y ↦ U s y - s • currentPhiR b a y) t x =
      1⁻¹ • realCurl3D (fun y ↦ V t y + currentPsiR b a y) x - Jg x
    rw [timeDerivR_def, hdt.deriv, one_smul, hU_eq t x,
      realCurl3D_add (hV_sp t x) (differentiableAt_currentPsiR hb ha x),
      realCurl3D_currentPsiR_eq_sub hb ha hJg x]; simp only [inv_one, one_smul]; abel
  · change V 0 x + currentPsiR b a x = H₀ x; rw [hV0 x, sub_add_cancel]
  · change U 0 x - (0 : ℝ) • currentPhiR b a x = E₀ x; rw [hU0 x, zero_smul, sub_zero]

/-- Explicit closed-form solution of `\eqref{maxsys a-2}`--`\eqref{IV-2}` when $(H_0 - \psi, E_0)$
is a single Fourier mode. -/
theorem currentReduction_singleMode_solves {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) {Jg : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x))
    (w : Vec3R) (c : Vec3C) : IsRealMaxwellSolutionWithCurrent 1 1 (fun _ ↦ Jg)
      (fun t x ↦ modeUnscaledH 1 1 w c t x + currentPsiR b a x)
      (fun t x ↦ modeUnscaledE 1 1 w c t x - t • currentPhiR b a x)
      (fun x ↦ modeUnscaledH 1 1 w c 0 x + currentPsiR b a x)
      (fun x ↦ modeUnscaledE 1 1 w c 0 x) := by
  have hhom := modePhysicalSolution_solves one_pos one_pos w c
  simp only [Real.sqrt_one, inv_one, one_smul] at hhom
  exact currentReduction_solves hb hwa hJg (by simpa only [add_sub_cancel_right] using hhom)

/-- Non-vacuity witness for `currentReduction_solves` with $J^g, \phi, \psi, H_0, E_0 \neq 0$. -/
theorem exists_currentReduction_nontrivial :
    ∃ (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (Jg H₀ E₀ : Vec3R → Vec3R) (V U : ℝ → Vec3R → Vec3R),
      (∀ i, 0 < b i) ∧ (Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) ∧
      (∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x)) ∧
      Jg ≠ 0 ∧ H₀ ≠ 0 ∧ E₀ ≠ 0 ∧ currentPhiR b a ≠ 0 ∧ currentPsiR b a ≠ 0 ∧
      IsRealMaxwellSolution 1 1 V U (fun x ↦ H₀ x - currentPsiR b a x) E₀ ∧
      IsRealMaxwellSolutionWithCurrent 1 1 (fun _ ↦ Jg)
        (fun t x ↦ V t x + currentPsiR b a x)
        (fun t x ↦ U t x - t • currentPhiR b a x) H₀ E₀ := by
  let b : Vec3R := ![1, 1, 1]; let m₀ : Fin 3 → ℤ := ![1, 0, 0]
  let a : (Fin 3 → ℤ) → Vec3C := fun m ↦
    if m = 0 then ![1, 0, 0] else if m = m₀ ∨ m = -m₀ then ![0, 1, 0] else 0
  let Jg : Vec3R → Vec3R := fun x ↦ ![1, 2 * Real.cos (2 * Real.pi * x 0), 0]
  let w : Vec3R := ![0, 1, 0]; let c : Vec3C := ![1, 0, Complex.I]
  let V := modeUnscaledH 1 1 w c; let U := modeUnscaledE 1 1 w c
  let H₀ : Vec3R → Vec3R := fun x ↦ V 0 x + currentPsiR b a x
  let E₀ : Vec3R → Vec3R := fun x ↦ U 0 x
  have hb : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have hm0_ne : m₀ ≠ 0 := fun h ↦ by simpa [m₀] using congr_fun h 0
  have hneg_ne : -m₀ ≠ 0 := neg_ne_zero.mpr hm0_ne
  have hm0_ne_neg : m₀ ≠ -m₀ := fun h ↦ by have := congr_fun h 0; simp [m₀] at this
  have hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖ :=
    summable_of_ne_finset_zero (s := {0, m₀, -m₀}) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [a, hm.1, hm.2.1, hm.2.2]
  have hJg : ∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) =
      realToComplexVec (Jg x) := fun x ↦ by
    rw [tsum_eq_sum (s := {0, m₀, -m₀}) fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [a, hm.1, hm.2.1, hm.2.2],
      Finset.sum_insert (by simp [hm0_ne.symm, hneg_ne.symm]),
      Finset.sum_insert (by simp [hm0_ne_neg]), Finset.sum_singleton]
    have hdot : latticeWaveVec b m₀ ⬝ᵥ x = 2 * Real.pi * x 0 := by
      simp [b, m₀, latticeWaveVec, dotProduct, Fin.sum_univ_three]
    have hcos : Complex.exp (Complex.I * ((2 * Real.pi * x 0 : ℝ) : ℂ)) +
        Complex.exp (-(Complex.I * ((2 * Real.pi * x 0 : ℝ) : ℂ))) =
        ((2 * Real.cos (2 * Real.pi * x 0) : ℝ) : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, show -(↑(2 * Real.pi * x 0) * Complex.I) =
        ((-(2 * Real.pi * x 0) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
    rw [show a 0 = ![1, 0, 0] by simp [a], show a m₀ = ![0, 1, 0] by simp [a, hm0_ne],
      show a (-m₀) = ![0, 1, 0] by simp [a, hneg_ne], latticeWaveVec_zero, modePlaneWave_zero_vec,
      one_smul]
    ext i; fin_cases i
    · simp [Jg, latticeWaveVec_neg]
    · simpa [Jg, latticeWaveVec_neg, modePlaneWave_apply, neg_dotProduct, hdot, mul_neg]
        using hcos
    · simp [Jg, latticeWaveVec_neg]
  have hphi_eq : ∀ x, currentPhiR b a x = ![1, 0, 0] := fun x ↦ by
    have hzero : ∀ m, (if m = 0 then 0 else modeCoeff (latticeWaveVec b m) (a m) 0 •
        (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) 0)) = 0 :=
          fun m ↦ by
      by_cases hm : m = 0; · simp [hm]
      have hwk := (latticeWaveVec_eq_zero_iff (fun i ↦ (hb i).ne') m).not.mpr hm
      have hcoeff : modeCoeff (latticeWaveVec b m) (a m) 0 = 0 := by
        by_cases hm1 : m = m₀ ∨ m = -m₀
        · have hm_c1 : m 1 = 0 := by rcases hm1 with rfl | rfl <;> rfl
          rw [modeCoeff_eq_hermitianDot, hermitianDot_def]
          simp [a, hm, hm1, Fin.sum_univ_three, curlEigVec, hwk, curlEigVec1, hm_c1]
        · simp [a, hm, hm1]
      simp only [hm, ↓reduceIte, hcoeff, zero_smul]
    ext i; rw [currentPhiR_apply, currentPhiC_def]
    simp only [hzero, tsum_zero, add_zero, show a 0 = ![1, 0, 0] by simp [a]]; fin_cases i <;> simp
  have hJg_ne : Jg ≠ 0 := fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [Jg] at h0
  have hE0_ne : E₀ ≠ 0 := fun h ↦ by
    simpa [E₀, U, modeUnscaledE_apply, modeSingleEvolution_zero_time, c] using
      congr_fun (congr_fun h 0) 0
  have hphi_ne : currentPhiR b a ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; rw [hphi_eq] at h0; simp at h0
  have hpsi_ne : currentPsiR b a ≠ 0 := fun h ↦ by
    have ha := summable_norm_of_summable_waveVec_mul_norm hb hwa
    have hcurl := realCurl3D_currentPsiR_eq_sub hb ha hJg 0
    have hzero : realCurl3D (0 : Vec3R → Vec3R) 0 = 0 := by ext i; simp [realCurl3D_def]
    rw [h, hzero] at hcurl; have h1 := congr_fun hcurl 1; simp [Jg, hphi_eq] at h1
  have hH0_ne : H₀ ≠ 0 := fun h ↦ by
    let x₁ : Vec3R := ![0, Real.pi, 0]
    have hpsi_eq : currentPsiR b a x₁ = currentPsiR b a 0 := by
      rw [currentPsiR_def, currentPsiR_def]; congr 1; rw [currentPsiC_def, currentPsiC_def]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m = 0; · simp [hm]
      by_cases hm1 : m = m₀ ∨ m = -m₀
      · have hdot : latticeWaveVec b m ⬝ᵥ x₁ = 0 := by
          rcases hm1 with rfl | rfl <;> simp [b, m₀, x₁, latticeWaveVec, dotProduct,
            Fin.sum_univ_three]
        simp [hm, modePlaneWave_apply, hdot]
      · simp [hm, a, hm1]
    have h0 := congr_fun (congr_fun h 0) 2; have h1 := congr_fun (congr_fun h x₁) 2
    have hV0 : V 0 0 2 = 1 := by simp [V, modeUnscaledH_apply, modeSingleEvolution_zero_time, c]
    have hVx1 : V 0 x₁ 2 = -1 := by
      simp [V, modeUnscaledH_apply, modeSingleEvolution_zero_time, modePlaneWave_apply, w, x₁,
        dotProduct, Fin.sum_univ_three, c, mul_comm Complex.I, Complex.exp_pi_mul_I]
    have hps2 := congr_fun hpsi_eq 2
    simp only [H₀, Pi.zero_apply, Pi.add_apply] at h0 h1; linarith
  have hhom : IsRealMaxwellSolution 1 1 V U (fun x ↦ H₀ x - currentPsiR b a x) E₀ := by
    simpa only [H₀, add_sub_cancel_right, Real.sqrt_one, inv_one, one_smul] using
      modePhysicalSolution_solves one_pos one_pos w c
  exact ⟨b, a, Jg, H₀, E₀, V, U, hb, hwa, hJg, hJg_ne, hH0_ne, hE0_ne, hphi_ne, hpsi_ne, hhom,
    currentReduction_solves hb hwa hJg hhom⟩

end Papers.arxiv_2602_19191
