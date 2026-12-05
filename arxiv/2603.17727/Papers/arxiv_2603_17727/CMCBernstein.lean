module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.CodazziAndSecondForm
public import Papers.arxiv_2603_17727.ZMCBernstein
public import Papers.arxiv_2603_17727.CMCRepresentation

import Mathlib.Analysis.Convex.Contractible

/-!
# Bernstein-Type Theorems for Entire CMC Graphs in $\mathbb{Q}^3_+$

This module formalizes Section 3.1's horosphere congruence remark, Section 4's conformal second
fundamental form formula `\eqref{Eq:202601140915PM}`, Propositions 4.8 and 4.9, and the Main
Theorem (`\label{thm:Berntypeq3+}`) of Akamine–Lee–Yang (`arXiv:2603.17727v1`).

## Main declarations

* `secondFundForm_horosphereGraph_exp_neg`: conformal second fundamental form formula
  `\eqref{Eq:202601140915PM}` in terms of `ω = -ln τ`.
* `areCongruentInLightCone_standardHorosphere_of_isLightConeHorosphere`,
  `areCongruentInLightCone_of_isLightConeHorosphere`: every horosphere in `ℚ³₊` is congruent to
  `standardHorosphere`, and all horospheres are congruent to each other (Section 3.1, line 448).
* `modelSphereHeight`, `meanCurvature_modelSphereHeight`, `gaussianCurvature_modelSphereHeight`,
  `range_horosphereGraph_modelSphereHeight_eq`, `isLightConeSphere_modelSphereSection`: the
  punctured sphere `t = √(-H₀/2)(u² + v² + 1)` (`\eqref{Eq:202507072027}`).
* `not_isLightConeHypersphere_modelSphereSection`,
  `not_isLightConeHypersphere_range_modelSphereGraph`: verification of the note at
  `BernsteinTypeTheoremsInLightCone.tex` line 699 (`\eqref{Eq:202507072027}` is a punctured
  sphere, not a hypersphere).
* `prop_negative_cmc_bernstein`: Proposition 4.8 (`\label{prop:negative}`).
* `not_exists_entire_cmc_pos_horosphereGraph`: Proposition 4.9 (`\label{prop:positive}`).
* `bernstein_cmc_graph_theorem`: Main Theorem (`\label{thm:Berntypeq3+}`).

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`):
  - Section 3.1 (line 448): congruence of all horospheres in `ℚ³₊`.
  - Section 4 (`\eqref{Eq:202601140915PM}`): `secondFundForm_horosphereGraph_exp_neg`.
  - Section 4.2: Proposition 4.8 (`\label{prop:negative}`, `\eqref{Eq:202507072027}`),
    Proposition 4.9 (`\label{prop:positive}`).
  - Introduction: Main Theorem (`\label{thm:Berntypeq3+}`).

-/

public noncomputable section

open Complex Filter Function Metric OnePoint Set Topology
open scoped ComplexConjugate Manifold MatrixGroups

namespace Papers.arxiv_2603_17727

/-! ### 1. Second Fundamental Form of `τ = e^{-ω}` (`\eqref{Eq:202601140915PM}`) -/

section OmegaSecondFundForm

private lemma fderiv_exp_neg {ω : ℂ → ℝ} {U : Set ℂ} (hUo : IsOpen U)
    (hω1 : ContDiffOn ℝ 1 ω U) :
    ∀ z ∈ U, fderiv ℝ (fun w ↦ Real.exp (-ω w)) z =
      (-Real.exp (-ω z)) • fderiv ℝ ω z := by
  intro z hz
  have hωd : DifferentiableAt ℝ ω z :=
    (hω1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hz)
  have hd0 := (Real.hasDerivAt_exp (-ω z)).comp_hasFDerivAt z hωd.hasFDerivAt.neg
  have hd : HasFDerivAt (fun w ↦ Real.exp (-ω w)) (Real.exp (-ω z) • -fderiv ℝ ω z) z := hd0
  rw [hd.fderiv]
  ext v; simp [smul_eq_mul]

private lemma sndFDeriv_exp_neg_apply {ω : ℂ → ℝ} {U : Set ℂ} (hUo : IsOpen U)
    (hω2 : ContDiffOn ℝ 2 ω U) {z : ℂ} (hz : z ∈ U) (v₁ v₂ : ℂ) :
    fderiv ℝ (fderiv ℝ (fun w ↦ Real.exp (-ω w))) z v₁ v₂ =
      Real.exp (-ω z) * (fderiv ℝ ω z v₁ * fderiv ℝ ω z v₂ -
        fderiv ℝ (fderiv ℝ ω) z v₁ v₂) := by
  have hev : fderiv ℝ (fun w ↦ Real.exp (-ω w)) =ᶠ[𝓝 z]
      fun w ↦ (-Real.exp (-ω w)) • fderiv ℝ ω w :=
    Filter.Eventually.mono (hUo.mem_nhds hz) (fderiv_exp_neg hUo (hω2.of_le (by norm_num)))
  have hωd : DifferentiableAt ℝ ω z :=
    (hω2.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hz)
  have hsc : HasFDerivAt (fun w ↦ -Real.exp (-ω w))
      (Real.exp (-ω z) • fderiv ℝ ω z) z := by
    have h0 := (Real.hasDerivAt_exp (-ω z)).comp_hasFDerivAt z hωd.hasFDerivAt.neg
    have h1 : HasFDerivAt (fun w ↦ Real.exp (-ω w)) (Real.exp (-ω z) • -fderiv ℝ ω z) z := h0
    convert h1.neg using 1; ext u; simp
  have hfd_d : HasFDerivAt (fderiv ℝ ω) (fderiv ℝ (fderiv ℝ ω) z) z :=
    (((hω2.contDiffAt (hUo.mem_nhds hz)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsmul : HasFDerivAt (fun w ↦ -Real.exp (-ω w) • fderiv ℝ ω w)
      (-Real.exp (-ω z) • fderiv ℝ (fderiv ℝ ω) z +
        (Real.exp (-ω z) • fderiv ℝ ω z).smulRight (fderiv ℝ ω z)) z := hsc.smul hfd_d
  rw [hev.fderiv_eq, hsmul.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- **Section 4 (`\eqref{Eq:202601140915PM}`)**: second fundamental form of the horosphere graph
`X(z) = Φ(z, e^{-ω(z)})` in terms of `ω = -ln τ`. -/
theorem secondFundForm_horosphereGraph_exp_neg {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hω3 : ContDiffOn ℝ 3 ω U) {z : ℂ} (hz : z ∈ U) :
    secondFundForm (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) z =
      Matrix.of
        ![![fderiv ℝ (fderiv ℝ ω) z 1 1, fderiv ℝ (fderiv ℝ ω) z 1 Complex.I],
          ![fderiv ℝ (fderiv ℝ ω) z 1 Complex.I,
            fderiv ℝ (fderiv ℝ ω) z Complex.I Complex.I]] -
        (1 / 2 : ℝ) • Matrix.of
          ![![fderiv ℝ ω z 1 ^ 2 - fderiv ℝ ω z Complex.I ^ 2,
              2 * fderiv ℝ ω z 1 * fderiv ℝ ω z Complex.I],
            ![2 * fderiv ℝ ω z 1 * fderiv ℝ ω z Complex.I,
              -(fderiv ℝ ω z 1 ^ 2) + fderiv ℝ ω z Complex.I ^ 2]] := by
  let τ : ℂ → ℝ := fun w ↦ Real.exp (-ω w)
  have hω2 : ContDiffOn ℝ 2 ω U := hω3.of_le (by norm_num)
  have hτ2 : ContDiffOn ℝ 2 τ U := (Real.contDiff_exp.comp_contDiffOn hω2.neg)
  have hτ3 : ContDiffOn ℝ 3 τ U := (Real.contDiff_exp.comp_contDiffOn hω3.neg)
  have hτ : IsHorosphereGraphOn τ U :=
    isHorosphereGraphOn_iff.mpr ⟨hUo, hτ2, fun _ _ ↦ Real.exp_pos _⟩
  rw [secondFundForm_horosphereGraph hτ hτ3 hz]
  have h1 : fderiv ℝ τ z 1 = -Real.exp (-ω z) * fderiv ℝ ω z 1 := by
    rw [fderiv_exp_neg hUo (hω3.of_le (by norm_num)) z hz]; simp
  have hI : fderiv ℝ τ z Complex.I = -Real.exp (-ω z) * fderiv ℝ ω z Complex.I := by
    rw [fderiv_exp_neg hUo (hω3.of_le (by norm_num)) z hz]; simp
  have h11 := sndFDeriv_exp_neg_apply hUo hω2 hz 1 1
  have h1I := sndFDeriv_exp_neg_apply hUo hω2 hz 1 Complex.I
  have hII := sndFDeriv_exp_neg_apply hUo hω2 hz Complex.I Complex.I
  have hexp_ne : Real.exp (-ω z) ≠ 0 := (Real.exp_pos _).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, smul_eq_mul, τ,
      h1, hI, h11, h1I, hII]
  · simp only [↓reduceIte]; field_simp [hexp_ne]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; field_simp [hexp_ne]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; field_simp [hexp_ne]; ring
  · simp only [↓reduceIte]; field_simp [hexp_ne]; ring

end OmegaSecondFundForm

/-! ### 2. Congruence of All Horospheres in $\mathbb{Q}^3_+$ (Section 3.1, line 448) -/

section HorosphereCongruence

private lemma isHermitian_diag_eq {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian)
    (i : Fin 2) : ((X i i).re : ℂ) = X i i := by
  have him : (star (X i i)).im = (X i i).im := congrArg Complex.im (hX.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at him
  exact Complex.ext (by simp) (by simp; linarith)

private lemma exists_unit_vector_sl2_north {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ lightConePos) :
    ∃ (r : ℝ) (U : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      0 < r ∧ sl2Action U M = r • northRayMatrix := by
  obtain ⟨hMH, hM_null, hM_tr⟩ := mem_lightConePos_iff.mp hM
  have hdiag := nonneg_re_diag_of_mem_lightConePos hM
  have hdet0 : M.det = 0 := by
    have h1 := hermInnerC_of_isHermitian hMH hMH
    rw [hM_null, Complex.ofReal_zero, hermInnerC_self, neg_eq_zero] at h1
    exact h1
  have h00 := isHermitian_diag_eq hMH 0
  have h11 := isHermitian_diag_eq hMH 1
  have h10 : M 1 0 = star (M 0 1) := (hMH.apply 1 0).symm
  have htr : 0 < (M 0 0).re + (M 1 1).re := by
    simpa [Matrix.trace_fin_two, Complex.add_re] using hM_tr
  have hstar_re (x : ℝ) : star (x : ℂ) = (x : ℂ) := by simp
  have hrank : ∃ (r : ℝ) (u₀ u₁ : ℂ), 0 < r ∧
      (star u₀ * u₀ + star u₁ * u₁ = 1) ∧
      M = (r : ℝ) • Matrix.of ![![u₀ * star u₀, u₀ * star u₁],
        ![u₁ * star u₀, u₁ * star u₁]] := by
    set r : ℝ := (M 0 0).re + (M 1 1).re
    have hr_ne : r ≠ 0 := htr.ne'
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr htr
    have hsr_sq : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt htr.le
    by_cases h0pos : 0 < (M 0 0).re
    · set a : ℝ := (M 0 0).re
      set b : ℝ := (M 1 1).re
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0pos.ne'
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr h0pos
      have hsa_sq : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast Real.sq_sqrt h0pos.le
      let u₀ : ℂ := ((Real.sqrt a / Real.sqrt r : ℝ) : ℂ)
      let u₁ : ℂ := M 1 0 / ((Real.sqrt a * Real.sqrt r : ℝ) : ℂ)
      have hu₀ : u₀ = (Real.sqrt a : ℂ) / (Real.sqrt r : ℂ) := by
        simp [u₀, Complex.ofReal_div]
      have hu₁ : u₁ = M 1 0 / ((Real.sqrt a : ℂ) * (Real.sqrt r : ℂ)) := by
        simp [u₁, Complex.ofReal_mul]
      have hsu₀ : star u₀ = (Real.sqrt a : ℂ) / (Real.sqrt r : ℂ) := by
        rw [hu₀, star_div₀, hstar_re, hstar_re]
      have hsu₁ : star u₁ = star (M 1 0) / ((Real.sqrt a : ℂ) * (Real.sqrt r : ℂ)) := by
        rw [hu₁, star_div₀, star_mul, hstar_re, hstar_re, mul_comm (Real.sqrt r : ℂ)]
      have hdet_mul : M 1 0 * star (M 1 0) = ((a * b : ℝ) : ℂ) := by
        rw [Matrix.det_fin_two] at hdet0
        have h01 : M 0 1 = star (M 1 0) := by rw [h10, star_star]
        rw [← h00, ← h11, h01] at hdet0
        push_cast; linear_combination -hdet0
      have heq1 : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by rw [← sq, hsa_sq]
      have heq2 : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by rw [← sq, hsr_sq]
      have hmul_prod : star (M 1 0) * M 1 0 = ((a * b : ℝ) : ℂ) := by
        rw [mul_comm, hdet_mul]
      have hnorm : star u₀ * u₀ + star u₁ * u₁ = 1 := by
        rw [hsu₀, hu₀, hsu₁, hu₁]
        calc ((Real.sqrt a : ℂ) / (Real.sqrt r : ℂ)) *
              ((Real.sqrt a : ℂ) / (Real.sqrt r : ℂ)) +
              (star (M 1 0) / ((Real.sqrt a : ℂ) * (Real.sqrt r : ℂ))) *
              (M 1 0 / ((Real.sqrt a : ℂ) * (Real.sqrt r : ℂ)))
            = ((Real.sqrt a : ℂ) * (Real.sqrt a : ℂ)) /
                ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) +
              (star (M 1 0) * M 1 0) /
                (((Real.sqrt a : ℂ) * (Real.sqrt a : ℂ)) *
                  ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ))) := by ring
          _ = (a : ℂ) / (r : ℂ) + ((a * b : ℝ) : ℂ) / ((a : ℂ) * (r : ℂ)) := by
              rw [heq1, heq2, hmul_prod]
          _ = ((a : ℂ) + (b : ℂ)) / (r : ℂ) := by push_cast; field_simp [ha_ne]
          _ = (r : ℂ) / (r : ℂ) := by
              have hab : (a : ℂ) + (b : ℂ) = (r : ℂ) := by dsimp only [r, a, b]; push_cast; rfl
              rw [hab]
          _ = 1 := div_self (Complex.ofReal_ne_zero.mpr hr_ne)
      refine ⟨r, u₀, u₁, htr, hnorm, ?_⟩
      have hsa_ne : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsa.ne'
      have hsr_ne : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsr.ne'
      have hr_C : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
      · rw [← h00, hsu₀, hu₀]
        calc (a : ℂ) = (r : ℂ) * ((Real.sqrt a : ℂ) * (Real.sqrt a : ℂ)) /
              ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) := by
                rw [heq1, heq2]; field_simp [hr_C]
          _ = (r : ℂ) * ((Real.sqrt a : ℂ) / (Real.sqrt r : ℂ) *
              ((Real.sqrt a : ℂ) / (Real.sqrt r : ℂ))) := by ring
      · have h01 : M 0 1 = star (M 1 0) := by rw [h10, star_star]
        rw [h01, hsu₁, hu₀]
        calc star (M 1 0)
            = (r : ℂ) * (Real.sqrt a : ℂ) * star (M 1 0) /
                ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) * (Real.sqrt a : ℂ)) := by
              rw [heq2]; field_simp [hsa_ne, hr_C]
          _ = (r : ℂ) * ((Real.sqrt a : ℂ) / (Real.sqrt r : ℂ) *
              (star (M 1 0) / ((Real.sqrt a : ℂ) * (Real.sqrt r : ℂ)))) := by ring
      · rw [hsu₀, hu₁]
        calc M 1 0 = (r : ℂ) * M 1 0 / ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) := by
              rw [heq2]; field_simp [hr_C]
          _ = (r : ℂ) * (M 1 0 / ((Real.sqrt a : ℂ) * (Real.sqrt r : ℂ)) *
              ((Real.sqrt a : ℂ) / (Real.sqrt r : ℂ))) := by field_simp [hsa_ne]
      · rw [← h11, hsu₁, hu₁]
        calc (b : ℂ) = ((a * b : ℝ) : ℂ) / (a : ℂ) := by push_cast; field_simp [ha_ne]
          _ = (M 1 0 * star (M 1 0)) / (a : ℂ) := by rw [hdet_mul]
          _ = (r : ℂ) * (M 1 0 * star (M 1 0)) /
              (((Real.sqrt a : ℂ) * (Real.sqrt a : ℂ)) *
                ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ))) := by
              rw [heq1, heq2]; field_simp [ha_ne, hr_C]
          _ = (r : ℂ) * (M 1 0 / ((Real.sqrt a : ℂ) * (Real.sqrt r : ℂ)) *
              (star (M 1 0) / ((Real.sqrt a : ℂ) * (Real.sqrt r : ℂ)))) := by ring
    · have h0re : (M 0 0).re = 0 := le_antisymm (not_lt.mp h0pos) hdiag.1
      have hM00 : M 0 0 = 0 := by rw [← h00, h0re, Complex.ofReal_zero]
      have hM10 : M 1 0 = 0 := by
        rw [Matrix.det_fin_two, hM00, zero_mul, zero_sub, neg_eq_zero,
          show M 0 1 = star (M 1 0) by rw [h10, star_star], mul_comm,
          mul_eq_zero, star_eq_zero, or_self] at hdet0
        exact hdet0
      have hM01 : M 0 1 = 0 := by
        calc M 0 1 = star (star (M 0 1)) := (star_star _).symm
          _ = star (M 1 0) := by rw [h10]
          _ = 0 := by rw [hM10, star_zero]
      have hr_eq : r = (M 1 1).re := by dsimp only [r]; rw [h0re, zero_add]
      refine ⟨r, 0, 1, htr, by simp, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul, star_zero, star_one,
          mul_zero, mul_one]
      · exact hM00
      · exact hM01
      · exact hM10
      · rw [← h11, hr_eq]
  obtain ⟨r, u₀, u₁, hr_pos, hnorm, hMeq⟩ := hrank
  let U : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨Matrix.of ![![star u₀, star u₁], ![-u₁, u₀]], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, sub_neg_eq_add]
      exact hnorm⟩
  refine ⟨r, U, hr_pos, ?_⟩
  rw [hMeq, sl2Action_def]
  have hsu : (star u₀ * u₀ + star u₁ * u₁ : ℂ) = 1 := hnorm
  have hsuc : (u₀ * star u₀ + u₁ * star u₁ : ℂ) = 1 := by linear_combination hsu
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      U, Complex.real_smul, star_neg, star_star, northRayMatrix_zero_zero,
      northRayMatrix_zero_one, northRayMatrix_one_zero, northRayMatrix_one_one,
      mul_one, mul_zero]
  · calc (star u₀ * ((r : ℂ) * (u₀ * star u₀)) + star u₁ * ((r : ℂ) * (u₁ * star u₀))) * u₀ +
          (star u₀ * ((r : ℂ) * (u₀ * star u₁)) + star u₁ * ((r : ℂ) * (u₁ * star u₁))) * u₁
        = (r : ℂ) * (star u₀ * u₀ + star u₁ * u₁) * (star u₀ * u₀ + star u₁ * u₁) := by ring
      _ = (r : ℂ) := by rw [hsu]; ring
  · ring
  · ring
  · ring

private lemma hermInner_northRayMatrix (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner X northRayMatrix = -(1 / 2) * (X 1 1).re := by
  rw [hermInner_def, hermInnerC_eq_entries]
  simp [northRayMatrix_zero_zero, northRayMatrix_zero_one, northRayMatrix_one_zero,
    northRayMatrix_one_one]

private lemma hermInner_northRayMatrix_hyperplaneNormal (a b c d : ℝ) :
    hermInner northRayMatrix (hyperplaneNormal a b c d) = a := by
  rw [hermInner_comm, hermInner_northRayMatrix, hyperplaneNormal_def]
  simp [hermMatrix_one_one]; ring

/-- **Section 3.1 (line 448)**: Every horosphere `S` of `ℚ³₊` is congruent in `Isom(ℚ³₊)` to the
standard horosphere `standardHorosphere`. -/
theorem areCongruentInLightCone_standardHorosphere_of_isLightConeHorosphere
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hS : IsLightConeHorosphere S) :
    AreCongruentInLightCone S standardHorosphere := by
  obtain ⟨⟨p₀, hp₀⟩, n, k, hnH, -, hnn, hk_ne, hS_eq⟩ := isLightConeHorosphere_iff.mp hS
  have hp₀_eq : p₀ ∈ lorentzHyperplane n k ∧ p₀ ∈ lightConePos := by
    rwa [hS_eq, Set.mem_inter_iff] at hp₀
  let n₁ : Matrix (Fin 2) (Fin 2) ℂ := k⁻¹ • n
  have hn₁H : n₁.IsHermitian := hnH.smul (IsSelfAdjoint.all _)
  have hn₁_null : hermInner n₁ n₁ = 0 := by
    rw [hermInner_smul_left, hermInner_smul_right, hnn, mul_zero, mul_zero]
  have hn₁_pos : 0 < hermInner n₁ p₀ := by
    rw [hermInner_smul_left, hermInner_comm n p₀,
      (mem_lorentzHyperplane_iff.mp hp₀_eq.1).2, inv_mul_cancel₀ hk_ne]
    exact zero_lt_one
  have hn₁_neg : n₁ ∈ lightConeNeg :=
    mem_lightConeNeg_of_hermInner_pos hp₀_eq.2 hn₁H hn₁_null hn₁_pos
  have hneg_n₁ : -n₁ ∈ lightConePos := by
    obtain ⟨hn₁H', hn₁0, hn₁tr⟩ := mem_lightConeNeg_iff.mp hn₁_neg
    exact mem_lightConePos_iff.mpr ⟨hn₁H'.neg,
      by simpa [hermInner_neg_left, hermInner_neg_right] using hn₁0, by simpa using hn₁tr⟩
  obtain ⟨r, U, hr_pos, hU_eq⟩ := exists_unit_vector_sl2_north hneg_n₁
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hS_sub : S ⊆ lightConePos := by rw [hS_eq]; exact Set.inter_subset_right
  have himg_par : sl2Action U '' S = parallelHorosphere (r / 2) := by
    have hn_eq : S = lorentzHyperplane n₁ 1 ∩ lightConePos := by
      rw [hS_eq]
      ext X; simp only [Set.mem_inter_iff, mem_lorentzHyperplane_iff, n₁]
      refine ⟨fun ⟨⟨hXH, hXn⟩, hXl⟩ ↦ ⟨⟨hXH, ?_⟩, hXl⟩, fun ⟨⟨hXH, hXn₁⟩, hXl⟩ ↦ ⟨⟨hXH, ?_⟩, hXl⟩⟩
      · rw [hermInner_smul_right, hXn, inv_mul_cancel₀ hk_ne]
      · rw [hermInner_smul_right] at hXn₁
        calc hermInner X n = k * (k⁻¹ * hermInner X n) := by field_simp [hk_ne]
          _ = k * 1 := by rw [hXn₁]
          _ = k := mul_one k
    have hneg : sl2Action U n₁ = (-r) • northRayMatrix := by
      have h1 : sl2Action U (-n₁) = -sl2Action U n₁ := by simp [sl2Action_def]
      rw [hU_eq] at h1
      have h2 : (-r) • northRayMatrix = -(r • northRayMatrix) := by
        ext i j; simp [Complex.real_smul]
      rw [h2, h1, neg_neg]
    ext Y
    simp only [Set.mem_image, hn_eq, Set.mem_inter_iff, mem_lorentzHyperplane_iff,
      mem_parallelHorosphere_iff]
    constructor
    · rintro ⟨X, ⟨⟨hXH, hXn₁⟩, hXl⟩, rfl⟩
      refine ⟨(sl2Action_mem_lightConePos_iff U).mpr hXl, ?_⟩
      have hpair : hermInner (sl2Action U X) ((-r) • northRayMatrix) = 1 := by
        rw [← hneg, hermInner_sl2Action, hXn₁]
      rw [hermInner_smul_right, hermInner_northRayMatrix] at hpair
      have h11 : (r / 2) * (sl2Action U X 1 1).re = 1 := by linarith
      field_simp [hr_pos.ne'] at h11 ⊢; linarith
    · rintro ⟨hYl, hY11⟩
      refine ⟨sl2Action U⁻¹ Y, ⟨⟨isHermitian_sl2Action U⁻¹ (mem_lightConePos_iff.mp hYl).1, ?_⟩,
        (sl2Action_mem_lightConePos_iff U⁻¹).mpr hYl⟩, sl2Action_sl2Action_inv U Y⟩
      rw [← hermInner_sl2Action U (sl2Action U⁻¹ Y) n₁, sl2Action_sl2Action_inv, hneg,
        hermInner_smul_right, hermInner_northRayMatrix, hY11]
      field_simp [hr_pos.ne']
  have hcong1 : AreCongruentInLightCone S (parallelHorosphere (r / 2)) :=
    (areCongruentInLightCone_iff hS_sub).mpr ⟨U, Or.inl himg_par.symm⟩
  exact hcong1.trans (areCongruentInLightCone_parallelHorosphere hr2_pos).symm

/-- **Section 3.1 (line 448)**: Any two horospheres `S₁, S₂` of `ℚ³₊` are congruent to each other
in `Isom(ℚ³₊)`. -/
theorem areCongruentInLightCone_of_isLightConeHorosphere
    {S₁ S₂ : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hS₁ : IsLightConeHorosphere S₁)
    (hS₂ : IsLightConeHorosphere S₂) : AreCongruentInLightCone S₁ S₂ :=
  (areCongruentInLightCone_standardHorosphere_of_isLightConeHorosphere hS₁).trans
    (areCongruentInLightCone_standardHorosphere_of_isLightConeHorosphere hS₂).symm

end HorosphereCongruence

/-! ### 3. Model Punctured Sphere (`\eqref{Eq:202507072027}`) and Line 699 Discrepancy -/

section ModelSphere

/-- Model punctured sphere height `τ(z) = √(-H₀/2) * (|z|² + 1)` (`\eqref{Eq:202507072027}`,
Main Theorem (2)) for `H₀ < 0`. -/
@[expose] def modelSphereHeight (H₀ : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (-H₀ / 2) * (‖z‖ ^ 2 + 1)

lemma modelSphereHeight_def (H₀ : ℝ) (z : ℂ) :
    modelSphereHeight H₀ z = Real.sqrt (-H₀ / 2) * (‖z‖ ^ 2 + 1) := rfl

lemma modelSphereHeight_eq_hyperplaneHeight (H₀ : ℝ) :
    modelSphereHeight H₀ =
      hyperplaneHeight (Real.sqrt (-H₀ / 2)) (Real.sqrt (-H₀ / 2)) 0 0 := by
  ext z
  simp only [modelSphereHeight_def, hyperplaneHeight_def, zero_mul, add_zero]
  ring

lemma modelSphereHeight_pos {H₀ : ℝ} (hH₀ : H₀ < 0) (z : ℂ) :
    0 < modelSphereHeight H₀ z :=
  mul_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)

/-- Explicit matrix formula `\eqref{Eq:202507072027}` for the model punctured sphere graph. -/
theorem horosphereGraph_modelSphereHeight {H₀ : ℝ} (hH₀ : H₀ < 0) (z : ℂ) :
    horosphereGraph (modelSphereHeight H₀) z =
      (Real.sqrt (-2 / H₀) / (1 + ‖z‖ ^ 2)) • halfSpaceBase z := by
  rw [horosphereGraph_apply, modelSphereHeight_def]
  congr 1
  have h1 : Real.sqrt (-H₀ / 2) * Real.sqrt (-2 / H₀) = 1 := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ -H₀ / 2)]
    have heq : (-H₀ / 2) * (-2 / H₀) = 1 := by field_simp [hH₀.ne]
    rw [heq, Real.sqrt_one]
  have hs_ne : Real.sqrt (-H₀ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hden_ne : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  calc (Real.sqrt (-H₀ / 2) * (‖z‖ ^ 2 + 1))⁻¹
      = (Real.sqrt (-H₀ / 2) * Real.sqrt (-2 / H₀)) /
          (Real.sqrt (-H₀ / 2) * (1 + ‖z‖ ^ 2)) := by
        rw [h1]; field_simp [hs_ne, hden_ne]; ring
    _ = Real.sqrt (-2 / H₀) / (1 + ‖z‖ ^ 2) := by rw [mul_div_mul_left _ _ hs_ne]

/-- For `H₀ < 0`, `modelSphereHeight H₀` defines an entire horosphere graph. -/
theorem isEntireHorosphereGraph_modelSphereHeight {H₀ : ℝ} (hH₀ : H₀ < 0) :
    IsEntireHorosphereGraph (modelSphereHeight H₀) := by
  rw [modelSphereHeight_eq_hyperplaneHeight, isEntireHorosphereGraph_hyperplaneHeight_iff]
  left
  have ha : 0 < Real.sqrt (-H₀ / 2) := Real.sqrt_pos.mpr (by linarith)
  exact ⟨ha, by simp; linarith⟩

/-- Mean curvature of the model punctured sphere `\eqref{Eq:202507072027}` equals `H₀`. -/
theorem meanCurvature_modelSphereHeight {H₀ : ℝ} (hH₀ : H₀ < 0) (z : ℂ) :
    meanCurvature (horosphereGraph (modelSphereHeight H₀))
        (graphGaussMap (modelSphereHeight H₀))
        (fun w ↦ -Real.log (modelSphereHeight H₀ w)) z = H₀ := by
  have hpos := modelSphereHeight_pos hH₀ z
  rw [modelSphereHeight_eq_hyperplaneHeight] at hpos ⊢
  rw [meanCurvature_hyperplaneHeight _ _ 0 0 hpos]
  have hsq : Real.sqrt (-H₀ / 2) ^ 2 = -H₀ / 2 := Real.sq_sqrt (by linarith)
  nlinarith

/-- Gaussian curvature of the model punctured sphere `\eqref{Eq:202507072027}` equals `H₀²`. -/
theorem gaussianCurvature_modelSphereHeight {H₀ : ℝ} (hH₀ : H₀ < 0) (z : ℂ) :
    gaussianCurvature (horosphereGraph (modelSphereHeight H₀))
        (graphGaussMap (modelSphereHeight H₀))
        (fun w ↦ -Real.log (modelSphereHeight H₀ w)) z = H₀ ^ 2 := by
  have hτ : IsHorosphereGraphOn (modelSphereHeight H₀) univ :=
    isEntireHorosphereGraph_iff_univ.mp (isEntireHorosphereGraph_modelSphereHeight hH₀)
  have hgc := gaussianCurvature_horosphereGraph hτ (mem_univ z)
  have hmc := meanCurvature_modelSphereHeight hH₀ z
  have hzz : realDerivZZ (modelSphereHeight H₀) z = 0 := by
    rw [modelSphereHeight_eq_hyperplaneHeight]
    exact realDerivZZ_hyperplaneHeight _ _ 0 0 z
  rw [hmc, hzz, norm_zero, zero_pow two_ne_zero, mul_zero] at hgc
  linarith

/-- The Gaussian curvature of the model punctured sphere is bounded below. -/
theorem bddBelow_gaussianCurvature_modelSphereHeight {H₀ : ℝ} (hH₀ : H₀ < 0) :
    BddBelow (Set.range fun z : ℂ ↦
      gaussianCurvature (horosphereGraph (modelSphereHeight H₀))
        (graphGaussMap (modelSphereHeight H₀))
        (fun w ↦ -Real.log (modelSphereHeight H₀ w)) z) :=
  ⟨H₀ ^ 2, by rintro _ ⟨z, rfl⟩; dsimp only; rw [gaussianCurvature_modelSphereHeight hH₀ z]⟩

/-- The image of `horosphereGraph (modelSphereHeight H₀)` is precisely the punctured sphere
`lorentzHyperplane (hyperplaneNormal a a 0 0) 1 ∩ puncturedLightConePos` (`a = √(-H₀/2)`),
which equals the ambient sphere minus the single ray point `√(-2/H₀) • northRayMatrix`. -/
theorem range_horosphereGraph_modelSphereHeight_eq {H₀ : ℝ} (hH₀ : H₀ < 0) :
    let a := Real.sqrt (-H₀ / 2)
    let S₀ := lorentzHyperplane (hyperplaneNormal a a 0 0) 1 ∩ lightConePos
    Set.range (horosphereGraph (modelSphereHeight H₀)) = S₀ ∩ puncturedLightConePos ∧
      Set.range (horosphereGraph (modelSphereHeight H₀)) =
        S₀ \ {Real.sqrt (-2 / H₀) • northRayMatrix} := by
  intro a S₀
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.sqrt (-2 / H₀) = a⁻¹ := by
    have hmul : a * Real.sqrt (-2 / H₀) = 1 := by
      dsimp only [a]
      rw [← Real.sqrt_mul (by linarith : 0 ≤ -H₀ / 2)]
      have heq : (-H₀ / 2) * (-2 / H₀) = 1 := by field_simp [hH₀.ne]
      rw [heq, Real.sqrt_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hfirst : Set.range (horosphereGraph (modelSphereHeight H₀)) =
      S₀ ∩ puncturedLightConePos := by
    ext X
    simp only [Set.mem_range, Set.mem_inter_iff, S₀]
    constructor
    · rintro ⟨z, rfl⟩
      have hpos := modelSphereHeight_pos hH₀ z
      have hhyp : horosphereGraph (modelSphereHeight H₀) z ∈
          lorentzHyperplane (hyperplaneNormal a a 0 0) 1 := by
        rw [horosphereGraph_def, modelSphereHeight_eq_hyperplaneHeight]
        exact (halfSpaceMapC_mem_lorentzHyperplane_iff
          (modelSphereHeight_eq_hyperplaneHeight H₀ ▸ hpos) z).mpr rfl
      have hpunc : horosphereGraph (modelSphereHeight H₀) z ∈ puncturedLightConePos := by
        rw [horosphereGraph_def, halfSpaceMapC_def]
        refine mem_puncturedLightConePos_iff.mpr ⟨?_, ?_⟩
        · exact smul_mem_lightConePos (inv_pos.mpr hpos) (mem_lightConePos_iff.mpr
            ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
              by rw [hermInner_def, hermInnerC_self, Matrix.det_fin_two]
                 simp [Complex.mul_conj, Complex.sq_norm],
              by simp only [Matrix.trace_fin_two, halfSpaceBase_zero_zero, halfSpaceBase_one_one,
                  Complex.add_re, Complex.ofReal_re, Complex.one_re]; positivity⟩)
        · simp [Complex.real_smul, hpos]
      exact ⟨⟨hhyp, (mem_puncturedLightConePos_iff.mp hpunc).1⟩, hpunc⟩
    · rintro ⟨⟨hXh, _⟩, hXp⟩
      let p := halfSpaceEquiv.symm ⟨X, hXp⟩
      have hp : halfSpaceMap p.1 p.2.1 p.2.2.1 = X :=
        (halfSpaceEquiv_apply_coe p).symm.trans
          (congrArg Subtype.val (halfSpaceEquiv.apply_symm_apply ⟨X, hXp⟩))
      let z : ℂ := (p.1 : ℂ) + Complex.I * (p.2.1 : ℂ)
      have hz_eq : halfSpaceMapC z p.2.2.1 = X := by rw [← halfSpaceMap_def, hp]
      have ht_eq : p.2.2.1 = modelSphereHeight H₀ z := by
        rw [modelSphereHeight_eq_hyperplaneHeight]
        exact (halfSpaceMapC_mem_lorentzHyperplane_iff p.2.2.2 z).mp (hz_eq.symm ▸ hXh)
      exact ⟨z, by rw [horosphereGraph_def, ← ht_eq, hz_eq]⟩
  refine ⟨hfirst, ?_⟩
  rw [hfirst, h1]
  ext X
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, S₀]
  constructor
  · rintro ⟨⟨hXh, hXl⟩, hXp⟩
    refine ⟨⟨hXh, hXl⟩, fun heq ↦ ?_⟩
    rw [heq] at hXp
    have h11 := (mem_puncturedLightConePos_iff.mp hXp).2
    simp at h11
  · rintro ⟨⟨hXh, hXl⟩, hne⟩
    refine ⟨⟨hXh, hXl⟩, ?_⟩
    by_contra hnp
    have hdiff : X ∈ lightConePos \ puncturedLightConePos := ⟨hXl, hnp⟩
    rw [lightConePos_diff_puncturedLightConePos, mem_lightlikeRay_iff] at hdiff
    obtain ⟨c, hc, rfl⟩ := hdiff
    have hin := (mem_lorentzHyperplane_iff.mp hXh).2
    rw [hermInner_smul_left, hermInner_northRayMatrix_hyperplaneNormal] at hin
    have hc_eq : c = a⁻¹ := eq_inv_of_mul_eq_one_left hin
    exact hne (by rw [hc_eq])

/-- For `H₀ < 0`, the unpunctured hyperplane section `S₀` of `\eqref{Eq:202507072027}` is a sphere
of `ℚ³₊`. -/
theorem isLightConeSphere_modelSphereSection {H₀ : ℝ} (hH₀ : H₀ < 0) :
    let a := Real.sqrt (-H₀ / 2)
    IsLightConeSphere (lorentzHyperplane (hyperplaneNormal a a 0 0) 1 ∩ lightConePos) := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hclass := (hyperplane_punctured_section_classification a a 0 0).1
  exact (hclass.mpr ⟨ha, by simp; linarith⟩).2

private lemma eq_zero_of_hermInner_halfSpaceBase_four_pts {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hMH : M.IsHermitian)
    (h0 : hermInner (halfSpaceBase 0) M = 0)
    (h1 : hermInner (halfSpaceBase 1) M = 0)
    (hm1 : hermInner (halfSpaceBase (-1)) M = 0)
    (hI : hermInner (halfSpaceBase Complex.I) M = 0) : M = 0 := by
  let m := hermCoords M
  have hM_eq : M = hermMatrix m := (hermMatrix_hermCoords hMH).symm
  have hf (z : ℂ) : hermInner (halfSpaceBase z) M =
      (z.re ^ 2 + z.im ^ 2) * (-(m 0 - m 3) / 2) + (-(m 0 + m 3) / 2) +
        z.re * m 1 + z.im * m 2 := by
    rw [hM_eq, hermInner_def, hermInnerC_eq_entries]
    simp [halfSpaceBase_zero_zero, halfSpaceBase_zero_one, halfSpaceBase_one_zero,
      halfSpaceBase_one_one, hermMatrix_zero_zero, hermMatrix_zero_one, hermMatrix_one_zero,
      hermMatrix_one_one, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hf 0] at h0; rw [hf 1] at h1; rw [hf (-1)] at hm1; rw [hf Complex.I] at hI
  simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, zero_mul, zero_add, neg_zero, one_pow] at h0 h1 hm1 hI
  have hm0 : m 0 = 0 := by linarith
  have hm1' : m 1 = 0 := by linarith
  have hm2' : m 2 = 0 := by linarith
  have hm3 : m 3 = 0 := by linarith
  rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [hm0, hm1', hm2', hm3]

/-- **Section 4.2 (`BernsteinTypeTheoremsInLightCone.tex` line 699)**: the ambient
hyperplane section of `\eqref{Eq:202507072027}` is not a hypersphere of `ℚ³₊`. -/
theorem not_isLightConeHypersphere_modelSphereSection {H₀ : ℝ} (hH₀ : H₀ < 0) :
    let a := Real.sqrt (-H₀ / 2)
    ¬ IsLightConeHypersphere (lorentzHyperplane (hyperplaneNormal a a 0 0) 1 ∩ lightConePos) := by
  intro a hhyp
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hS_ne :
      (lorentzHyperplane (hyperplaneNormal a a 0 0) 1 ∩ puncturedLightConePos).Nonempty := by
    have hr := (range_horosphereGraph_modelSphereHeight_eq hH₀).1
    have h0 : horosphereGraph (modelSphereHeight H₀) 0 ∈
        Set.range (horosphereGraph (modelSphereHeight H₀)) := ⟨0, rfl⟩
    rw [hr] at h0
    exact ⟨_, h0.1.1, h0.2⟩
  have hT := (hyperplane_punctured_section_classification a a 0 0).2.2.1.mp ⟨hS_ne, hhyp⟩
  rcases hT with ⟨ha0, _⟩ | ⟨_, hlt⟩ | ⟨haneg, _⟩
  · linarith
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div] at hlt
    linarith
  · linarith

/-- **Section 4.2 (`BernsteinTypeTheoremsInLightCone.tex` line 699)**: the punctured
graph image `Set.range (horosphereGraph (modelSphereHeight H₀))` itself is neither a hypersphere
nor an unpunctured sphere of `ℚ³₊`. -/
theorem not_isLightConeHypersphere_range_modelSphereGraph {H₀ : ℝ} (hH₀ : H₀ < 0) :
    ¬ IsLightConeHypersphere (Set.range (horosphereGraph (modelSphereHeight H₀))) ∧
      ¬ IsLightConeSphere (Set.range (horosphereGraph (modelSphereHeight H₀))) := by
  set a := Real.sqrt (-H₀ / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hcommon : ∀ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
      n.IsHermitian → k ≠ 0 →
      Set.range (horosphereGraph (modelSphereHeight H₀)) = lorentzHyperplane n k ∩ lightConePos →
      hermInner n n < 0 ∧ a⁻¹ • northRayMatrix ∈ lorentzHyperplane n k ∩ lightConePos := by
    intro n k hnH hk hEq
    let m := hyperplaneNormal a a 0 0
    have hz_mem (z : ℂ) : hermInner (halfSpaceBase z) (n - k • m) = 0 := by
      have hmem : horosphereGraph (modelSphereHeight H₀) z ∈
          lorentzHyperplane n k ∩ lightConePos := by rw [← hEq]; exact ⟨z, rfl⟩
      have hn : hermInner (horosphereGraph (modelSphereHeight H₀) z) n = k :=
        (mem_lorentzHyperplane_iff.mp hmem.1).2
      have hm : hermInner (horosphereGraph (modelSphereHeight H₀) z) m = 1 := by
        rw [horosphereGraph_def, modelSphereHeight_eq_hyperplaneHeight]
        exact (mem_lorentzHyperplane_iff.mp ((halfSpaceMapC_mem_lorentzHyperplane_iff
          (modelSphereHeight_eq_hyperplaneHeight H₀ ▸ modelSphereHeight_pos hH₀ z) z).mpr rfl)).2
      rw [horosphereGraph_def, halfSpaceMapC_def, hermInner_smul_left] at hn hm
      have htau : 0 < modelSphereHeight H₀ z := modelSphereHeight_pos hH₀ z
      rw [inv_mul_eq_iff_eq_mul₀ htau.ne'] at hn hm
      rw [hermInner_sub_right, hermInner_smul_right, hn, hm]; ring
    have hM0 : n - k • m = 0 := eq_zero_of_hermInner_halfSpaceBase_four_pts
      (hnH.sub ((isHermitian_hyperplaneNormal a a 0 0).smul (IsSelfAdjoint.all k)))
      (hz_mem 0) (hz_mem 1) (hz_mem (-1)) (hz_mem Complex.I)
    have hn_eq : n = k • m := sub_eq_zero.mp hM0
    refine ⟨?_, ?_⟩
    · rw [hn_eq, hermInner_smul_left, hermInner_smul_right, hermInner_hyperplaneNormal_self]
      have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
      nlinarith
    · have hp : a⁻¹ • northRayMatrix ∈ lightConePos :=
        smul_mem_lightConePos (inv_pos.mpr ha) northRayMatrix_mem_lightConePos
      refine Set.mem_inter (mem_lorentzHyperplane_iff.mpr ⟨(mem_lightConePos_iff.mp hp).1, ?_⟩) hp
      rw [hn_eq, hermInner_smul_right, hermInner_smul_left,
        hermInner_northRayMatrix_hyperplaneNormal]
      field_simp [ha.ne']
  refine ⟨?_, ?_⟩
  · rw [isLightConeHypersphere_iff]
    rintro ⟨_, n, k, hnH, hpos, hk, hEq⟩
    have h1 := (hcommon n k hnH hk hEq).1
    linarith
  · rw [isLightConeSphere_iff]
    rintro ⟨_, n, k, hnH, _, hk, hEq⟩
    have hp := (hcommon n k hnH hk hEq).2
    rw [← hEq] at hp
    rcases hp with ⟨z, hz⟩
    have hre : (horosphereGraph (modelSphereHeight H₀) z 1 1).re =
        ((a⁻¹ : ℝ) • northRayMatrix 1 1).re := congrArg Complex.re (congrFun (congrFun hz 1) 1)
    have hpos := inv_pos.mpr (modelSphereHeight_pos hH₀ z)
    simp only [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_one_one, Complex.real_smul,
      mul_one, Complex.ofReal_re, northRayMatrix_one_one, mul_zero, Complex.zero_re] at hre
    linarith

end ModelSphere

/-! ### 4. Proposition 4.8 (`\label{prop:negative}`), Proposition 4.9 (`\label{prop:positive}`),
and Main Theorem (`\label{thm:Berntypeq3+}`) -/

section BernsteinTheorems

private lemma isSimplyConnected_univ_complex : IsSimplyConnected (univ : Set ℂ) :=
  have : ContractibleSpace (univ : Set ℂ) := Convex.contractibleSpace convex_univ univ_nonempty
  SimplyConnectedSpace.ofContractible _

private lemma isLightConeSphere_of_areCongruentInLightCone
    {S₁ S₂ : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hS₁ : IsLightConeSphere S₁)
    (hcong : AreCongruentInLightCone S₁ S₂) : IsLightConeSphere S₂ := by
  obtain ⟨hne, n, k, hnH, hnn, hk, hEq⟩ := isLightConeSphere_iff.mp hS₁
  have hS₁_sub : S₁ ⊆ lightConePos := by rw [hEq]; exact Set.inter_subset_right
  rw [isLightConeSphere_iff]
  rcases (areCongruentInLightCone_iff hS₁_sub).mp hcong with ⟨A, hA | hA⟩
  · subst hA
    let n' := sl2Action A n
    refine ⟨hne.image (sl2Action A), n', k, isHermitian_sl2Action A hnH,
      by simpa [n'] using hnn, hk, ?_⟩
    ext Y; simp only [Set.mem_image, hEq, Set.mem_inter_iff, mem_lorentzHyperplane_iff]
    constructor
    · rintro ⟨X, ⟨⟨hXH, hXn⟩, hXl⟩, rfl⟩
      exact ⟨⟨isHermitian_sl2Action A hXH, by simpa [n'] using hXn⟩,
        (sl2Action_mem_lightConePos_iff A).mpr hXl⟩
    · rintro ⟨⟨_, hYn⟩, hYl⟩
      refine ⟨sl2Action A⁻¹ Y, ⟨⟨isHermitian_sl2Action A⁻¹ (mem_lightConePos_iff.mp hYl).1, ?_⟩,
        (sl2Action_mem_lightConePos_iff A⁻¹).mpr hYl⟩, sl2Action_sl2Action_inv A Y⟩
      rwa [← hermInner_sl2Action A (sl2Action A⁻¹ Y) n, sl2Action_sl2Action_inv]
  · subst hA
    let n' := sl2Action A (hermReflect n)
    refine ⟨hne.image (sl2Action A ∘ hermReflect), n', k,
      isHermitian_sl2Action A (isHermitian_hermReflect hnH), by simpa [n'] using hnn, hk, ?_⟩
    ext Y; simp only [Set.mem_image, Function.comp_apply, hEq, Set.mem_inter_iff,
      mem_lorentzHyperplane_iff]
    constructor
    · rintro ⟨X, ⟨⟨hXH, hXn⟩, hXl⟩, rfl⟩
      exact ⟨⟨isHermitian_sl2Action A (isHermitian_hermReflect hXH),
        by simpa [n'] using hXn⟩,
        (sl2Action_mem_lightConePos_iff A).mpr (hermReflect_mem_lightConePos_iff.mpr hXl)⟩
    · rintro ⟨⟨_, hYn⟩, hYl⟩
      refine ⟨hermReflect (sl2Action A⁻¹ Y), ⟨⟨isHermitian_hermReflect
        (isHermitian_sl2Action A⁻¹ (mem_lightConePos_iff.mp hYl).1), ?_⟩,
        hermReflect_mem_lightConePos_iff.mpr ((sl2Action_mem_lightConePos_iff A⁻¹).mpr hYl)⟩,
        by rw [hermReflect_hermReflect, sl2Action_sl2Action_inv]⟩
      rw [← hermInner_hermReflect (hermReflect (sl2Action A⁻¹ Y)) n, hermReflect_hermReflect,
        ← hermInner_sl2Action A (sl2Action A⁻¹ Y) (hermReflect n), sl2Action_sl2Action_inv]
      exact hYn

private lemma sl2Action_halfSpaceBase_quad (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (z : ℂ) :
    let a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    let b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    let c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    let d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    c * z + d ≠ 0 →
    sl2Action A (halfSpaceBase z) =
      (‖c * z + d‖ ^ 2 : ℝ) • halfSpaceBase ((a * z + b) / (c * z + d)) := by
  intro a b c d hden
  set w : ℂ := (a * z + b) / (c * z + d)
  have h1 : a * z + b = w * (c * z + d) := by dsimp only [w]; rw [div_mul_cancel₀ _ hden]
  have hnorm_z : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_w : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_d : ((‖c * z + d‖ ^ 2 : ℝ) : ℂ) = (c * z + d) * star (c * z + d) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [sl2Action_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, halfSpaceBase_zero_zero, halfSpaceBase_zero_one,
      halfSpaceBase_one_zero, halfSpaceBase_one_one, Matrix.smul_apply, Complex.real_smul,
      hnorm_z, hnorm_w, hnorm_d, mul_one]
  · dsimp only [a, b, c, d]
    calc (a * (z * star z) + b * star z) * star a + (a * z + b) * star b
        = (a * z + b) * star (a * z + b) := by simp; ring
      _ = (w * (c * z + d)) * star (w * (c * z + d)) := by rw [h1]
      _ = ((c * z + d) * star (c * z + d)) * (w * star w) := by simp; ring
  · dsimp only [a, b, c, d]
    calc (a * (z * star z) + b * star z) * star c + (a * z + b) * star d
        = (a * z + b) * star (c * z + d) := by simp; ring
      _ = (w * (c * z + d)) * star (c * z + d) := by rw [h1]
      _ = (c * z + d) * star (c * z + d) * w := by ring
  · dsimp only [a, b, c, d]
    calc (c * (z * star z) + d * star z) * star a + (c * z + d) * star b
        = (c * z + d) * star (a * z + b) := by simp; ring
      _ = (c * z + d) * star (w * (c * z + d)) := by rw [h1]
      _ = (c * z + d) * star (c * z + d) * star w := by simp; ring
  · dsimp only [a, b, c, d]
    calc (c * (z * star z) + d * star z) * star c + (c * z + d) * star d
        = (c * z + d) * star (c * z + d) := by simp; ring

private lemma sl2Action_smul_real {A : Matrix.SpecialLinearGroup (Fin 2) ℂ} (r : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : sl2Action A (r • M) = r • sl2Action A M := by
  ext i j; simp [sl2Action_def, Matrix.mul_apply, Complex.real_smul]; ring

private lemma moebius_affine_deriv_eq {a b c d : ℂ} (hdet : a * d - b * c = 1) {z : ℂ}
    (hden : c * z + d ≠ 0) :
    deriv (fun w : ℂ ↦ (a * w + b) / (c * w + d)) z = (c * z + d) ^ (-2 : ℤ) := by
  have hd := (((hasDerivAt_id' z).const_mul a).add_const b).div
    (((hasDerivAt_id' z).const_mul c).add_const d) hden
  rw [show (fun w : ℂ ↦ (a * w + b) / (c * w + d)) =
      ((fun w ↦ a * w + b) / fun w ↦ c * w + d) from rfl, hd.deriv]
  simp only [mul_one]
  have hnum : a * (c * z + d) - (a * z + b) * c = 1 := by linear_combination hdet
  rw [hnum, one_div, ← zpow_natCast, ← zpow_neg]
  norm_num

private lemma moebius_inv_deriv_eq {a b c d : ℂ} (hdet : a * d - b * c = 1) {z : ℂ}
    (hczd : c * z + d = 0) :
    c ≠ 0 ∧ a * z + b ≠ 0 ∧
      deriv (fun w : ℂ ↦ (c * w + d) / (a * w + b)) z = c / (a * z + b) := by
  have hc0 : c ≠ 0 := by
    intro hc; rw [hc, zero_mul, zero_add] at hczd
    rw [hc, hczd] at hdet
    simp at hdet
  have hazb : a * z + b ≠ 0 := by
    intro h0
    have hlin : (a * d - b * c) * z = d * (a * z + b) - b * (c * z + d) := by ring
    rw [hdet, h0, hczd, mul_zero, mul_zero, sub_zero, one_mul] at hlin
    rw [hlin, mul_zero, zero_add] at h0 hczd
    rw [h0, hczd, mul_zero, zero_mul, sub_self] at hdet
    exact one_ne_zero hdet.symm
  have hd := (((hasDerivAt_id' z).const_mul c).add_const d).div
    (((hasDerivAt_id' z).const_mul a).add_const b) hazb
  refine ⟨hc0, hazb, ?_⟩
  rw [show (fun w : ℂ ↦ (c * w + d) / (a * w + b)) =
      ((fun w ↦ c * w + d) / fun w ↦ a * w + b) from rfl, hd.deriv, hczd, zero_mul, sub_zero]
  field_simp [hazb]

/-- **Proposition 4.8 (`\label{prop:negative}`)**: For `H₀ < 0`, if an entire `C³` CMC `H₀`
horosphere graph `X = horosphereGraph τ` has Gaussian curvature bounded below on `ℂ`, then:
1. `Set.range (horosphereGraph τ)` is congruent in `Isom(ℚ³₊)` to the model punctured sphere
   `Set.range (horosphereGraph (modelSphereHeight H₀))`;
2. `τ = hyperplaneHeight α β γ δ` for some `α > 0`, `(γ² + δ²)/(4 α) < β`,
   `(-4 α β + γ² + δ²)/2 = H₀`; and
3. `Set.range (horosphereGraph τ)` is a punctured sphere of `ℚ³₊`. -/
theorem prop_negative_cmc_bernstein {H₀ : ℝ} (hH₀ : H₀ < 0) {τ : ℂ → ℝ}
    (hτ : IsEntireHorosphereGraph τ) (hτ3 : ContDiff ℝ 3 τ)
    (hcmc : ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z = H₀)
    (hbdd : BddBelow (Set.range fun z : ℂ ↦ gaussianCurvature (horosphereGraph τ)
      (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z)) :
    AreCongruentInLightCone (Set.range (horosphereGraph τ))
        (Set.range (horosphereGraph (modelSphereHeight H₀))) ∧
      (∃ α β γ δ : ℝ, 0 < α ∧ (γ ^ 2 + δ ^ 2) / (4 * α) < β ∧
        (-4 * α * β + γ ^ 2 + δ ^ 2) / 2 = H₀ ∧ τ = hyperplaneHeight α β γ δ) ∧
      (∃ S₀ : Set (Matrix (Fin 2) (Fin 2) ℂ), IsLightConeSphere S₀ ∧
        ∃ p₀ ∈ S₀, Set.range (horosphereGraph τ) = S₀ \ {p₀}) := by
  obtain ⟨_, hτpos⟩ := isEntireHorosphereGraph_iff.mp hτ
  let ω : ℂ → ℝ := fun w ↦ -Real.log (τ w)
  have hτ_eq : τ = fun w ↦ Real.exp (-ω w) := by
    ext w; dsimp only [ω]; rw [neg_neg, Real.exp_log (hτpos w)]
  have hω3 : ContDiff ℝ 3 ω := (hτ3.log fun w ↦ (hτpos w).ne').neg
  have hcmc_ω : ∀ z ∈ (univ : Set ℂ), meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = H₀ := by
    intro z _; rw [← hτ_eq]; exact hcmc z
  obtain ⟨g, hdev, hmer, hfin_eq, hpole_eq⟩ := cmc_graph_representation_neg hH₀ isOpen_univ
    isSimplyConnected_univ_complex hω3.contDiffOn hcmc_ω
  obtain ⟨m, hm⟩ := hbdd
  have hc_pos : 0 < -2 / H₀ := div_pos_of_neg_of_neg (by norm_num) hH₀
  have hS_bdd : ∃ C : ℝ, ∀ z : ℂ, g z ≠ ∞ →
      ‖riemannSphereSchwarzian g z / (deriv (OnePoint.affineChart ∘ g) z) ^ 2‖ ≤ C := by
    refine ⟨Real.sqrt (max (H₀ ^ 2 - m) 0 * (4 / H₀ ^ 2)), fun z hne ↦ ?_⟩
    have hS_eq := schwarzian_eq_two_mul_hopfDiff_spherical hc_pos isOpen_univ
      (hω3.of_le (by norm_num)).contDiffOn hdev (mem_univ z)
    have hK_id := meanCurvature_sq_sub_gaussianCurvature_exp_neg isOpen_univ
      (hω3.of_le (by norm_num)).contDiffOn (mem_univ z)
    have hQ_eq := hopfDiff_horosphereGraph_exp_neg isOpen_univ
      (hω3.of_le (by norm_num)).contDiffOn (mem_univ z)
    rw [← hQ_eq, hcmc_ω z (mem_univ z)] at hK_id
    have hm_z : m ≤ gaussianCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z := by
      rw [← hτ_eq]; exact hm ⟨z, rfl⟩
    have hQ_le : 4 * Real.exp (-4 * ω z) * ‖hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) z‖ ^ 2 ≤ max (H₀ ^ 2 - m) 0 := by
      have h1 : 4 * Real.exp (-4 * ω z) * ‖hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
          (graphGaussMap (fun w ↦ Real.exp (-ω w))) z‖ ^ 2 =
          H₀ ^ 2 - gaussianCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
            (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z := by linarith
      rw [h1]; exact le_max_of_le_left (by linarith)
    have hform_z := hfin_eq z (mem_univ z) hne
    have hexp_ω : (Real.exp (-ω z))⁻¹ =
        Real.sqrt (-2 / H₀) * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
          (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) := by
      have h00 := congrFun (congrFun hform_z 1) 1
      simpa only [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_one_one,
        Complex.real_smul, mul_one, Complex.ofReal_inj] using h00
    rw [← Real.exp_neg, neg_neg] at hexp_ω
    have hdg_ne : deriv (OnePoint.affineChart ∘ g) z ≠ 0 := hmer.2.1 z (mem_univ z) hne
    have hden_ge : 1 ≤ 1 + ‖OnePoint.affineChart (g z)‖ ^ 2 := by
      linarith [sq_nonneg ‖OnePoint.affineChart (g z)‖]
    have hden4_ge : 1 ≤ (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 4 := one_le_pow₀ hden_ge
    have hexp4 : Real.exp (4 * ω z) = (Real.exp (ω z)) ^ 4 := by
      rw [show (4 : ℝ) * ω z = ((4 : ℕ) : ℝ) * ω z by norm_num, Real.exp_nat_mul]
    have hexp_m4 : Real.exp (-4 * ω z) = (Real.exp (ω z) ^ 4)⁻¹ := by
      rw [← hexp4, ← Real.exp_neg]; congr 1; ring
    have hsqrt4 : Real.sqrt (-2 / H₀) ^ 4 = 4 / H₀ ^ 2 := by
      have hsq : Real.sqrt (-2 / H₀) ^ 2 = -2 / H₀ := Real.sq_sqrt hc_pos.le
      calc Real.sqrt (-2 / H₀) ^ 4 = (Real.sqrt (-2 / H₀) ^ 2) ^ 2 := by ring
        _ = (-2 / H₀) ^ 2 := by rw [hsq]
        _ = 4 / H₀ ^ 2 := by ring
    have hnorm_sq : ‖riemannSphereSchwarzian g z /
        (deriv (OnePoint.affineChart ∘ g) z) ^ 2‖ ^ 2 ≤
        max (H₀ ^ 2 - m) 0 * (4 / H₀ ^ 2) := by
      rw [hS_eq, norm_div, norm_mul, norm_pow, norm_ofNat, div_pow, mul_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h1 : 4 * ‖hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
          (graphGaussMap (fun w ↦ Real.exp (-ω w))) z‖ ^ 2 /
          ‖deriv (OnePoint.affineChart ∘ g) z‖ ^ 4 =
          4 * Real.exp (-4 * ω z) * ‖hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
            (graphGaussMap (fun w ↦ Real.exp (-ω w))) z‖ ^ 2 *
            ((Real.sqrt (-2 / H₀)) ^ 4 / (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 4) := by
        rw [hexp_m4, hexp_ω]
        set s2 := Real.sqrt (-2 / H₀)
        have hdg_n : ‖deriv (OnePoint.affineChart ∘ g) z‖ ≠ 0 := norm_ne_zero_iff.mpr hdg_ne
        have hs_n : s2 ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        have h1g : 1 + ‖OnePoint.affineChart (g z)‖ ^ 2 ≠ 0 := by positivity
        field_simp [hdg_n, hs_n, h1g]
      rw [show (‖deriv (OnePoint.affineChart ∘ g) z‖ ^ 2) ^ 2 =
          ‖deriv (OnePoint.affineChart ∘ g) z‖ ^ 4 by ring, h1, hsqrt4]
      have hfrac_le : (4 / H₀ ^ 2) / (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 4 ≤ 4 / H₀ ^ 2 :=
        div_le_self (by positivity) hden4_ge
      calc 4 * Real.exp (-4 * ω z) * ‖hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
            (graphGaussMap (fun w ↦ Real.exp (-ω w))) z‖ ^ 2 *
              ((4 / H₀ ^ 2) / (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 4)
          ≤ max (H₀ ^ 2 - m) 0 * ((4 / H₀ ^ 2) /
              (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 4) := by gcongr
        _ ≤ max (H₀ ^ 2 - m) 0 * (4 / H₀ ^ 2) := by gcongr
    exact (Real.le_sqrt (norm_nonneg _)
      (mul_nonneg (le_max_right _ _) (by positivity))).mpr hnorm_sq
  obtain ⟨-, A, hA⟩ := riemannSphereSchwarzian_eq_zero_of_div_sq_bounded hmer hS_bdd
  let a : ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let b : ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let c : ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let d : ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hdet : a * d - b * c = 1 := by rw [← Matrix.det_fin_two]; exact A.2
  have hτ_formula : ∀ z : ℂ, τ z = Real.sqrt (-H₀ / 2) * (‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2) := by
    intro z
    set s1 := Real.sqrt (-H₀ / 2)
    set s2 := Real.sqrt (-2 / H₀)
    have hsqrt_rel : s1 * s2 = 1 := by
      dsimp only [s1, s2]
      rw [← Real.sqrt_mul (by linarith : 0 ≤ -H₀ / 2)]
      have heq : (-H₀ / 2) * (-2 / H₀) = 1 := by field_simp [hH₀.ne]
      rw [heq, Real.sqrt_one]
    have hexp_ω : Real.exp (ω z) = (τ z)⁻¹ := by
      have h1 : τ z = Real.exp (-ω z) := congrFun hτ_eq z
      rw [h1, Real.exp_neg (ω z), inv_inv]
    have htau_inv : (τ z)⁻¹ = s2 / (‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2) := by
      by_cases hczd : c * z + d = 0
      · have hgz : g z = ∞ := by
          rw [hA z, OnePoint.smul_some_eq_ite]
          simp only [sl2ToGL_apply]
          change (if c * z + d = 0 then ∞ else _) = ∞
          split_ifs; rfl
        have hpole := hpole_eq z (mem_univ z) hgz
        have hinv_eq : (τ z)⁻¹ = s2 * ‖deriv (OnePoint.invChart ∘ g) z‖ := by
          have h00 := congrFun (congrFun hpole 1) 1
          simpa only [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_one_one,
            Complex.real_smul, mul_one, ← Real.exp_neg, neg_neg, ← hexp_ω,
            Complex.ofReal_inj] using h00
        obtain ⟨hc0, hazb, hder⟩ := moebius_inv_deriv_eq hdet hczd
        have hev_inv : (OnePoint.invChart ∘ g) =ᶠ[𝓝 z]
            fun w ↦ (c * w + d) / (a * w + b) := by
          have hden_ev : ∀ᶠ w in 𝓝 z, a * w + b ≠ 0 :=
            ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually_ne hazb
          filter_upwards [hden_ev] with w hawb
          rw [Function.comp_apply, hA w, OnePoint.smul_some_eq_ite]
          simp only [sl2ToGL_apply]
          change OnePoint.invChart (if c * w + d = 0 then ∞ else
            (((a * w + b) / (c * w + d) : ℂ) : OnePoint ℂ)) = _
          split_ifs with hcw
          · rw [OnePoint.invChart_infty, hcw, zero_div]
          · have hinv := congrArg Inv.inv (OnePoint.inv_invChart
              ((((a * w + b) / (c * w + d) : ℂ) : OnePoint ℂ)))
            rw [inv_inv, OnePoint.affineChart_coe] at hinv
            rw [hinv, inv_div]
        have hmul_ca : -c * (a * z + b) = 1 := by
          have h1 : a * (c * z + d) - c * (a * z + b) = 1 := by linear_combination hdet
          rw [hczd, mul_zero, zero_sub] at h1
          linear_combination h1
        have hnorm_c : ‖c‖ * ‖a * z + b‖ = 1 := by
          rw [← norm_neg c, ← norm_mul, hmul_ca, norm_one]
        rw [hinv_eq, hev_inv.deriv_eq, hder, hczd, norm_zero, zero_pow two_ne_zero, add_zero,
          norm_div]
        have hna : ‖a * z + b‖ ≠ 0 := norm_ne_zero_iff.mpr hazb
        calc s2 * (‖c‖ / ‖a * z + b‖)
            = s2 * (‖c‖ * ‖a * z + b‖) / ‖a * z + b‖ ^ 2 := by
              field_simp [hna]
          _ = s2 / ‖a * z + b‖ ^ 2 := by rw [hnorm_c, mul_one]
      · have hgz : g z ≠ ∞ := by
          rw [hA z, OnePoint.smul_some_eq_ite]
          simp only [sl2ToGL_apply]
          change (if c * z + d = 0 then ∞ else _) ≠ ∞
          split_ifs; exact coe_ne_infty _
        have hfin := hfin_eq z (mem_univ z) hgz
        have heq_t : (τ z)⁻¹ = s2 * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
            (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) := by
          have h00 := congrFun (congrFun hfin 1) 1
          simpa only [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_one_one,
            Complex.real_smul, mul_one, ← Real.exp_neg, neg_neg, ← hexp_ω,
            Complex.ofReal_inj] using h00
        have hev_aff : (OnePoint.affineChart ∘ g) =ᶠ[𝓝 z]
            fun w ↦ (a * w + b) / (c * w + d) := by
          have hden_ev : ∀ᶠ w in 𝓝 z, c * w + d ≠ 0 :=
            ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually_ne hczd
          filter_upwards [hden_ev] with w hcw
          rw [Function.comp_apply, hA w, OnePoint.smul_some_eq_ite]
          simp only [sl2ToGL_apply]
          change OnePoint.affineChart (if c * w + d = 0 then ∞ else
            (((a * w + b) / (c * w + d) : ℂ) : OnePoint ℂ)) = _
          split_ifs with h0
          · exact absurd h0 hcw
          · rw [OnePoint.affineChart_coe]
        have hgz_val : OnePoint.affineChart (g z) = (a * z + b) / (c * z + d) := by
          rw [hA z, OnePoint.smul_some_eq_ite]
          simp only [sl2ToGL_apply]
          change OnePoint.affineChart (if c * z + d = 0 then ∞ else
            (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ)) = _
          split_ifs; rw [OnePoint.affineChart_coe]
        have hder_val : deriv (OnePoint.affineChart ∘ g) z = (c * z + d) ^ (-2 : ℤ) := by
          rw [hev_aff.deriv_eq]; exact moebius_affine_deriv_eq hdet hczd
        rw [heq_t, hgz_val, hder_val, norm_zpow, zpow_neg, zpow_two, norm_div, div_pow]
        have hcd_n : ‖c * z + d‖ ≠ 0 := norm_ne_zero_iff.mpr hczd
        have hsum_n : ‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2 ≠ 0 := by positivity
        field_simp [hcd_n, hsum_n]; ring
    have hsum_pos : 0 < ‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2 := by
      by_cases hczd : c * z + d = 0
      · obtain ⟨_, hazb, _⟩ := moebius_inv_deriv_eq hdet hczd
        have h1 : 0 < ‖a * z + b‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hazb)
        linarith [sq_nonneg ‖c * z + d‖]
      · have h1 : 0 < ‖c * z + d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hczd)
        linarith [sq_nonneg ‖a * z + b‖]
    have hs2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    calc τ z = ((τ z)⁻¹)⁻¹ := (inv_inv (τ z)).symm
      _ = (‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2) / s2 := by
          rw [htau_inv, inv_div]
      _ = (s1 * s2) * (‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2) / s2 := by
          rw [hsqrt_rel, one_mul]
      _ = s1 * (‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2) := by
          field_simp [hs2_ne]
  have hr_pos : 0 < ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
    by_contra hle
    have h0 : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have ha0 : a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖c‖]))
    have hc0 : c = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a‖]))
    rw [ha0, hc0, zero_mul, mul_zero, sub_self] at hdet
    exact one_ne_zero hdet.symm
  set r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖c‖ ^ 2)
  have hr_sqrt_pos : 0 < r := Real.sqrt_pos.mpr hr_pos
  have hr_sq : r ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := Real.sq_sqrt hr_pos.le
  let U : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨Matrix.of ![![star a / (r : ℂ), star c / (r : ℂ)], ![-c / (r : ℂ), a / (r : ℂ)]], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha_sq : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc_sq : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrC : (r : ℂ) ^ 2 = ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hr_sq
      have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_sqrt_pos.ne'
      calc (star a / (r : ℂ)) * (a / (r : ℂ)) - (star c / (r : ℂ)) * (-c / (r : ℂ))
          = (a * star a + c * star c) / (r : ℂ) ^ 2 := by ring
        _ = (r : ℂ) ^ 2 / (r : ℂ) ^ 2 := by rw [ha_sq, hc_sq, hrC]
        _ = 1 := div_self (pow_ne_zero 2 hrC_ne)⟩
  let B : Matrix.SpecialLinearGroup (Fin 2) ℂ := U * A
  let b00 : ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let b01 : ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let b10 : ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let b11 : ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hb10 : b10 = 0 := by
    dsimp only [b10, B]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, a, c]
    ring
  have hb_det : b00 * b11 = 1 := by
    have h1 := B.prop; rw [Matrix.det_fin_two] at h1
    change b00 * b11 - b01 * b10 = 1 at h1
    rw [hb10, mul_zero, sub_zero] at h1
    exact h1
  have hb00_ne : b00 ≠ 0 := left_ne_zero_of_mul_eq_one hb_det
  have hb11_ne : b11 ≠ 0 := right_ne_zero_of_mul_eq_one hb_det
  have hB_norm : ∀ z : ℂ, ‖b00 * z + b01‖ ^ 2 + ‖b11‖ ^ 2 = ‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2 := by
    intro z
    have hBw1 : b00 * z + b01 = (star a * (a * z + b) + star c * (c * z + d)) / (r : ℂ) := by
      dsimp only [b00, b01, B]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, a, b, c, d]
      ring
    have hBw2 : b11 = (-c * (a * z + b) + a * (c * z + d)) / (r : ℂ) := by
      dsimp only [b11, B]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, a, b, c, d]
      ring
    have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_sqrt_pos.ne'
    have hre_id (p q : ℂ) : ‖star a * p + star c * q‖ ^ 2 + ‖-c * p + a * q‖ ^ 2 =
        r ^ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
      rw [← Complex.ofReal_inj]
      have hns (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrC : (r : ℂ) ^ 2 = ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hr_sq
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, hns]
      rw [hrC, hns a, hns c]
      simp only [star_add, star_mul, star_neg, star_star]
      ring
    rw [hBw1, hBw2, norm_div, norm_div, div_pow, div_pow, Complex.norm_real,
      Real.norm_of_nonneg hr_sqrt_pos.le, ← add_div, hre_id (a * z + b) (c * z + d)]
    field_simp [hr_sqrt_pos.ne']
  have hB_img : sl2Action B '' Set.range (horosphereGraph τ) =
      Set.range (horosphereGraph (modelSphereHeight H₀)) := by
    have hpoint : ∀ z : ℂ, sl2Action B (horosphereGraph τ z) =
        horosphereGraph (modelSphereHeight H₀) ((b00 * z + b01) / b11) := by
      intro z
      have hquad := sl2Action_halfSpaceBase_quad B z
      change b10 * z + b11 ≠ 0 → _ at hquad
      have hden : b10 * z + b11 ≠ 0 := by rw [hb10, zero_mul, zero_add]; exact hb11_ne
      have hq := hquad hden
      change sl2Action B (halfSpaceBase z) =
        (‖b10 * z + b11‖ ^ 2 : ℝ) • halfSpaceBase ((b00 * z + b01) / (b10 * z + b11)) at hq
      rw [hb10, zero_mul, zero_add] at hq
      rw [horosphereGraph_def, halfSpaceMapC_def, sl2Action_smul_real, hq, smul_smul,
        horosphereGraph_modelSphereHeight hH₀]
      congr 1
      have hw_norm : ‖(b00 * z + b01) / b11‖ ^ 2 = ‖b00 * z + b01‖ ^ 2 / ‖b11‖ ^ 2 := by
        rw [norm_div, div_pow]
      have h1 : (Real.sqrt (-H₀ / 2) * (‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2))⁻¹ * ‖b11‖ ^ 2 =
          Real.sqrt (-2 / H₀) / (1 + ‖(b00 * z + b01) / b11‖ ^ 2) := by
        rw [hw_norm, ← hB_norm z]
        set s1 := Real.sqrt (-H₀ / 2)
        set s2 := Real.sqrt (-2 / H₀)
        have hs_eq : s1 * s2 = 1 := by
          dsimp only [s1, s2]
          rw [← Real.sqrt_mul (by linarith : 0 ≤ -H₀ / 2)]
          have heq : (-H₀ / 2) * (-2 / H₀) = 1 := by field_simp [hH₀.ne]
          rw [heq, Real.sqrt_one]
        have hs_ne : s1 ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hb11_sq : ‖b11‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb11_ne)
        have hden_ne : ‖b00 * z + b01‖ ^ 2 + ‖b11‖ ^ 2 ≠ 0 := by positivity
        calc (s1 * (‖b00 * z + b01‖ ^ 2 + ‖b11‖ ^ 2))⁻¹ * ‖b11‖ ^ 2
            = (s1 * s2) * ‖b11‖ ^ 2 / (s1 * (‖b00 * z + b01‖ ^ 2 + ‖b11‖ ^ 2)) := by
              rw [hs_eq]; field_simp [hs_ne, hden_ne]
          _ = s2 / (1 + ‖b00 * z + b01‖ ^ 2 / ‖b11‖ ^ 2) := by
              field_simp [hs_ne, hb11_sq, hden_ne]; ring
      rw [hτ_formula z, h1]
    ext Y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨X, ⟨z, rfl⟩, rfl⟩
      exact ⟨(b00 * z + b01) / b11, (hpoint z).symm⟩
    · rintro ⟨w, rfl⟩
      set z : ℂ := (b11 * w - b01) / b00
      have hw_eq : (b00 * z + b01) / b11 = w := by
        dsimp only [z]; field_simp [hb00_ne, hb11_ne]; ring
      refine ⟨horosphereGraph τ z, ⟨z, rfl⟩, ?_⟩
      rw [hpoint z, hw_eq]
  have hS_sub : Set.range (horosphereGraph τ) ⊆ lightConePos := by
    rintro _ ⟨z, rfl⟩
    have hent := (isEntireHorosphereGraph_iff_univ.mp hτ)
    have hconf := isConformalLightConeImmersionOn_horosphereGraph isOpen_univ
      (hτ3.contDiffOn) (fun w _ ↦ hτpos w)
    exact hconf.2.2.2.1 z (mem_univ z)
  have hcong : AreCongruentInLightCone (Set.range (horosphereGraph τ))
      (Set.range (horosphereGraph (modelSphereHeight H₀))) :=
    (areCongruentInLightCone_iff hS_sub).mpr ⟨B, Or.inl hB_img.symm⟩
  -- Explicit hyperplane parameters `α, β, γ, δ` from `τ z = √(-H₀/2)(|az+b|² + |cz+d|²)`.
  set s : ℝ := Real.sqrt (-H₀ / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set α : ℝ := s * (‖a‖ ^ 2 + ‖c‖ ^ 2)
  set β : ℝ := s * (‖b‖ ^ 2 + ‖d‖ ^ 2)
  set γ : ℝ := 2 * s * (a * star b + c * star d).re
  set δ : ℝ := -2 * s * (a * star b + c * star d).im
  have hexp_norm (p q z : ℂ) : ‖p * z + q‖ ^ 2 =
      ‖p‖ ^ 2 * ‖z‖ ^ 2 + ‖q‖ ^ 2 + 2 * (p * star q).re * z.re -
        2 * (p * star q).im * z.im := by
    have hre : (p * z + q).re = p.re * z.re - p.im * z.im + q.re := by simp [Complex.mul_re]
    have him : (p * z + q).im = p.re * z.im + p.im * z.re + q.im := by simp [Complex.mul_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hτ_hyp : τ = hyperplaneHeight α β γ δ := by
    ext z
    rw [hτ_formula z, hyperplaneHeight_def, hexp_norm a b z, hexp_norm c d z]
    simp only [Complex.add_re, Complex.add_im, α, β, γ, δ, s]
    ring
  have hα_pos : 0 < α := mul_pos hs_pos hr_pos
  have hs_sq : s ^ 2 = -H₀ / 2 := Real.sq_sqrt (by linarith)
  have hlagrange :
      (‖a‖ ^ 2 + ‖c‖ ^ 2) * (‖b‖ ^ 2 + ‖d‖ ^ 2) - ‖a * star b + c * star d‖ ^ 2 =
        ‖a * d - b * c‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    have hns (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, hns]
    simp only [star_add, star_mul, star_sub, star_star]
    ring
  have hcurv_rel : -4 * α * β + γ ^ 2 + δ ^ 2 = 2 * H₀ := by
    have hgd : γ ^ 2 + δ ^ 2 = 4 * s ^ 2 * ‖a * star b + c * star d‖ ^ 2 := by
      have hns : ‖a * star b + c * star d‖ ^ 2 =
          (a * star b + c * star d).re ^ 2 + (a * star b + c * star d).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hns]; simp only [γ, δ]; ring
    have h4ab : 4 * α * β = 4 * s ^ 2 * ((‖a‖ ^ 2 + ‖c‖ ^ 2) * (‖b‖ ^ 2 + ‖d‖ ^ 2)) := by
      simp only [α, β]; ring
    rw [hdet, norm_one, one_pow] at hlagrange
    calc -4 * α * β + γ ^ 2 + δ ^ 2
        = -(4 * α * β) + (γ ^ 2 + δ ^ 2) := by ring
      _ = -(4 * s ^ 2 * ((‖a‖ ^ 2 + ‖c‖ ^ 2) * (‖b‖ ^ 2 + ‖d‖ ^ 2))) +
            4 * s ^ 2 * ‖a * star b + c * star d‖ ^ 2 := by rw [h4ab, hgd]
      _ = -4 * s ^ 2 *
            ((‖a‖ ^ 2 + ‖c‖ ^ 2) * (‖b‖ ^ 2 + ‖d‖ ^ 2) - ‖a * star b + c * star d‖ ^ 2) := by ring
      _ = -4 * s ^ 2 * 1 := by rw [hlagrange]
      _ = -4 * (-H₀ / 2) * 1 := by rw [hs_sq]
      _ = 2 * H₀ := by ring
  have hβ_gt : (γ ^ 2 + δ ^ 2) / (4 * α) < β := by
    rw [div_lt_iff₀ (by linarith : 0 < 4 * α)]; linarith
  let S_std := lorentzHyperplane (hyperplaneNormal s s 0 0) 1 ∩ lightConePos
  let p_std : Matrix (Fin 2) (Fin 2) ℂ := Real.sqrt (-2 / H₀) • northRayMatrix
  have hp_std_mem : p_std ∈ S_std := by
    have hs2_pos : 0 < Real.sqrt (-2 / H₀) := Real.sqrt_pos.mpr hc_pos
    have hprod : Real.sqrt (-2 / H₀) * s = 1 := by
      dsimp only [s]
      rw [← Real.sqrt_mul hc_pos.le]
      have heq : (-2 / H₀) * (-H₀ / 2) = 1 := by field_simp [hH₀.ne]
      rw [heq, Real.sqrt_one]
    have hp_lc : p_std ∈ lightConePos :=
      smul_mem_lightConePos hs2_pos northRayMatrix_mem_lightConePos
    refine Set.mem_inter
      (mem_lorentzHyperplane_iff.mpr ⟨(mem_lightConePos_iff.mp hp_lc).1, ?_⟩) hp_lc
    rw [hermInner_smul_left, hermInner_northRayMatrix_hyperplaneNormal, hprod]
  let S₀ : Set (Matrix (Fin 2) (Fin 2) ℂ) := sl2Action B⁻¹ '' S_std
  let p₀ : Matrix (Fin 2) (Fin 2) ℂ := sl2Action B⁻¹ p_std
  have hS_std_sph : IsLightConeSphere S_std := isLightConeSphere_modelSphereSection hH₀
  have hS_std_sub : S_std ⊆ lightConePos := Set.inter_subset_right
  have hS₀_sph : IsLightConeSphere S₀ :=
    isLightConeSphere_of_areCongruentInLightCone hS_std_sph
      ((areCongruentInLightCone_iff hS_std_sub).mpr ⟨B⁻¹, Or.inl rfl⟩)
  have hS_diff : Set.range (horosphereGraph τ) = S₀ \ {p₀} := by
    have h1 := (range_horosphereGraph_modelSphereHeight_eq hH₀).2
    have hrange : Set.range (horosphereGraph τ) =
        sl2Action B⁻¹ '' Set.range (horosphereGraph (modelSphereHeight H₀)) := by
      rw [← hB_img, ← Set.image_comp]
      ext X
      simp only [Set.mem_image, Function.comp_apply, sl2Action_inv_sl2Action, exists_eq_right]
    rw [hrange, h1]
    change sl2Action B⁻¹ '' (S_std \ {p_std}) = (sl2Action B⁻¹ '' S_std) \ {sl2Action B⁻¹ p_std}
    ext X; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Y, ⟨hYS, hYne⟩, rfl⟩
      refine ⟨⟨Y, hYS, rfl⟩, fun hEq ↦ hYne ?_⟩
      simpa [sl2Action_sl2Action_inv] using congrArg (sl2Action B) hEq
    · rintro ⟨⟨Y, hYS, rfl⟩, hne⟩
      exact ⟨Y, ⟨hYS, fun hEq ↦ hne (congrArg (sl2Action B⁻¹) hEq)⟩, rfl⟩
  exact ⟨hcong, ⟨α, β, γ, δ, hα_pos, hβ_gt, by linarith, hτ_hyp⟩,
    ⟨S₀, hS₀_sph, p₀, ⟨p_std, hp_std_mem, rfl⟩, hS_diff⟩⟩

/-- **Proposition 4.9 (`\label{prop:positive}`)**: There exists no entire `C³` horosphere graph in
`ℚ³₊` with positive constant mean curvature `H₀ > 0`. -/
theorem not_exists_entire_cmc_pos_horosphereGraph {H₀ : ℝ} (hH₀ : 0 < H₀) :
    ¬ ∃ τ : ℂ → ℝ, IsEntireHorosphereGraph τ ∧ ContDiff ℝ 3 τ ∧
      ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z = H₀ := by
  rintro ⟨τ, hτ, hτ3, hcmc⟩
  obtain ⟨_, hτpos⟩ := isEntireHorosphereGraph_iff.mp hτ
  let ω : ℂ → ℝ := fun w ↦ -Real.log (τ w)
  have hτ_eq : τ = fun w ↦ Real.exp (-ω w) := by
    ext w; dsimp only [ω]; rw [neg_neg, Real.exp_log (hτpos w)]
  have hω3 : ContDiff ℝ 3 ω := (hτ3.log fun w ↦ (hτpos w).ne').neg
  have hcmc_ω : ∀ z ∈ (univ : Set ℂ), meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = H₀ := by
    intro z _; rw [← hτ_eq]; exact hcmc z
  have hliouv : ∀ z : ℂ, (2 / H₀) * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1 := by
    intro z
    have hm := (cmc_horosphereGraph_exp_neg_iff isOpen_univ hω3.contDiffOn H₀).mp hcmc_ω z
      (mem_univ z)
    calc (2 / H₀) * Real.exp (-2 * ω z) * realDerivZZbar ω z
        = (2 * Real.exp (-2 * ω z) * realDerivZZbar ω z) / H₀ := by ring
      _ = H₀ / H₀ := by rw [hm]
      _ = 1 := div_self hH₀.ne'
  exact not_exists_liouville_pos_univ (div_pos (by norm_num) hH₀)
    ⟨ω, hω3.of_le (by norm_num), hliouv⟩

/-- **Converse direction for Main Theorem (2)**: if an entire horosphere graph
`X = horosphereGraph τ` is congruent in `Isom(ℚ³₊)` to the model punctured sphere
`Set.range (horosphereGraph (modelSphereHeight H₀))` (`H₀ < 0`), then `τ` is a quadratic
sphere height `hyperplaneHeight α β γ δ`, `X` has constant mean curvature `H₀`, and its Gaussian
curvature is constant `H₀²` (hence bounded below). -/
theorem entire_cmc_neg_bddBelow_of_areCongruent_modelSphere {H₀ : ℝ} (hH₀ : H₀ < 0)
    {τ : ℂ → ℝ} (hτ : IsEntireHorosphereGraph τ) (hτ3 : ContDiff ℝ 3 τ)
    (hcong : AreCongruentInLightCone (Set.range (horosphereGraph τ))
      (Set.range (horosphereGraph (modelSphereHeight H₀)))) :
    (∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z = H₀) ∧
      BddBelow (Set.range fun z : ℂ ↦ gaussianCurvature (horosphereGraph τ)
        (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z) := by
  obtain ⟨_, hτpos⟩ := isEntireHorosphereGraph_iff.mp hτ
  have hS_sub : Set.range (horosphereGraph τ) ⊆ lightConePos := by
    rintro _ ⟨z, rfl⟩
    have hconf := isConformalLightConeImmersionOn_horosphereGraph isOpen_univ
      (hτ3.contDiffOn) (fun w _ ↦ hτpos w)
    exact hconf.2.2.2.1 z (mem_univ z)
  set s : ℝ := Real.sqrt (-H₀ / 2)
  let m₀ : Matrix (Fin 2) (Fin 2) ℂ := hyperplaneNormal s s 0 0
  have hm₀_inner : hermInner m₀ m₀ = 2 * H₀ := by
    rw [hermInner_hyperplaneNormal_self]
    have hsq : s ^ 2 = -H₀ / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have hm₀_mem : ∀ w : ℂ, horosphereGraph (modelSphereHeight H₀) w ∈ lorentzHyperplane m₀ 1 := by
    intro w
    rw [horosphereGraph_def, modelSphereHeight_eq_hyperplaneHeight]
    exact (halfSpaceMapC_mem_lorentzHyperplane_iff
      (modelSphereHeight_eq_hyperplaneHeight H₀ ▸ modelSphereHeight_pos hH₀ w) w).mpr rfl
  obtain ⟨m, hmH, hm_inner, hm_mem⟩ : ∃ m : Matrix (Fin 2) (Fin 2) ℂ,
      m.IsHermitian ∧ hermInner m m = 2 * H₀ ∧
        ∀ z : ℂ, horosphereGraph τ z ∈ lorentzHyperplane m 1 := by
    rcases (areCongruentInLightCone_iff hS_sub).mp hcong with ⟨A, hA | hA⟩
    · refine ⟨sl2Action A⁻¹ m₀, isHermitian_sl2Action A⁻¹ (isHermitian_hyperplaneNormal _ _ _ _),
        by simpa using hm₀_inner, fun z ↦ ?_⟩
      have himg : sl2Action A (horosphereGraph τ z) ∈
          Set.range (horosphereGraph (modelSphereHeight H₀)) := by
        rw [hA]; exact ⟨horosphereGraph τ z, ⟨z, rfl⟩, rfl⟩
      rcases himg with ⟨w, hw⟩
      have hmw := hm₀_mem w
      rw [hw] at hmw
      rw [mem_lorentzHyperplane_iff] at hmw ⊢
      refine ⟨(mem_lightConePos_iff.mp (hS_sub ⟨z, rfl⟩)).1, ?_⟩
      rw [← hermInner_sl2Action A (horosphereGraph τ z) (sl2Action A⁻¹ m₀),
        sl2Action_sl2Action_inv]
      exact hmw.2
    · refine ⟨hermReflect (sl2Action A⁻¹ m₀),
        isHermitian_hermReflect (isHermitian_sl2Action A⁻¹ (isHermitian_hyperplaneNormal _ _ _ _)),
        by simpa using hm₀_inner, fun z ↦ ?_⟩
      have himg : sl2Action A (hermReflect (horosphereGraph τ z)) ∈
          Set.range (horosphereGraph (modelSphereHeight H₀)) := by
        rw [hA]; exact ⟨horosphereGraph τ z, ⟨z, rfl⟩, rfl⟩
      rcases himg with ⟨w, hw⟩
      have hmw := hm₀_mem w
      rw [hw] at hmw
      rw [mem_lorentzHyperplane_iff] at hmw ⊢
      refine ⟨(mem_lightConePos_iff.mp (hS_sub ⟨z, rfl⟩)).1, ?_⟩
      rw [← hermInner_hermReflect (horosphereGraph τ z) (hermReflect (sl2Action A⁻¹ m₀)),
        hermReflect_hermReflect,
        ← hermInner_sl2Action A (hermReflect (horosphereGraph τ z)) (sl2Action A⁻¹ m₀),
        sl2Action_sl2Action_inv]
      exact hmw.2
  let c := hermCoords m
  have hm_eq : m = hyperplaneNormal (-(c 0 - c 3) / 2) (-(c 0 + c 3) / 2) (c 1) (c 2) := by
    rw [← hermMatrix_hermCoords hmH, hyperplaneNormal_def]
    congr 1; ext i; fin_cases i <;> simp [c] <;> ring
  set α : ℝ := -(c 0 - c 3) / 2
  set β : ℝ := -(c 0 + c 3) / 2
  have hτ_hyp : τ = hyperplaneHeight α β (c 1) (c 2) := by
    ext z
    have hmz := hm_mem z
    rw [hm_eq, horosphereGraph_def] at hmz
    exact (halfSpaceMapC_mem_lorentzHyperplane_iff (hτpos z) z).mp hmz
  have hcurv : -4 * α * β + c 1 ^ 2 + c 2 ^ 2 = 2 * H₀ := by
    rw [← hermInner_hyperplaneNormal_self α β (c 1) (c 2), ← hm_eq]; exact hm_inner
  have hcmc : ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z = H₀ := by
    intro z
    have hpos : 0 < hyperplaneHeight α β (c 1) (c 2) z := by rw [← hτ_hyp]; exact hτpos z
    rw [hτ_hyp, meanCurvature_hyperplaneHeight α β (c 1) (c 2) hpos, hcurv]
    ring
  refine ⟨hcmc, ⟨H₀ ^ 2, ?_⟩⟩
  rintro _ ⟨z, rfl⟩
  have hτ_on : IsHorosphereGraphOn τ univ := isEntireHorosphereGraph_iff_univ.mp hτ
  have hgc := gaussianCurvature_horosphereGraph hτ_on (mem_univ z)
  have hzz : realDerivZZ τ z = 0 := by rw [hτ_hyp]; exact realDerivZZ_hyperplaneHeight _ _ _ _ z
  rw [hcmc z, hzz, norm_zero, zero_pow two_ne_zero, mul_zero] at hgc
  dsimp only; linarith

/-- **Main Theorem (`\label{thm:Berntypeq3+}`)**: Bernstein-type classification of entire `C³`
CMC horosphere graphs in `ℚ³₊`:
1. An entire ZMC horosphere graph `X = horosphereGraph τ` has Gaussian curvature bounded below iff
   `τ ≡ t₀` for some constant `t₀ > 0`, in which case its image is a horosphere of `ℚ³₊`.
2. For `H₀ < 0`, an entire CMC `H₀` horosphere graph `X = horosphereGraph τ` has Gaussian
   curvature bounded below iff its image is congruent in `Isom(ℚ³₊)` to the model punctured sphere
   `t = √(-H₀/2)(u² + v² + 1)` (`\eqref{Eq:202507072027}`), in which case it is a punctured sphere
   of `ℚ³₊`.
3. There exists no entire `C³` horosphere graph in `ℚ³₊` with positive constant mean curvature
   `H₀ > 0`. -/
theorem bernstein_cmc_graph_theorem :
    (∀ {τ : ℂ → ℝ}, IsEntireHorosphereGraph τ → ContDiff ℝ 3 τ →
      (∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z = 0) →
      (BddBelow (Set.range fun z : ℂ ↦ gaussianCurvature (horosphereGraph τ)
        (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z) ↔
        (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ z : ℂ, τ z = t₀) ∧
          IsLightConeHorosphere (Set.range (horosphereGraph τ)))) ∧
    (∀ {H₀ : ℝ}, H₀ < 0 → ∀ {τ : ℂ → ℝ}, IsEntireHorosphereGraph τ → ContDiff ℝ 3 τ →
      (∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z = H₀) →
      (BddBelow (Set.range fun z : ℂ ↦ gaussianCurvature (horosphereGraph τ)
        (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z) ↔
        AreCongruentInLightCone (Set.range (horosphereGraph τ))
            (Set.range (horosphereGraph (modelSphereHeight H₀))) ∧
          (∃ S₀ : Set (Matrix (Fin 2) (Fin 2) ℂ), IsLightConeSphere S₀ ∧
            ∃ p₀ ∈ S₀, Set.range (horosphereGraph τ) = S₀ \ {p₀}))) ∧
    (∀ {H₀ : ℝ}, 0 < H₀ → ¬ ∃ τ : ℂ → ℝ, IsEntireHorosphereGraph τ ∧ ContDiff ℝ 3 τ ∧
      ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z = H₀) := by
  refine ⟨?_, ?_, fun hH₀ ↦ not_exists_entire_cmc_pos_horosphereGraph hH₀⟩
  · intro τ hτ hτ3 hzmc
    constructor
    · intro hbdd
      obtain ⟨m, hm⟩ := hbdd
      have hbdd' : ∃ m : ℝ, ∀ z : ℂ, m ≤ gaussianCurvature (horosphereGraph τ)
          (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z := ⟨m, fun z ↦ hm ⟨z, rfl⟩⟩
      exact ⟨entire_zmc_graph_eq_horosphere_of_bddBelow_gaussianCurvature hτ hτ3 hzmc hbdd',
        isLightConeHorosphere_of_entire_zmc_bddBelow_gaussianCurvature hτ hτ3 hzmc hbdd'⟩
    · rintro ⟨⟨t₀, ht₀, hconst⟩, _⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨z, rfl⟩
      have hτ_on : IsHorosphereGraphOn τ univ := isEntireHorosphereGraph_iff_univ.mp hτ
      have hgc := gaussianCurvature_horosphereGraph hτ_on (mem_univ z)
      have hτ_eq : τ = hyperplaneHeight 0 t₀ 0 0 := by
        ext w; rw [hconst w, hyperplaneHeight_def]; ring
      have hzz : realDerivZZ τ z = 0 := by rw [hτ_eq]; exact realDerivZZ_hyperplaneHeight _ _ _ _ z
      rw [hzmc z, hzz, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub] at hgc
      dsimp only; linarith
  · intro H₀ hH₀ τ hτ hτ3 hcmc
    constructor
    · intro hbdd
      obtain ⟨hcong, _, hsphere⟩ := prop_negative_cmc_bernstein hH₀ hτ hτ3 hcmc hbdd
      exact ⟨hcong, hsphere⟩
    · rintro ⟨hcong, _⟩
      exact (entire_cmc_neg_bddBelow_of_areCongruent_modelSphere hH₀ hτ hτ3 hcong).2

end BernsteinTheorems

end Papers.arxiv_2603_17727

