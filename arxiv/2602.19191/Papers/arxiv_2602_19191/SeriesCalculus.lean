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

public import «Papers».arxiv_2602_19191.ComplexForm
public import «Papers».arxiv_2602_19191.CurlEigenmodes

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Periodic Lattice Wave Vectors, Series Differential Calculus, and Fourier Reality

Shared periodic Fourier series infrastructure for the 3D time-domain Maxwell equations under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* `latticeWaveVec`, `latticeWaveVec_neg`, `modePlaneWave_latticeWaveVec_periodic`: periodic
  wave vectors $w_{j,k,l} = 2\pi(j/b_x, k/b_y, l/b_z)$ and spatial periodicity.
* `norm_modePlaneWave`, `norm_curlEigVal_le`, `norm_ofReal_curlEigVal_le`,
  `norm_exp_modeEvolution_factor`, `summable_norm_of_summable_waveVec_mul_norm`: spectral bounds
  and $\ell^1$ summability from $\sum_m |w_m| \|a_m\| < \infty$.
* `waveDotCLM`, `hasFDerivAt_modePlaneWave`, `partialDerivC_tsum`, `partialDerivC_tsum_apply`,
  `summable_partialDerivC_apply`, `curl3DC_tsum`, `div3DC_tsum`: plane-wave derivatives and
  term-by-term partial derivatives, curl, and divergence.
* `realDiv3D`, `realDiv3D_smul`, `div3DC_realToComplexVec`: real 3D divergence.
* `fourierCoeff_neg_eq_star_of_real`, `fourierCoeff_zero_im_of_real`: Hermitian symmetry
  $a_{-m} = \overline{a_m}$ of absolutely convergent 3D Fourier series representing real fields.

Corresponds to `MAXWELL_CloseFormSolution_vacuum.tex`
(`arXiv:2602.19191v2`), Section 2 (lines 515--558) and Section 3 (lines 559--601).
-/

public section

namespace Papers.arxiv_2602_19191

open Electromagnetism MeasureTheory
open scoped Matrix

/-! ### Periodic Lattice Wave Vectors and Spectral Estimates -/

section PeriodicLattice

/-- Periodic lattice wave vector $w_{j,k,l} = 2\pi(j/b_x, k/b_y, l/b_z) \in \mathbb{R}^3$. -/
@[expose] noncomputable def latticeWaveVec (b : Vec3R) (m : Fin 3 → ℤ) : Vec3R :=
  fun i ↦ 2 * Real.pi * ((m i : ℝ) / b i)
lemma latticeWaveVec_def (b : Vec3R) (m : Fin 3 → ℤ) :
    latticeWaveVec b m = fun i ↦ 2 * Real.pi * ((m i : ℝ) / b i) := rfl
@[simp, grind =] lemma latticeWaveVec_apply (b : Vec3R) (m : Fin 3 → ℤ) (i : Fin 3) :
    latticeWaveVec b m i = 2 * Real.pi * ((m i : ℝ) / b i) := rfl
@[simp] lemma latticeWaveVec_zero (b : Vec3R) : latticeWaveVec b 0 = 0 := by
  ext i; simp [latticeWaveVec]
@[simp] lemma latticeWaveVec_neg (b : Vec3R) (m : Fin 3 → ℤ) :
    latticeWaveVec b (-m) = -latticeWaveVec b m := by
  ext i; simp only [latticeWaveVec_apply, Pi.neg_apply, Int.cast_neg]; ring

/-- Vanishing characterization of `latticeWaveVec` when all periods $b_i$ are nonzero. -/
theorem latticeWaveVec_eq_zero_iff {b : Vec3R} (hb : ∀ i, b i ≠ 0) (m : Fin 3 → ℤ) :
    latticeWaveVec b m = 0 ↔ m = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ latticeWaveVec_zero b⟩
  have hi := congr_fun h i
  simp only [latticeWaveVec_apply, Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
    Real.pi_ne_zero, false_or, div_eq_zero_iff, Int.cast_eq_zero, hb i, or_false] at hi
  exact hi

/-- Spatial periodicity of $h(w_{j,k,l})$ along each coordinate period $b_i e_i$ ($b_i \neq 0$). -/
theorem modePlaneWave_latticeWaveVec_periodic {b : Vec3R} (hb : ∀ i, b i ≠ 0)
    (m : Fin 3 → ℤ) (x : Vec3R) (i : Fin 3) :
    modePlaneWave (latticeWaveVec b m) (x + b i • stdBasisR i) =
      modePlaneWave (latticeWaveVec b m) x := by
  have hdot_basis : latticeWaveVec b m ⬝ᵥ (b i • stdBasisR i) = 2 * Real.pi * (m i : ℝ) := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct, Finset.sum_eq_single i]
    · simp only [stdBasisR_apply, ↓reduceIte, mul_one, latticeWaveVec_apply]
      have hbi : b i ≠ 0 := hb i; field_simp [hbi]
    · intro j _ hji; simp [stdBasisR_apply, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdot : latticeWaveVec b m ⬝ᵥ (x + b i • stdBasisR i) =
      latticeWaveVec b m ⬝ᵥ x + 2 * Real.pi * (m i : ℝ) := by rw [dotProduct_add, hdot_basis]
  simp only [modePlaneWave_apply, hdot, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [show Complex.exp (Complex.I * ((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ)) = 1 from by
    rw [show Complex.I * ((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) =
      (m i : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (m i), mul_one]

/-- Unit modulus $|h(w)(x)| = 1$ of every plane-wave mode. -/
theorem norm_modePlaneWave (w x : Vec3R) : ‖modePlaneWave w x‖ = 1 := by
  rw [modePlaneWave_apply, Complex.norm_exp]; simp

/-- Norm bound $\|\mu_{d,w}\| \le |w|$ for all $w \in \mathbb{R}^3$ and $d \in \mathrm{Fin}\,3$. -/
theorem norm_curlEigVal_le (w : Vec3R) (d : Fin 3) : ‖curlEigVal w d‖ ≤ euclidNormR w := by
  fin_cases d <;>
    simp [curlEigVal, Real.norm_of_nonneg (euclidNormR_nonneg w), euclidNormR_nonneg]

/-- Complex norm bound $\|(\mu_{d,w} : \mathbb{C})\| \le |w|$ for $w \in \mathbb{R}^3$, $d$. -/
theorem norm_ofReal_curlEigVal_le (w : Vec3R) (d : Fin 3) :
    ‖(curlEigVal w d : ℂ)‖ ≤ euclidNormR w := by
  simpa [Complex.norm_real] using norm_curlEigVal_le w d

/-- Unit modulus $|e^{-i t \mu_{d,w}/\sqrt{\mu\varepsilon}}| = 1$ of every evolution factor. -/
theorem norm_exp_modeEvolution_factor (μ ε : ℝ) (w : Vec3R) (d : Fin 3) (t : ℝ) :
    ‖Complex.exp (-Complex.I *
        ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp, show (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) /
    (Real.sqrt (μ * ε) : ℂ))).re = 0 by
      rw [show -Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) =
        -Complex.I * ((t * curlEigVal w d / Real.sqrt (μ * ε) : ℝ) : ℂ) by push_cast; ring]; simp,
    Real.exp_zero]

/-- Uniform positive lower bound $2\pi / \max_i b_i \le |w_m|$ for nonzero lattice modes. -/
theorem le_euclidNormR_latticeWaveVec_of_ne_zero {b : Vec3R} (hb : ∀ i, 0 < b i)
    {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    2 * Real.pi / max (b 0) (max (b 1) (b 2)) ≤ euclidNormR (latticeWaveVec b m) := by
  let B : ℝ := max (b 0) (max (b 1) (b 2))
  have hbi_le : ∀ i : Fin 3, b i ≤ B := fun i ↦ by
    fin_cases i <;> [exact le_max_left _ _;
      exact (le_max_left _ _).trans (le_max_right _ _);
      exact (le_max_right _ _).trans (le_max_right _ _)]
  have hB : 0 < B := lt_of_lt_of_le (hb 0) (hbi_le 0)
  obtain ⟨i, hmi⟩ : ∃ i : Fin 3, m i ≠ 0 := by by_contra h; push Not at h; exact hm (funext h)
  have hm_ge : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hmi
  have hcomp_le : 2 * Real.pi / B ≤ |latticeWaveVec b m i| := by
    rw [show 2 * Real.pi / B = 2 * Real.pi * (1 * (1 / B)) by ring,
      show |latticeWaveVec b m i| = 2 * Real.pi * (|(m i : ℝ)| * (1 / b i)) by
        rw [latticeWaveVec_apply, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_div, abs_of_pos (hb i), div_eq_mul_one_div]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm_ge
      (one_div_le_one_div_of_le (hb i) (hbi_le i)) (by positivity) (by positivity)) (by positivity)
  have hsq_comp : (latticeWaveVec b m i) ^ 2 ≤ normSqR (latticeWaveVec b m) := by
    rw [normSqR_eq_sum_sq]; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (latticeWaveVec b m 0),
      sq_nonneg (latticeWaveVec b m 1), sq_nonneg (latticeWaveVec b m 2)]
  have hsq : (2 * Real.pi / B) ^ 2 ≤ euclidNormR (latticeWaveVec b m) ^ 2 := by
    rw [euclidNormR_sq]; have hle := pow_le_pow_left₀ (by positivity) hcomp_le 2
    rw [sq_abs] at hle; exact hle.trans hsq_comp
  nlinarith [euclidNormR_nonneg (latticeWaveVec b m), show (0 : ℝ) ≤ 2 * Real.pi / B by positivity]

/-- Weighted summability $\sum_m |w_m| u_m < \infty$ implies $\sum_m u_m < \infty$ ($u_m \ge 0$). -/
theorem summable_of_summable_waveVec_mul {b : Vec3R} (hb : ∀ i, 0 < b i)
    {u : (Fin 3 → ℤ) → ℝ} (hu0 : ∀ m, 0 ≤ u m)
    (hwu : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * u m) : Summable u := by
  let B : ℝ := max (b 0) (max (b 1) (b 2))
  have hB : 0 < B := lt_of_lt_of_le (hb 0) (le_max_left _ _)
  have hnz : Summable fun m : Fin 3 → ℤ ↦ if m = 0 then 0 else u m := by
    refine (hwu.mul_left (B / (2 * Real.pi))).of_nonneg_of_le
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact hu0 m]) fun m ↦ ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hscale : 1 ≤ (B / (2 * Real.pi)) * euclidNormR (latticeWaveVec b m) := by
        rw [show (1 : ℝ) = (B / (2 * Real.pi)) * (2 * Real.pi / B) by
          field_simp [hB.ne', Real.pi_ne_zero]]
        exact mul_le_mul_of_nonneg_left (le_euclidNormR_latticeWaveVec_of_ne_zero hb hm)
          (by positivity)
      calc u m = 1 * u m := (one_mul _).symm
        _ ≤ ((B / (2 * Real.pi)) * euclidNormR (latticeWaveVec b m)) * u m :=
            mul_le_mul_of_nonneg_right hscale (hu0 m)
        _ = (B / (2 * Real.pi)) * (euclidNormR (latticeWaveVec b m) * u m) := by ring
  have h0 : Summable fun m : Fin 3 → ℤ ↦ if m = 0 then u 0 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp [Finset.notMem_singleton.mp hm]
  exact (h0.add hnz).congr fun m ↦ by by_cases hm : m = 0 <;> simp [hm]

/-- Weighted first-derivative summability $\sum_m |w_m| \|a_m\| < \infty$ implies
$\sum_m \|a_m\| < \infty$ whenever all spatial periods $b_i$ are positive. -/
theorem summable_norm_of_summable_waveVec_mul_norm {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) :
    Summable fun m ↦ ‖a m‖ :=
  summable_of_summable_waveVec_mul hb (fun m ↦ norm_nonneg (a m)) hwa

end PeriodicLattice

/-! ### Plane-Wave Fr\'echet Derivatives and Term-by-Term Series Calculus -/

section SeriesCalculus

/-- Linear functional $h \mapsto i (w \cdot h)$ used in the spatial Fr\'echet derivative of
plane-wave modes. -/
@[expose] noncomputable def waveDotCLM (w : Vec3R) : Vec3R →L[ℝ] ℂ :=
  ∑ j : Fin 3,
    (Complex.I * (w j : ℂ)) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j))

@[simp] lemma waveDotCLM_apply (w h : Vec3R) :
    waveDotCLM w h = Complex.I * ((w ⬝ᵥ h : ℝ) : ℂ) := by
  simp only [waveDotCLM, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, dotProduct,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spatial Fr\'echet derivative of the scalar plane-wave mode `modePlaneWave w`. -/
theorem hasFDerivAt_modePlaneWave (w x : Vec3R) :
    HasFDerivAt (modePlaneWave w) (modePlaneWave w x • waveDotCLM w) x := by
  have hexp_arg : HasFDerivAt (fun y : Vec3R ↦ Complex.I * ((w ⬝ᵥ y : ℝ) : ℂ))
      (waveDotCLM w) x := by
    rw [show (fun y : Vec3R ↦ Complex.I * ((w ⬝ᵥ y : ℝ) : ℂ)) =
        fun y ↦ ∑ j : Fin 3, (Complex.I * (w j : ℂ)) * (y j : ℂ) by
      ext y; simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring, waveDotCLM]
    simpa using HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦
      (Complex.ofRealCLM.hasFDerivAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt).const_smul
        (Complex.I * (w j : ℂ))
  rw [show modePlaneWave w = fun y ↦ Complex.exp (Complex.I * ((w ⬝ᵥ y : ℝ) : ℂ)) from
    funext fun y ↦ modePlaneWave_apply w y]
  exact (Complex.hasDerivAt_exp _).comp_hasFDerivAt x hexp_arg

/-- Spatial Fr\'echet derivative of a vector-valued plane-wave mode $y \mapsto h(w)(y)\,v$. -/
theorem hasFDerivAt_modePlaneWave_smul (w : Vec3R) (v : Vec3C) (x : Vec3R) :
    HasFDerivAt (fun y ↦ modePlaneWave w y • v)
      ((modePlaneWave w x • waveDotCLM w).smulRight v) x :=
  (hasFDerivAt_modePlaneWave w x).smul_const v

/-- Operator norm bound $\|(h(w)(x)\,L_w) \cdot v\| \le 2 |w|\,\|v\|$. -/
theorem norm_modePlaneWave_smul_fderiv_le (w : Vec3R) (v : Vec3C) (x : Vec3R) :
    ‖(modePlaneWave w x • waveDotCLM w).smulRight v‖ ≤ 2 * (euclidNormR w * ‖v‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by norm_num) (mul_nonneg (euclidNormR_nonneg w) (norm_nonneg v))) fun h ↦ ?_
  have heuclid_h : euclidNormR h ≤ 2 * ‖h‖ := Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [normSqR_eq_sum_sq]
    have hi : ∀ j : Fin 3, h j ^ 2 ≤ ‖h‖ ^ 2 := fun j ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (h j)) (norm_le_pi_norm h j) 2
    nlinarith [hi 0, hi 1, hi 2, sq_nonneg ‖h‖]⟩
  have hdot_le : |w ⬝ᵥ h| ≤ 2 * euclidNormR w * ‖h‖ :=
    (abs_dotProduct_le_euclidNormR w h).trans
      ((mul_le_mul_of_nonneg_left heuclid_h (euclidNormR_nonneg w)).trans_eq (by ring))
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, waveDotCLM_apply, smul_eq_mul,
    norm_smul, norm_mul, norm_modePlaneWave, one_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hdot_le (norm_nonneg v)).trans_eq (by ring)

/-- Term-by-term vector partial derivative $\partial_i \sum_m f_m = \sum_m \partial_i f_m$. -/
theorem partialDerivC_tsum {α : Type*} {f : α → Vec3R → Vec3C}
    {f' : α → Vec3R → Vec3R →L[ℝ] Vec3C} {u : α → ℝ}
    (hu : Summable u) (hf : ∀ m x, HasFDerivAt (f m) (f' m x) x)
    (hf' : ∀ m x, ‖f' m x‖ ≤ u m) (hf0 : Summable fun m ↦ f m 0) (i : Fin 3) (x : Vec3R) :
    partialDerivC i (fun y ↦ ∑' m, f m y) x = ∑' m, partialDerivC i (f m) x := by
  simp only [partialDerivC_def, (hasFDerivAt_tsum hu hf hf' hf0 x).fderiv, (hf _ x).fderiv]
  exact (ContinuousLinearMap.apply ℝ Vec3C (stdBasisR i)).map_tsum
    (.of_norm_bounded hu fun m ↦ hf' m x)

/-- Term-by-term componentwise partial derivative $\partial_i (\sum_m f_m)_j$. -/
theorem partialDerivC_tsum_apply {α : Type*} {f : α → Vec3R → Vec3C}
    {f' : α → Vec3R → Vec3R →L[ℝ] Vec3C} {u : α → ℝ}
    (hu : Summable u) (hf : ∀ m x, HasFDerivAt (f m) (f' m x) x)
    (hf' : ∀ m x, ‖f' m x‖ ≤ u m) (hf0 : Summable fun m ↦ f m 0) (i j : Fin 3) (x : Vec3R) :
    partialDerivC i (fun y ↦ (∑' m, f m y) j) x =
      ∑' m, partialDerivC i (fun y ↦ f m y j) x := by
  have hsum_pd : Summable fun m ↦ partialDerivC i (f m) x := by
    refine ((ContinuousLinearMap.apply ℝ Vec3C (stdBasisR i)).summable
      (.of_norm_bounded hu fun m ↦ hf' m x)).congr fun m ↦ ?_
    rw [partialDerivC_def, (hf m x).fderiv]; rfl
  rw [partialDerivC_pi_apply (hasFDerivAt_tsum hu hf hf' hf0 x).differentiableAt i j,
    partialDerivC_tsum hu hf hf' hf0 i x]
  simp only [partialDerivC_pi_apply (hf _ x).differentiableAt i j]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).map_tsum hsum_pd

/-- Summability of termwise componentwise partial derivatives $\partial_i (f_m)_j$. -/
theorem summable_partialDerivC_apply {α : Type*} {f : α → Vec3R → Vec3C}
    {f' : α → Vec3R → Vec3R →L[ℝ] Vec3C} {u : α → ℝ}
    (hu : Summable u) (hf : ∀ m x, HasFDerivAt (f m) (f' m x) x)
    (hf' : ∀ m x, ‖f' m x‖ ≤ u m) (i j : Fin 3) (x : Vec3R) :
    Summable fun m ↦ partialDerivC i (fun y ↦ f m y j) x := by
  refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).summable
    ((ContinuousLinearMap.apply ℝ Vec3C (stdBasisR i)).summable
      (.of_norm_bounded hu fun m ↦ hf' m x))).congr fun m ↦ ?_
  rw [partialDerivC_pi_apply (hf m x).differentiableAt i j, partialDerivC_def, (hf m x).fderiv]; rfl

/-- Term-by-term spatial curl $\mathbf{curl}(\sum_m f_m) = \sum_m \mathbf{curl}\,f_m$. -/
theorem curl3DC_tsum {α : Type*} {f : α → Vec3R → Vec3C}
    {f' : α → Vec3R → Vec3R →L[ℝ] Vec3C} {u : α → ℝ}
    (hu : Summable u) (hf : ∀ m x, HasFDerivAt (f m) (f' m x) x)
    (hf' : ∀ m x, ‖f' m x‖ ≤ u m) (hf0 : Summable fun m ↦ f m 0) (x : Vec3R) :
    curl3DC (fun y ↦ ∑' m, f m y) x = ∑' m, curl3DC (f m) x := by
  have hcomp := partialDerivC_tsum_apply hu hf hf' hf0
  have hsum_comp := summable_partialDerivC_apply hu hf hf'
  have hsum_curl : Summable fun m ↦ curl3DC (f m) x := by
    rw [Pi.summable]; intro k; fin_cases k
    · exact (hsum_comp 1 2 x).sub (hsum_comp 2 1 x)
    · exact (hsum_comp 2 0 x).sub (hsum_comp 0 2 x)
    · exact (hsum_comp 0 1 x).sub (hsum_comp 1 0 x)
  ext k
  have hk_proj : (∑' m, curl3DC (f m) x) k = ∑' m, curl3DC (f m) x k :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).map_tsum hsum_curl
  rw [hk_proj]; fin_cases k
  · simp only [Fin.zero_eta, curl3DC_apply_zero, hcomp,
      ← (hsum_comp 1 2 x).tsum_sub (hsum_comp 2 1 x)]
  · simp only [Fin.mk_one, curl3DC_apply_one, hcomp,
      ← (hsum_comp 2 0 x).tsum_sub (hsum_comp 0 2 x)]
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, hcomp,
      ← (hsum_comp 0 1 x).tsum_sub (hsum_comp 1 0 x)]

/-- Term-by-term spatial divergence $\nabla \cdot (\sum_m f_m) = \sum_m \nabla \cdot f_m$. -/
theorem div3DC_tsum {α : Type*} {f : α → Vec3R → Vec3C}
    {f' : α → Vec3R → Vec3R →L[ℝ] Vec3C} {u : α → ℝ}
    (hu : Summable u) (hf : ∀ m x, HasFDerivAt (f m) (f' m x) x)
    (hf' : ∀ m x, ‖f' m x‖ ≤ u m) (hf0 : Summable fun m ↦ f m 0) (x : Vec3R) :
    div3DC (fun y ↦ ∑' m, f m y) x = ∑' m, div3DC (f m) x := by
  have hcomp := partialDerivC_tsum_apply hu hf hf' hf0
  simp only [div3DC_def, hcomp]
  exact (Summable.tsum_finsetSum fun i _ ↦ summable_partialDerivC_apply hu hf hf' i i x).symm

end SeriesCalculus

/-! ### Three-Dimensional Real Divergence -/

section RealDivergence

/-- Classical three-dimensional real divergence $\nabla \cdot u = \sum_{i=0}^2 \partial_i u_i$. -/
@[expose] noncomputable def realDiv3D (u : Vec3R → Vec3R) (x : Vec3R) : ℝ :=
  (div3DC (fun y ↦ realToComplexVec (u y)) x).re

lemma realDiv3D_def (u : Vec3R → Vec3R) (x : Vec3R) :
    realDiv3D u x = (div3DC (fun y ↦ realToComplexVec (u y)) x).re := rfl

private lemma partialDerivC_ofReal_comp {f : Vec3R → ℝ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDerivC i (fun y ↦ (f y : ℂ)) x = ((fderiv ℝ f x (stdBasisR i) : ℝ) : ℂ) := by
  have hcomp : HasFDerivAt (fun y ↦ (f y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDerivC_def, hcomp.fderiv]; rfl

/-- For a differentiable real vector field $u$, `div3DC (realToComplexVec ∘ u)` equals
`(realDiv3D u x : ℂ)`. -/
theorem div3DC_realToComplexVec {u : Vec3R → Vec3R} {x : Vec3R} (hu : DifferentiableAt ℝ u x) :
    div3DC (fun y ↦ realToComplexVec (u y)) x = (realDiv3D u x : ℂ) := by
  have him : (div3DC (fun y ↦ realToComplexVec (u y)) x).im = 0 := by
    simp [div3DC_def, Fin.sum_univ_three, partialDerivC_ofReal_comp (differentiableAt_pi.mp hu _)]
  rw [← Complex.re_add_im (div3DC (fun y ↦ realToComplexVec (u y)) x), him]; simp [realDiv3D]

/-- Real scalar homogeneity of `realDiv3D` for differentiable real vector fields. -/
theorem realDiv3D_smul (c : ℝ) {u : Vec3R → Vec3R} {x : Vec3R} (hu : DifferentiableAt ℝ u x) :
    realDiv3D (fun y ↦ c • u y) x = c * realDiv3D u x := by
  have huC : DifferentiableAt ℝ (fun y ↦ realToComplexVec (u y)) x :=
    differentiableAt_pi.mpr fun i ↦
      Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_pi.mp hu i)
  have hfun : (fun y ↦ realToComplexVec (c • u y)) = fun y ↦ (c : ℂ) • realToComplexVec (u y) := by
    funext y; ext i; simp
  simp only [realDiv3D, hfun, div3DC_smul _ huC, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

end RealDivergence

/-! ### Hermitian Symmetry of Real-Valued Periodic Fourier Series -/

section FourierReality

private noncomputable def phase1D (L : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ) * (t : ℂ))

private lemma norm_phase1D (L : ℝ) (n : ℤ) (t : ℝ) : ‖phase1D L n t‖ = 1 := by
  rw [phase1D, Complex.norm_exp, show 2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ) * (t : ℂ) =
    ((2 * Real.pi * (n : ℝ) / L * t : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp

private lemma integral_phase1D {L : ℝ} (hL : 0 < L) (n : ℤ) :
    ∫ t in (0 : ℝ)..L, phase1D L n t = if n = 0 then (L : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [phase1D, intervalIntegral.integral_const]
  · simp only [hn, ↓reduceIte, phase1D]
    let ω : ℂ := 2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ)
    have hω : ω ≠ 0 := by simp [ω, hn, hL.ne', Real.pi_ne_zero]
    rw [show (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (ω * (t : ℂ)) from rfl, integral_exp_mul_complex hω]
    have hωL : ω * (L : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [ω]; field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hωL, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma modePlaneWave_latticeWaveVec_eq_prod (b : Vec3R) (k : Fin 3 → ℤ) (x : Vec3R) :
    modePlaneWave (latticeWaveVec b k) x =
      phase1D (b 0) (k 0) (x 0) *
        (phase1D (b 1) (k 1) (x 1) * phase1D (b 2) (k 2) (x 2)) := by
  rw [modePlaneWave_apply, show Complex.I * ((latticeWaveVec b k ⬝ᵥ x : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (k 0 : ℂ) / (b 0 : ℂ) * (x 0 : ℂ) +
      (2 * Real.pi * Complex.I * (k 1 : ℂ) / (b 1 : ℂ) * (x 1 : ℂ) +
      2 * Real.pi * Complex.I * (k 2 : ℂ) / (b 2 : ℂ) * (x 2 : ℂ)) by
    simp only [dotProduct, Fin.sum_univ_three, latticeWaveVec_apply]; push_cast; ring,
    Complex.exp_add, Complex.exp_add]; rfl

private lemma tsum_ite_eq_zero_of_phase1D {L : ℝ} (hL : 0 < L)
    (q : (Fin 3 → ℤ) → ℤ) (r c : (Fin 3 → ℤ) → ℂ)
    (hc : Summable fun k ↦ ‖c k‖) (hrc : ∀ k, ‖r k‖ ≤ ‖c k‖)
    (hsum : ∀ t : ℝ, (∑' k : Fin 3 → ℤ, phase1D L (q k) t * r k) = 0) :
    (∑' k : Fin 3 → ℤ, if q k = 0 then r k else 0) = 0 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let g : (Fin 3 → ℤ) → ℝ → ℂ := fun k t ↦ phase1D L (q k) t * r k
  have hfa : ∀ k : Fin 3 → ℤ, Integrable (g k) μ := fun k ↦
    ((Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).mul continuous_const).integrableOn_Ioc
  have hfb : Summable fun k ↦ ∫ t, ‖g k t‖ ∂μ := by
    have hnorm : ∀ k, ∫ t, ‖g k t‖ ∂μ = L * ‖r k‖ := fun k ↦ by
      rw [show (∫ t, ‖g k t‖ ∂μ) = ∫ t in (0 : ℝ)..L, ‖g k t‖ from
          (intervalIntegral.integral_of_le hL.le).symm,
        show (fun t ↦ ‖g k t‖) = fun _ ↦ ‖r k‖ from
          funext fun t ↦ by simp only [g, norm_mul, norm_phase1D, one_mul]]
      simp [intervalIntegral.integral_const]
    simp_rw [hnorm]
    exact (hc.mul_left L).of_nonneg_of_le (fun k ↦ mul_nonneg hL.le (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hrc k) hL.le)
  have hint := MeasureTheory.integral_tsum_of_summable_integral_norm hfa hfb
  rw [show (∫ t, ∑' k, g k t ∂μ) = 0 from by
    rw [show (fun t ↦ ∑' k, g k t) = 0 from funext hsum]; simp] at hint
  have hrhs : ∀ k, ∫ t, g k t ∂μ = (L : ℂ) * (if q k = 0 then r k else 0) := fun k ↦ by
    rw [show ∫ t, g k t ∂μ = ∫ t in (0 : ℝ)..L, phase1D L (q k) t * r k from
        (intervalIntegral.integral_of_le hL.le).symm,
      intervalIntegral.integral_mul_const, integral_phase1D hL (q k)]
    split_ifs <;> simp
  simp_rw [hrhs] at hint
  have hsum_ite : Summable fun k ↦ if q k = 0 then r k else 0 :=
    .of_norm_bounded hc fun k ↦ by split_ifs <;> [exact hrc k; simp]
  rw [hsum_ite.tsum_mul_left] at hint
  exact (mul_eq_zero.mp hint).resolve_left (Complex.ofReal_ne_zero.mpr hL.ne')

private lemma fourier_coeff_eq_zero_of_tsum_eq_zero {b : Vec3R} (hb : ∀ i, 0 < b i)
    {c : (Fin 3 → ℤ) → ℂ} (hc : Summable fun k ↦ ‖c k‖)
    (hzero : ∀ x : Vec3R, (∑' k : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b k) x * c k) = 0)
    (k₀ : Fin 3 → ℤ) : c k₀ = 0 := by
  let d : (Fin 3 → ℤ) → ℂ := fun k ↦ c (k + k₀)
  have hd_sum : Summable fun k ↦ ‖d k‖ := (Equiv.addRight k₀).summable_iff.mpr hc
  have hzero_d : ∀ x : Vec3R,
      (∑' k : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b k) x * d k) = 0 := by
    intro x
    have hsum_c : Summable fun k ↦ modePlaneWave (latticeWaveVec b k) x * c k :=
      .of_norm_bounded hc fun k ↦ by rw [norm_mul, norm_modePlaneWave, one_mul]
    have hmul := hsum_c.tsum_mul_left (modePlaneWave (latticeWaveVec b (-k₀)) x)
    rw [hzero x, mul_zero] at hmul
    have hrew : (fun k : Fin 3 → ℤ ↦ modePlaneWave (latticeWaveVec b (-k₀)) x *
          (modePlaneWave (latticeWaveVec b k) x * c k)) =
        fun k : Fin 3 → ℤ ↦ modePlaneWave (latticeWaveVec b (k - k₀)) x * c k := by
      funext k
      have hw : latticeWaveVec b (-k₀) + latticeWaveVec b k = latticeWaveVec b (k - k₀) := by
        ext i; simp only [latticeWaveVec_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
          Int.cast_neg, Int.cast_sub]; ring
      rw [← mul_assoc, modePlaneWave_apply, modePlaneWave_apply, modePlaneWave_apply,
        ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← add_dotProduct, hw]
    rw [hrew] at hmul
    have heq := (Equiv.addRight k₀).tsum_eq
      (fun k ↦ modePlaneWave (latticeWaveVec b (k - k₀)) x * c k)
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at heq
    exact heq.trans hmul
  have hstep0 : ∀ x₁ x₂ : ℝ, (∑' k : Fin 3 → ℤ, phase1D (b 1) (k 1) x₁ *
      (phase1D (b 2) (k 2) x₂ * (if k 0 = 0 then d k else 0))) = 0 := fun x₁ x₂ ↦
    (tsum_congr fun k ↦ by split_ifs <;> simp).symm.trans <|
      tsum_ite_eq_zero_of_phase1D (hb 0) (fun k ↦ k 0)
        (fun k ↦ phase1D (b 1) (k 1) x₁ * (phase1D (b 2) (k 2) x₂ * d k)) d hd_sum
        (fun k ↦ by simp [norm_phase1D]) fun t ↦ by
          have ht := hzero_d ![t, x₁, x₂]
          simp_rw [modePlaneWave_latticeWaveVec_eq_prod] at ht; simpa [mul_assoc] using ht
  have hstep1 : ∀ x₂ : ℝ, (∑' k : Fin 3 → ℤ, phase1D (b 2) (k 2) x₂ *
      (if k 1 = 0 then (if k 0 = 0 then d k else 0) else 0)) = 0 := fun x₂ ↦
    (tsum_congr fun k ↦ by split_ifs <;> simp).symm.trans <|
      tsum_ite_eq_zero_of_phase1D (hb 1) (fun k ↦ k 1)
        (fun k ↦ phase1D (b 2) (k 2) x₂ * (if k 0 = 0 then d k else 0)) d hd_sum
        (fun k ↦ by split_ifs <;> simp [norm_phase1D]) (fun t ↦ hstep0 t x₂)
  have hstep2 := tsum_ite_eq_zero_of_phase1D (hb 2) (fun k ↦ k 2)
    (fun k ↦ if k 1 = 0 then (if k 0 = 0 then d k else 0) else 0) d hd_sum
    (fun k ↦ by split_ifs <;> simp) hstep1
  have hsingle : (fun k : Fin 3 → ℤ ↦
        if k 2 = 0 then (if k 1 = 0 then (if k 0 = 0 then d k else 0) else 0) else 0) =
      fun k : Fin 3 → ℤ ↦ if k = 0 then d 0 else 0 := by
    funext k; by_cases hk : k = 0
    · subst hk; simp
    · have hne : k 2 ≠ 0 ∨ k 1 ≠ 0 ∨ k 0 ≠ 0 := by
        by_contra h; push Not at h
        exact hk (funext fun i ↦ by fin_cases i <;> [exact h.2.2; exact h.2.1; exact h.1])
      rcases hne with h2 | h1 | h0 <;> [simp [h2, hk]; split_ifs <;> simp_all;
        split_ifs <;> simp_all]
  rw [hsingle, tsum_ite_eq] at hstep2; simpa [d] using hstep2

/-- Hermitian symmetry $a_{-m} = \overline{a_m}$ of an absolutely convergent 3D Fourier series
$\sum_{m \in \mathbb{Z}^3} a_m e^{i w_m \cdot x}$ representing a real-valued vector field. -/
theorem fourierCoeff_neg_eq_star_of_real {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C} (ha : Summable fun m ↦ ‖a m‖) {Jg : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b m) x • a m) =
      realToComplexVec (Jg x)) (m : Fin 3 → ℤ) : a (-m) = star (a m) := by
  ext j
  have hnorm_neg : Summable fun k : Fin 3 → ℤ ↦ ‖a (-k)‖ :=
    (Equiv.neg (Fin 3 → ℤ)).summable_iff.mpr ha
  let c : (Fin 3 → ℤ) → ℂ := fun k ↦ a k j - star (a (-k) j)
  have hc_sum : Summable fun k ↦ ‖c k‖ :=
    (ha.add hnorm_neg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
      (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm (a k) j)
        (by simpa [norm_star] using norm_le_pi_norm (a (-k)) j))
  have hzero_c : ∀ x : Vec3R,
      (∑' k : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b k) x * c k) = 0 := by
    intro x
    let Pj : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
    have hsum_vec : Summable fun k : Fin 3 → ℤ ↦ modePlaneWave (latticeWaveVec b k) x • a k :=
      .of_norm_bounded ha fun k ↦ by rw [norm_smul, norm_modePlaneWave, one_mul]
    have hx_j : (∑' k : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b k) x * a k j) =
        ((Jg x j : ℝ) : ℂ) := by
      have hx := congr_arg (fun v : Vec3C ↦ v j) (hJg x)
      have htsum_j : (∑' k : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b k) x • a k) j =
          ∑' k : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b k) x * a k j := by
        simpa [Pj, smul_eq_mul] using Pj.map_tsum hsum_vec
      rwa [htsum_j, realToComplexVec_apply] at hx
    have hsum1 : Summable fun k : Fin 3 → ℤ ↦ modePlaneWave (latticeWaveVec b k) x * a k j :=
      .of_norm_bounded ha fun k ↦ by
        rw [norm_mul, norm_modePlaneWave, one_mul]; exact norm_le_pi_norm (a k) j
    have hsum2 : Summable fun k : Fin 3 → ℤ ↦
        modePlaneWave (latticeWaveVec b k) x * star (a (-k) j) :=
      .of_norm_bounded hnorm_neg fun k ↦ by
        rw [norm_mul, norm_modePlaneWave, one_mul, norm_star]; exact norm_le_pi_norm (a (-k)) j
    have hstar : (∑' k : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b k) x * star (a (-k) j)) =
        ((Jg x j : ℝ) : ℂ) := by
      have hx_star := congr_arg (Complex.conjCLE : ℂ →L[ℝ] ℂ) hx_j
      rw [(Complex.conjCLE : ℂ →L[ℝ] ℂ).map_tsum hsum1] at hx_star
      have hterm : (fun k : Fin 3 → ℤ ↦
            (Complex.conjCLE : ℂ →L[ℝ] ℂ) (modePlaneWave (latticeWaveVec b k) x * a k j)) =
          fun k : Fin 3 → ℤ ↦ modePlaneWave (latticeWaveVec b (-k)) x * star (a k j) := by
        funext k; change star (modePlaneWave (latticeWaveVec b k) x * a k j) = _
        rw [star_mul', modePlaneWave_apply, modePlaneWave_apply, Complex.star_def,
          ← Complex.exp_conj]
        congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, latticeWaveVec_neg,
          neg_dotProduct, Complex.ofReal_neg, neg_mul, mul_neg]
      rw [hterm] at hx_star
      have hreidx := (Equiv.neg (Fin 3 → ℤ)).tsum_eq
        (fun k ↦ modePlaneWave (latticeWaveVec b k) x * star (a (-k) j))
      simp only [Equiv.neg_apply, neg_neg] at hreidx
      exact hreidx.symm.trans (hx_star.trans (by simp))
    have hsub := hsum1.tsum_sub hsum2; simp_rw [← mul_sub] at hsub
    change (∑' k : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b k) x * (a k j - star (a (-k) j))) = 0
    rw [hsub, hx_j, hstar, sub_self]
  simpa [c, sub_eq_zero] using fourier_coeff_eq_zero_of_tsum_eq_zero hb hc_sum hzero_c (-m)

/-- For a real-valued periodic Fourier series, the zero-mode coefficient $a_0$ has vanishing
imaginary part in every coordinate. -/
theorem fourierCoeff_zero_im_of_real {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C} (ha : Summable fun m ↦ ‖a m‖) {Jg : Vec3R → Vec3R}
    (hJg : ∀ x, (∑' m : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b m) x • a m) =
      realToComplexVec (Jg x)) (i : Fin 3) : (a 0 i).im = 0 := by
  have h0 := congr_arg (fun v : Vec3C ↦ v i) (fourierCoeff_neg_eq_star_of_real hb ha hJg 0)
  simp only [neg_zero, Pi.star_apply, Complex.star_def] at h0
  have him := congr_arg Complex.im h0; simp only [Complex.conj_im] at him; linarith

end FourierReality

end Papers.arxiv_2602_19191
