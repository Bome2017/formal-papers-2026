module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Lars Sjöberg,
   "Electromagnetic Characterization of Magnetic Ring: Case of Circular Cross-Section Shape",
   arXiv:2606.18270 (v1), https://arxiv.org/abs/2606.18270. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2606_18270.Geometry
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Maxwell System Reduction to Helmholtz PDE and Order-Zero Bessel ODE

Formalizes Section 4.3 (Eqs. 165-192 and L252) of `arXiv:2606.18270v1`: reduction of the
quasi-static time-harmonic Maxwell system in a homogeneous conductive magnetic medium to the
complex Helmholtz/diffusion equation and, under cylindrical symmetry, to the order-zero Bessel
ODE, together with global `C^∞` smoothness of `(J₀(k ρ) ẑ, (k / σ) J₁(k ρ) φ̂)` across `ρ = 0`.

## Main declarations

* `laplacian_vec3C_apply`, `laplacian_eq_sum_partialDerivComplex`,
  `classicalCurlVec3C_classicalCurlVec3C`: componentwise Laplacian and Eq. (175).
* `IsTimeHarmonicMaxwellOn`, `isTimeHarmonicMaxwellOn_div_eq_zero_of_ne_zero`,
  `helmholtz_of_isTimeHarmonicMaxwellOn`, `helmholtz_waveNumberSq_of_isTimeHarmonicMaxwellOn`:
  quasi-static Maxwell system (Eqs. 167-168) and Helmholtz PDE (Eq. 177).
* `cylRadius`, `axialUnit`, `azimuthUnit`, `axialField`, `azimuthalField`,
  `classicalDivVec3C_axialField`, `classicalCurlVec3C_axialField`,
  `classicalCurlVec3C_azimuthalField`, `laplacian_radial_cylindrical`,
  `helmholtz_axialField_iff_besselZeroODE`, `isTimeHarmonicMaxwellOn_of_besselZeroODE`:
  cylindrical ansatz (Eq. 165), order-zero Bessel ODE equivalence (Eq. 191), and converse
  Maxwell synthesis (L252).
* `contDiff_besselJ_zero_mul_cylRadius`, `contDiff_axialField_besselJ_zero`,
  `contDiff_azimuthalField_besselJ_one`, `isTimeHarmonicMaxwellOn_univ_besselJ_zero`,
  `isTimeHarmonicMaxwellOn_univ_core`: global `C^∞` smoothness and full-space Maxwell solution
  across `ρ = 0`.

## Source correspondence

* `main.tex` (Section 4.3, L162-L193, L252):
  Eqs. 165, 167-168, 171-178, 180-192, L195, and L252, proved under standard Lean axioms.

## Formalization Notes

None for Section 4.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18270

open Complex MeasureTheory InnerProductSpace Laplacian Filter Set
open scoped Topology

/-! ### Componentwise Laplacian and curl-of-curl identity -/

private lemma partialDerivComplex_comm_at {u : Euclid3 → ℂ} {x : Euclid3}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin 3) :
    partialDerivComplex i (partialDerivComplex j u) x =
      partialDerivComplex j (partialDerivComplex i u) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfun (k : Fin 3) :
      partialDerivComplex k u = fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1) :=
    funext fun y ↦ partialDerivComplex_apply k u y
  rw [partialDerivComplex_apply, partialDerivComplex_apply, hfun j, hfun i]
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma partialDerivComplex_sub_at {f g : Euclid3 → ℂ} {x : Euclid3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivComplex i (fun y ↦ f y - g y) x =
      partialDerivComplex i f x - partialDerivComplex i g x := by
  change fderiv ℝ (f - g) x (EuclideanSpace.single i 1) = _
  rw [fderiv_sub hf hg, sub_apply]; rfl

private lemma partialDerivComplex_add_at {f g : Euclid3 → ℂ} {x : Euclid3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivComplex i (fun y ↦ f y + g y) x =
      partialDerivComplex i f x + partialDerivComplex i g x := by
  change fderiv ℝ (f + g) x (EuclideanSpace.single i 1) = _
  rw [fderiv_add hf hg, add_apply]; rfl

private lemma partialDerivComplex_const_mul_at (c : ℂ) {f : Euclid3 → ℂ} {x : Euclid3}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDerivComplex i (fun y ↦ c * f y) x = c * partialDerivComplex i f x := by
  have hc := hf.hasFDerivAt.const_mul c
  simp only [partialDerivComplex_apply, hc.fderiv, smul_apply, smul_eq_mul]

private lemma partialDerivComplex_congr_nhds {f g : Euclid3 → ℂ} {x : Euclid3}
    (hfg : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    partialDerivComplex i f x = partialDerivComplex i g x := by
  simp only [partialDerivComplex_apply, hfg.fderiv_eq]

private lemma contDiffAt_vec3C_coord {H : Euclid3 → Vec3C} {x : Euclid3} {n : WithTop ℕ∞}
    (hH : ContDiffAt ℝ n H x) (j : Fin 3) :
    ContDiffAt ℝ n (fun y ↦ H y j) x :=
  (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffAt).comp x hH

private lemma differentiableAt_partialDerivComplex_coord {H : Euclid3 → Vec3C} {x : Euclid3}
    (hH : ContDiffAt ℝ 2 H x) (i j : Fin 3) :
    DifferentiableAt ℝ (partialDerivComplex i (fun y ↦ H y j)) x := by
  have hj := contDiffAt_vec3C_coord hH j
  rw [funext (partialDerivComplex_apply i (fun y ↦ H y j))]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).differentiableAt.comp x
    ((hj.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- Componentwise evaluation of the vector Laplacian: `(Δ H x) j = Δ (fun y ↦ H y j) x`. -/
theorem laplacian_vec3C_apply {H : Euclid3 → Vec3C} {x : Euclid3}
    (hH : ContDiffAt ℝ 2 H x) (j : Fin 3) :
    (Δ H x) j = Δ (fun y ↦ H y j) x :=
  (hH.laplacian_CLM_comp_left
    (l := (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)).symm

/-- For `u : Euclid3 → ℂ` of class `C²` at `x`, `Δ u x = ∑ i, ∂ᵢ ∂ᵢ u x`. -/
theorem laplacian_eq_sum_partialDerivComplex {u : Euclid3 → ℂ} {x : Euclid3}
    (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = ∑ i : Fin 3, partialDerivComplex i (partialDerivComplex i u) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, partialDerivComplex_apply,
    funext (partialDerivComplex_apply i u)]

/-- Pointwise identity `div (∇ × Φ) = 0` for `Φ` of class `C²` at `x`. -/
theorem classicalDivVec3C_classicalCurlVec3C_at {Φ : Euclid3 → Vec3C} {x : Euclid3}
    (hΦ : ContDiffAt ℝ 2 Φ x) :
    classicalDivVec3C (classicalCurlVec3C Φ) x = 0 := by
  have hcomm (m i j : Fin 3) := partialDerivComplex_comm_at (contDiffAt_vec3C_coord hΦ m) i j
  have hd (i m : Fin 3) := differentiableAt_partialDerivComplex_coord hΦ i m
  rw [classicalDivVec3C_apply, Fin.sum_univ_three]
  simp only [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two]
  rw [partialDerivComplex_sub_at (hd 1 2) (hd 2 1),
    partialDerivComplex_sub_at (hd 2 0) (hd 0 2),
    partialDerivComplex_sub_at (hd 0 1) (hd 1 0), hcomm 2 0 1, hcomm 0 1 2, hcomm 1 2 0]
  ring

/-- Vector calculus curl-of-curl identity `∇ × (∇ × H) = ∇(∇ · H) - Δ H` at `x` for `C²` fields
(Eq. 175). -/
theorem classicalCurlVec3C_classicalCurlVec3C {H : Euclid3 → Vec3C} {x : Euclid3}
    (hH : ContDiffAt ℝ 2 H x) :
    classicalCurlVec3C (classicalCurlVec3C H) x =
      classicalGradScalar3C (classicalDivVec3C H) x - Δ H x := by
  have hd (i m : Fin 3) := differentiableAt_partialDerivComplex_coord hH i m
  have hcomm (m i j : Fin 3) := partialDerivComplex_comm_at (contDiffAt_vec3C_coord hH m) i j
  have hdiv (k : Fin 3) : partialDerivComplex k (classicalDivVec3C H) x =
      partialDerivComplex k (partialDerivComplex 0 (fun y ↦ H y 0)) x +
        partialDerivComplex k (partialDerivComplex 1 (fun y ↦ H y 1)) x +
        partialDerivComplex k (partialDerivComplex 2 (fun y ↦ H y 2)) x := by
    have hfun : classicalDivVec3C H = fun y ↦ partialDerivComplex 0 (fun z ↦ H z 0) y +
        (partialDerivComplex 1 (fun z ↦ H z 1) y +
          partialDerivComplex 2 (fun z ↦ H z 2) y) := by
      ext y; rw [classicalDivVec3C_apply, Fin.sum_univ_three, add_assoc]
    rw [hfun, partialDerivComplex_add_at (hd 0 0) ((hd 1 1).fun_add (hd 2 2)),
      partialDerivComplex_add_at (hd 1 1) (hd 2 2), add_assoc]
  have hlap (j : Fin 3) : (Δ H x) j =
      partialDerivComplex 0 (partialDerivComplex 0 (fun y ↦ H y j)) x +
        partialDerivComplex 1 (partialDerivComplex 1 (fun y ↦ H y j)) x +
        partialDerivComplex 2 (partialDerivComplex 2 (fun y ↦ H y j)) x := by
    rw [laplacian_vec3C_apply hH j,
      laplacian_eq_sum_partialDerivComplex (contDiffAt_vec3C_coord hH j), Fin.sum_univ_three]
  ext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.sub_apply,
      classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two,
      classicalGradScalar3C_apply]
  · rw [partialDerivComplex_sub_at (hd 0 1) (hd 1 0),
      partialDerivComplex_sub_at (hd 2 0) (hd 0 2), hdiv 0, hlap 0, hcomm 1 1 0, hcomm 2 2 0]
    ring
  · rw [partialDerivComplex_sub_at (hd 1 2) (hd 2 1),
      partialDerivComplex_sub_at (hd 0 1) (hd 1 0), hdiv 1, hlap 1, hcomm 2 2 1, hcomm 0 0 1]
    ring
  · rw [partialDerivComplex_sub_at (hd 2 0) (hd 0 2),
      partialDerivComplex_sub_at (hd 1 2) (hd 2 1), hdiv 2, hlap 2, hcomm 0 0 2, hcomm 1 1 2]
    ring

/-! ### Quasi-static time-harmonic Maxwell system and Helmholtz PDE -/

/-- Quasi-static time-harmonic Maxwell system on `Ω` (Eqs. 167-168 and `∇ · H = 0`). -/
def IsTimeHarmonicMaxwellOn (Ω : Set Euclid3) (μ : ℂ) (ω σ : ℝ)
    (H E : Euclid3 → Vec3C) : Prop :=
  ∀ x ∈ Ω, classicalCurlVec3C H x = (σ : ℂ) • E x ∧
    classicalCurlVec3C E x = (-Complex.I * (ω : ℂ) * μ) • H x ∧ classicalDivVec3C H x = 0

lemma isTimeHarmonicMaxwellOn_def (Ω : Set Euclid3) (μ : ℂ) (ω σ : ℝ)
    (H E : Euclid3 → Vec3C) :
    IsTimeHarmonicMaxwellOn Ω μ ω σ H E ↔
      ∀ x ∈ Ω, classicalCurlVec3C H x = (σ : ℂ) • E x ∧
        classicalCurlVec3C E x = (-Complex.I * (ω : ℂ) * μ) • H x ∧
        classicalDivVec3C H x = 0 := by rfl

lemma isTimeHarmonicMaxwellOn_iff {Ω : Set Euclid3} {μ : ℂ} {ω σ : ℝ}
    {H E : Euclid3 → Vec3C} :
    IsTimeHarmonicMaxwellOn Ω μ ω σ H E ↔
      (∀ x ∈ Ω, classicalCurlVec3C H x = (σ : ℂ) • E x) ∧
        (∀ x ∈ Ω, classicalCurlVec3C E x = (-Complex.I * (ω : ℂ) * μ) • H x) ∧
        (∀ x ∈ Ω, classicalDivVec3C H x = 0) := by
  rw [isTimeHarmonicMaxwellOn_def]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2.1, fun x hx ↦ (h x hx).2.2⟩,
    fun ⟨h1, h2, h3⟩ x hx ↦ ⟨h1 x hx, h2 x hx, h3 x hx⟩⟩

/-- When `ω ≠ 0`, `μ ≠ 0`, `IsOpen Ω`, and `E ∈ C²(Ω)`, Faraday's law automatically implies
`∇ · H = 0` on `Ω`. -/
theorem isTimeHarmonicMaxwellOn_div_eq_zero_of_ne_zero {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {μ : ℂ} {ω : ℝ} {H E : Euclid3 → Vec3C}
    (hE : ContDiffOn ℝ 2 E Ω) (hω : ω ≠ 0) (hμ : μ ≠ 0)
    (hFaraday : ∀ x ∈ Ω, classicalCurlVec3C E x = (-Complex.I * (ω : ℂ) * μ) • H x)
    {x : Euclid3} (hx : x ∈ Ω) :
    classicalDivVec3C H x = 0 := by
  let c : ℂ := -Complex.I * (ω : ℂ) * μ
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hω)) hμ
  have hEx : ContDiffAt ℝ 2 E x := (hE x hx).contDiffAt (hΩ.mem_nhds hx)
  have heq : ∀ y ∈ Ω, H y = c⁻¹ • classicalCurlVec3C E y := fun y hy ↦ by
    rw [hFaraday y hy, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hdiv (j : Fin 3) : partialDerivComplex j (fun y ↦ H y j) x =
      c⁻¹ * partialDerivComplex j (fun y ↦ classicalCurlVec3C E y j) x := by
    have hevj : (fun y ↦ H y j) =ᶠ[𝓝 x] fun y ↦ c⁻¹ * classicalCurlVec3C E y j := by
      filter_upwards [hΩ.mem_nhds hx] with y hy; rw [heq y hy]; rfl
    have hdj : DifferentiableAt ℝ (fun y ↦ classicalCurlVec3C E y j) x := by
      have hd_sub (a b c1 d : Fin 3) :=
        (differentiableAt_partialDerivComplex_coord hEx a b).fun_sub
          (differentiableAt_partialDerivComplex_coord hEx c1 d)
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · simpa only [classicalCurlVec3C_apply_zero] using hd_sub 1 2 2 1
      · simpa only [classicalCurlVec3C_apply_one] using hd_sub 2 0 0 2
      · simpa only [classicalCurlVec3C_apply_two] using hd_sub 0 1 1 0
    rw [partialDerivComplex_congr_nhds hevj j, partialDerivComplex_const_mul_at c⁻¹ hdj j]
  rw [classicalDivVec3C_apply]
  simp_rw [hdiv, ← Finset.mul_sum, ← classicalDivVec3C_apply,
    classicalDivVec3C_classicalCurlVec3C_at hEx, mul_zero]

private lemma classicalCurlVec3C_congr_nhds {Φ Ψ : Euclid3 → Vec3C} {x : Euclid3}
    (h : Φ =ᶠ[𝓝 x] Ψ) :
    classicalCurlVec3C Φ x = classicalCurlVec3C Ψ x := by
  have hcoord (j : Fin 3) : (fun y ↦ Φ y j) =ᶠ[𝓝 x] fun y ↦ Ψ y j :=
    h.mono fun y hy ↦ congrArg (fun v : Vec3C ↦ v j) hy
  ext j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two]
  · rw [partialDerivComplex_congr_nhds (hcoord 2) 1, partialDerivComplex_congr_nhds (hcoord 1) 2]
  · rw [partialDerivComplex_congr_nhds (hcoord 0) 2, partialDerivComplex_congr_nhds (hcoord 2) 0]
  · rw [partialDerivComplex_congr_nhds (hcoord 1) 0, partialDerivComplex_congr_nhds (hcoord 0) 1]

private lemma classicalCurlVec3C_const_smul (c : ℂ) {Φ : Euclid3 → Vec3C} {x : Euclid3}
    (hΦ : DifferentiableAt ℝ Φ x) :
    classicalCurlVec3C (fun y ↦ c • Φ y) x = c • classicalCurlVec3C Φ x := by
  have hcoord (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ Φ y j) x :=
    (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp x hΦ
  ext j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    PiLp.smul_apply, smul_eq_mul, classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two]
  · rw [partialDerivComplex_const_mul_at c (hcoord 2) 1,
      partialDerivComplex_const_mul_at c (hcoord 1) 2]; ring
  · rw [partialDerivComplex_const_mul_at c (hcoord 0) 2,
      partialDerivComplex_const_mul_at c (hcoord 2) 0]; ring
  · rw [partialDerivComplex_const_mul_at c (hcoord 1) 0,
      partialDerivComplex_const_mul_at c (hcoord 0) 1]; ring

/-- Complex Helmholtz/diffusion equation `Δ H - j ω μ_c σ H = 0` (Eq. 177) from
`IsTimeHarmonicMaxwellOn` on an open region `Ω`. -/
theorem helmholtz_of_isTimeHarmonicMaxwellOn {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {μ : ℂ} {ω σ : ℝ} {H E : Euclid3 → Vec3C}
    (hH : ContDiffOn ℝ 2 H Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hMax : IsTimeHarmonicMaxwellOn Ω μ ω σ H E) {x : Euclid3} (hx : x ∈ Ω) :
    Δ H x - (Complex.I * (ω : ℂ) * μ * (σ : ℂ)) • H x = 0 := by
  have hHx : ContDiffAt ℝ 2 H x := (hH x hx).contDiffAt (hΩ.mem_nhds hx)
  have hEd : DifferentiableAt ℝ E x :=
    ((hE x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hcurl_nhds : classicalCurlVec3C H =ᶠ[𝓝 x] fun y ↦ (σ : ℂ) • E y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy; exact (hMax y hy).1
  have hdiv_nhds : classicalDivVec3C H =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy; exact (hMax y hy).2.2
  have hgrad0 : classicalGradScalar3C (classicalDivVec3C H) x = 0 := by
    ext j; simp only [classicalGradScalar3C_apply, PiLp.zero_apply]
    rw [partialDerivComplex_congr_nhds hdiv_nhds j]; simp [partialDerivComplex_apply]
  have hcc : classicalCurlVec3C (classicalCurlVec3C H) x =
      -((Complex.I * (ω : ℂ) * μ * (σ : ℂ)) • H x) := by
    rw [classicalCurlVec3C_congr_nhds hcurl_nhds, classicalCurlVec3C_const_smul (σ : ℂ) hEd,
      (hMax x hx).2.1, smul_smul, ← neg_smul]
    congr 1; ring
  rw [classicalCurlVec3C_classicalCurlVec3C hHx, hgrad0, zero_sub] at hcc
  exact sub_eq_zero.mpr (neg_inj.mp hcc)

/-- Equivalent Helmholtz form `Δ H + waveNumberSq ω μ σ • H = 0`. -/
theorem helmholtz_waveNumberSq_of_isTimeHarmonicMaxwellOn {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {μ : ℂ} {ω σ : ℝ} {H E : Euclid3 → Vec3C}
    (hH : ContDiffOn ℝ 2 H Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hMax : IsTimeHarmonicMaxwellOn Ω μ ω σ H E) {x : Euclid3} (hx : x ∈ Ω) :
    Δ H x + waveNumberSq ω μ σ • H x = 0 := by
  have h := helmholtz_of_isTimeHarmonicMaxwellOn hΩ hH hE hMax hx
  rw [waveNumberSq_def, show -Complex.I * (ω : ℂ) * μ * (σ : ℂ) =
    -(Complex.I * (ω : ℂ) * μ * (σ : ℂ)) by ring, neg_smul, ← sub_eq_add_neg]
  exact h

/-! ### Cylindrical symmetry ansatz and order-zero Bessel ODE equivalence -/

/-- Local cylindrical radial coordinate `ρ = √(x₀² + x₁²)` in the cross-sectional plane. -/
def cylRadius (x : Euclid3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

lemma cylRadius_def (x : Euclid3) :
    cylRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

lemma cylRadius_nonneg (x : Euclid3) : 0 ≤ cylRadius x := Real.sqrt_nonneg _

lemma cylRadius_sq (x : Euclid3) : cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma cylRadius_pos_iff (x : Euclid3) : 0 < cylRadius x ↔ 0 < x 0 ^ 2 + x 1 ^ 2 :=
  Real.sqrt_pos

lemma cylRadius_eq_zero_iff (x : Euclid3) : cylRadius x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [cylRadius_def, Real.sqrt_eq_zero (by positivity)]
  exact ⟨fun h ↦ ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])⟩,
    fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩

lemma continuous_cylRadius : Continuous cylRadius :=
  Real.continuous_sqrt.comp ((((EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).continuous).pow 2).add
    (((EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).continuous).pow 2))

lemma isOpen_cylRadius_pos : IsOpen {x : Euclid3 | 0 < cylRadius x} :=
  isOpen_lt continuous_const continuous_cylRadius

lemma dense_cylRadius_pos : Dense {x : Euclid3 | 0 < cylRadius x} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hx : x 0 = 0
  · let d : Euclid3 := WithLp.toLp 2 ![r / 2, 0, 0]
    refine ⟨x + d, ?_, ?_⟩
    · have hnorm : ‖d‖ = r / 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [d, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq (half_pos hr).le]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
      exact half_lt_self hr
    · change 0 < cylRadius (x + d)
      rw [cylRadius_pos_iff]
      have h0 : (x + d) 0 = r / 2 := by simp [d, hx]
      rw [h0]; positivity
  · exact ⟨x, Metric.mem_ball_self hr,
      (cylRadius_pos_iff x).mpr (lt_add_of_pos_of_le (sq_pos_of_ne_zero hx) (sq_nonneg _))⟩

/-- Axial unit vector `ẑ = (0, 0, 1)` in `Vec3C`. -/
def axialUnit : Vec3C := EuclideanSpace.single 2 1

lemma axialUnit_def : axialUnit = EuclideanSpace.single 2 (1 : ℂ) := by rfl

@[simp] lemma axialUnit_apply_zero : axialUnit 0 = 0 := by rw [axialUnit_def]; simp
@[simp] lemma axialUnit_apply_one : axialUnit 1 = 0 := by rw [axialUnit_def]; simp
@[simp] lemma axialUnit_apply_two : axialUnit 2 = 1 := by rw [axialUnit_def]; simp

/-- Azimuthal unit vector `φ̂(x) = (-x₁ / ρ, x₀ / ρ, 0)` in `Vec3C`. -/
def azimuthUnit (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 ![(-(x 1) / cylRadius x : ℂ), (x 0 / cylRadius x : ℂ), 0]

lemma azimuthUnit_def (x : Euclid3) :
    azimuthUnit x =
      WithLp.toLp 2 ![(-(x 1) / cylRadius x : ℂ), (x 0 / cylRadius x : ℂ), 0] := by rfl

@[simp] lemma azimuthUnit_apply_zero (x : Euclid3) :
    azimuthUnit x 0 = -(x 1 : ℂ) / (cylRadius x : ℂ) := by rw [azimuthUnit_def]; rfl

@[simp] lemma azimuthUnit_apply_one (x : Euclid3) :
    azimuthUnit x 1 = (x 0 : ℂ) / (cylRadius x : ℂ) := by rw [azimuthUnit_def]; rfl

@[simp] lemma azimuthUnit_apply_two (x : Euclid3) : azimuthUnit x 2 = 0 := by
  rw [azimuthUnit_def]; rfl

/-- Purely axial cylindrically symmetric field `H(x) = h(ρ) ẑ` (Eq. 165). -/
def axialField (h : ℝ → ℂ) (x : Euclid3) : Vec3C := h (cylRadius x) • axialUnit

lemma axialField_def (h : ℝ → ℂ) (x : Euclid3) :
    axialField h x = h (cylRadius x) • axialUnit := by rfl

@[simp] lemma axialField_apply (h : ℝ → ℂ) (x : Euclid3) (j : Fin 3) :
    axialField h x j = h (cylRadius x) * axialUnit j := by rw [axialField_def]; rfl

/-- Purely azimuthal cylindrically symmetric field `E(x) = e(ρ) φ̂(x)` (Eq. 165). -/
def azimuthalField (e : ℝ → ℂ) (x : Euclid3) : Vec3C := e (cylRadius x) • azimuthUnit x

lemma azimuthalField_def (e : ℝ → ℂ) (x : Euclid3) :
    azimuthalField e x = e (cylRadius x) • azimuthUnit x := by rfl

@[simp] lemma azimuthalField_apply (e : ℝ → ℂ) (x : Euclid3) (j : Fin 3) :
    azimuthalField e x j = e (cylRadius x) * azimuthUnit x j := by rw [azimuthalField_def]; rfl

private lemma contDiffAt_cylRadius {x : Euclid3} (hx : 0 < cylRadius x) :
    ContDiffAt ℝ (⊤ : ℕ∞) cylRadius x :=
  (((EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).contDiff.pow 2)).contDiffAt.sqrt
    ((cylRadius_pos_iff x).mp hx).ne'

private lemma hasFDerivAt_cylRadius {x : Euclid3} (hx : 0 < cylRadius x) :
    HasFDerivAt cylRadius
      ((x 0 / cylRadius x) • (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ) +
        (x 1 / cylRadius x) • (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ)) x := by
  have hp0 : HasFDerivAt (fun y : Euclid3 ↦ y 0 ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ)) x := by
    simpa [smul_smul, mul_comm] using (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).hasFDerivAt.pow 2
  have hp1 : HasFDerivAt (fun y : Euclid3 ↦ y 1 ^ 2)
      ((2 * x 1) • (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ)) x := by
    simpa [smul_smul, mul_comm] using (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).hasFDerivAt.pow 2
  refine ((hp0.fun_add hp1).sqrt ((cylRadius_pos_iff x).mp hx).ne').congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  change 1 / (2 * cylRadius x) * (2 * x 0 * v 0 + 2 * x 1 * v 1) = _
  field_simp [hx.ne']

private lemma partialDerivReal_cylRadius {x : Euclid3} (hx : 0 < cylRadius x) (i : Fin 3) :
    partialDerivReal i cylRadius x =
      match i with | 0 => x 0 / cylRadius x | 1 => x 1 / cylRadius x | 2 => 0 := by
  rw [partialDerivReal_apply, (hasFDerivAt_cylRadius hx).fderiv]
  fin_cases i <;> simp [PiLp.proj_apply]

private lemma partialDerivComplex_comp_cylRadius {h : ℝ → ℂ} {x : Euclid3}
    (hx : 0 < cylRadius x) (hh : DifferentiableAt ℝ h (cylRadius x)) (i : Fin 3) :
    partialDerivComplex i (fun y ↦ h (cylRadius y)) x =
      (partialDerivReal i cylRadius x : ℂ) * deriv h (cylRadius x) := by
  have hcomp := hh.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_cylRadius hx)
  rw [partialDerivComplex_apply, show (fun y ↦ h (cylRadius y)) = h ∘ cylRadius from rfl,
    hcomp.fderiv, partialDerivReal_apply, (hasFDerivAt_cylRadius hx).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul]

/-- Every purely axial cylindrically symmetric field is automatically divergence-free. -/
theorem classicalDivVec3C_axialField (h : ℝ → ℂ) (x : Euclid3) :
    classicalDivVec3C (axialField h) x = 0 := by
  have hz0 : (fun y ↦ axialField h y 0) = fun _ ↦ (0 : ℂ) := by ext y; simp
  have hz1 : (fun y ↦ axialField h y 1) = fun _ ↦ (0 : ℂ) := by ext y; simp
  have h2 : partialDerivComplex 2 (fun y ↦ axialField h y 2) x = 0 := by
    have heq : (fun y ↦ axialField h y 2) = fun y ↦ h (cylRadius y) := by ext y; simp
    rw [heq, partialDerivComplex_apply]
    by_cases hd : DifferentiableAt ℝ (fun y ↦ h (cylRadius y)) x
    · have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single 2 1)
          (EuclideanSpace.single 2 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single 2 (1 : ℝ))).const_add x
      have hd0 : HasFDerivAt (fun y ↦ h (cylRadius y))
          (fderiv ℝ (fun y ↦ h (cylRadius y)) x) (x + (0 : ℝ) • EuclideanSpace.single 2 1) := by
        simpa using hd.hasFDerivAt
      have hcomp := hd0.comp_hasDerivAt 0 hline
      have hconst : ((fun y ↦ h (cylRadius y)) ∘ fun t : ℝ ↦ x + t • EuclideanSpace.single 2 1) =
          fun _ ↦ h (cylRadius x) := by
        ext t; dsimp; congr 1; simp [cylRadius_def]
      exact hcomp.deriv.symm.trans (by rw [hconst, deriv_const])
    · simp [fderiv_zero_of_not_differentiableAt hd]
  rw [classicalDivVec3C_apply, Fin.sum_univ_three, hz0, hz1, h2]
  simp [partialDerivComplex_apply]

/-- Curl of an axial field: `∇ × (h(ρ) ẑ) = -h'(ρ) φ̂` for `ρ > 0` (L252). -/
theorem classicalCurlVec3C_axialField {h : ℝ → ℂ} {x : Euclid3}
    (hx : 0 < cylRadius x) (hh : DifferentiableAt ℝ h (cylRadius x)) :
    classicalCurlVec3C (axialField h) x = (-deriv h (cylRadius x)) • azimuthUnit x := by
  have hcomp (i : Fin 3) : partialDerivComplex i (fun y ↦ axialField h y 2) x =
      (partialDerivReal i cylRadius x : ℂ) * deriv h (cylRadius x) := by
    rw [show (fun y ↦ axialField h y 2) = fun y ↦ h (cylRadius y) from funext fun y ↦ by simp,
      partialDerivComplex_comp_cylRadius hx hh i]
  have h00 : (fun y ↦ axialField h y 0) = fun _ ↦ (0 : ℂ) := by ext y; simp
  have h01 : (fun y ↦ axialField h y 1) = fun _ ↦ (0 : ℂ) := by ext y; simp
  ext j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    PiLp.smul_apply, smul_eq_mul, classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two, azimuthUnit_apply_zero, azimuthUnit_apply_one,
    azimuthUnit_apply_two]
  · rw [hcomp 1, h01, partialDerivReal_cylRadius hx 1]; simp [partialDerivComplex_apply]; ring
  · rw [h00, hcomp 0, partialDerivReal_cylRadius hx 0]; simp [partialDerivComplex_apply]; ring
  · rw [h01, h00]; simp [partialDerivComplex_apply]

/-- Curl of an azimuthal field: `∇ × (e(ρ) φ̂) = (e'(ρ) + e(ρ) / ρ) ẑ` for `ρ > 0`. -/
theorem classicalCurlVec3C_azimuthalField {e : ℝ → ℂ} {x : Euclid3}
    (hx : 0 < cylRadius x) (he : DifferentiableAt ℝ e (cylRadius x)) :
    classicalCurlVec3C (azimuthalField e) x =
      (deriv e (cylRadius x) + e (cylRadius x) / (cylRadius x : ℂ)) • axialUnit := by
  let g : ℝ → ℂ := fun ρ ↦ e ρ / (ρ : ℂ)
  have hρc : (cylRadius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hofR : HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ)) 1 (cylRadius x) :=
    (hasDerivAt_id (cylRadius x)).ofReal_comp
  have hg : HasDerivAt g _ (cylRadius x) := he.hasDerivAt.fun_div hofR hρc
  have hgc : HasFDerivAt (fun y : Euclid3 ↦ g (cylRadius y)) _ x :=
    hg.hasFDerivAt.comp x (hasFDerivAt_cylRadius hx)
  have hp0 : HasFDerivAt (fun y : Euclid3 ↦ (y 0 : ℂ)) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Euclid3 ↦ -(y 1 : ℂ)) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).hasFDerivAt).neg
  have hE0 : (fun y ↦ azimuthalField e y 0) = fun y ↦ -(y 1 : ℂ) * g (cylRadius y) := by
    ext y; by_cases hy : cylRadius y = 0
    · obtain ⟨_, hy1⟩ := (cylRadius_eq_zero_iff y).mp hy; simp [hy, hy1]
    · simp only [azimuthalField_apply, azimuthUnit_apply_zero, g]; ring
  have hE1 : (fun y ↦ azimuthalField e y 1) = fun y ↦ (y 0 : ℂ) * g (cylRadius y) := by
    ext y; by_cases hy : cylRadius y = 0
    · obtain ⟨hy0, _⟩ := (cylRadius_eq_zero_iff y).mp hy; simp [hy, hy0]
    · simp only [azimuthalField_apply, azimuthUnit_apply_one, g]; ring
  have hE2 : (fun y ↦ azimuthalField e y 2) = fun _ ↦ (0 : ℂ) := by ext y; simp
  have hdE0 : HasFDerivAt (fun y : Euclid3 ↦ -(y 1 : ℂ) * g (cylRadius y)) _ x := hp1.fun_mul hgc
  have hdE1 : HasFDerivAt (fun y : Euclid3 ↦ (y 0 : ℂ) * g (cylRadius y)) _ x := hp0.fun_mul hgc
  have hsq : ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2) = (cylRadius x : ℂ) ^ 2 := by
    exact_mod_cast (cylRadius_sq x).symm
  ext j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    PiLp.smul_apply, smul_eq_mul, classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two, axialUnit_apply_zero, axialUnit_apply_one, axialUnit_apply_two]
  · rw [hE2, hE1, partialDerivComplex_apply, partialDerivComplex_apply, hdE1.fderiv]
    simp [PiLp.proj_apply]
  · rw [hE0, hE2, partialDerivComplex_apply, partialDerivComplex_apply, hdE0.fderiv]
    simp [PiLp.proj_apply]
  · rw [hE1, hE0, partialDerivComplex_apply, partialDerivComplex_apply, hdE1.fderiv, hdE0.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, PiLp.proj_apply,
      PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_ne_one, mul_zero, add_zero,
      Complex.ofReal_one, mul_one, zero_add, Complex.real_smul, smul_eq_mul, g]
    push_cast
    field_simp [hρc]
    linear_combination (deriv e (cylRadius x) * (cylRadius x : ℂ) - e (cylRadius x)) * hsq

/-- Cylindrical radial Laplacian: for `h` of class `C²` at `ρ(x) > 0`,
`Δ (fun y ↦ h (cylRadius y)) x = h''(ρ(x)) + h'(ρ(x)) / ρ(x)`. -/
theorem laplacian_radial_cylindrical {h : ℝ → ℂ} {x : Euclid3}
    (hx : 0 < cylRadius x) (hh : ContDiffAt ℝ 2 h (cylRadius x)) :
    Δ (fun y ↦ h (cylRadius y)) x =
      deriv (deriv h) (cylRadius x) + deriv h (cylRadius x) / (cylRadius x : ℂ) := by
  let g : ℝ → ℂ := fun r ↦ (r : ℂ)⁻¹ * deriv h r
  have hρc : (cylRadius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hofR : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 (cylRadius x) :=
    (hasDerivAt_id (cylRadius x)).ofReal_comp
  have hd_h' : ContDiffAt ℝ 1 (deriv h) (cylRadius x) := hh.derivWithin (m := 1) (by norm_num)
  have hg : HasDerivAt g _ (cylRadius x) :=
    (hofR.inv hρc).fun_mul (hd_h'.differentiableAt (by norm_num)).hasDerivAt
  have hgc : HasFDerivAt (fun y : Euclid3 ↦ g (cylRadius y)) _ x :=
    hg.hasFDerivAt.comp x (hasFDerivAt_cylRadius hx)
  have hp0 : HasFDerivAt (fun y : Euclid3 ↦ (y 0 : ℂ)) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Euclid3 ↦ (y 1 : ℂ)) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hd0 : HasFDerivAt (fun y : Euclid3 ↦ (y 0 : ℂ) * g (cylRadius y)) _ x := hp0.fun_mul hgc
  have hd1 : HasFDerivAt (fun y : Euclid3 ↦ (y 1 : ℂ) * g (cylRadius y)) _ x := hp1.fun_mul hgc
  have hEv : ∀ᶠ r in 𝓝 (cylRadius x), ContDiffAt ℝ 2 h r := hh.eventually (by norm_num)
  have hnhds : ∀ᶠ y in 𝓝 x, 0 < cylRadius y ∧ ContDiffAt ℝ 2 h (cylRadius y) :=
    Filter.Eventually.and (isOpen_cylRadius_pos.mem_nhds hx)
      (continuous_cylRadius.continuousAt hEv)
  have h0_nhds : partialDerivComplex 0 (fun y ↦ h (cylRadius y)) =ᶠ[𝓝 x]
      fun y ↦ (y 0 : ℂ) * g (cylRadius y) := by
    filter_upwards [hnhds] with y hy
    rw [partialDerivComplex_comp_cylRadius hy.1 (hy.2.differentiableAt (by norm_num)) 0,
      partialDerivReal_cylRadius hy.1 0]
    simp only [g, Complex.ofReal_div]
    ring
  have h1_nhds : partialDerivComplex 1 (fun y ↦ h (cylRadius y)) =ᶠ[𝓝 x]
      fun y ↦ (y 1 : ℂ) * g (cylRadius y) := by
    filter_upwards [hnhds] with y hy
    rw [partialDerivComplex_comp_cylRadius hy.1 (hy.2.differentiableAt (by norm_num)) 1,
      partialDerivReal_cylRadius hy.1 1]
    simp only [g, Complex.ofReal_div]
    ring
  have h2_nhds : partialDerivComplex 2 (fun y ↦ h (cylRadius y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hnhds] with y hy
    rw [partialDerivComplex_comp_cylRadius hy.1 (hy.2.differentiableAt (by norm_num)) 2,
      partialDerivReal_cylRadius hy.1 2]
    simp
  have hp00 : partialDerivComplex 0 (partialDerivComplex 0 (fun y ↦ h (cylRadius y))) x =
      (x 0 : ℂ) * ((x 0 / cylRadius x : ℝ) : ℂ) *
        ((-(1 : ℂ) / (cylRadius x : ℂ) ^ 2) * deriv h (cylRadius x) +
          (cylRadius x : ℂ)⁻¹ * deriv (deriv h) (cylRadius x)) +
        g (cylRadius x) := by
    rw [partialDerivComplex_congr_nhds h0_nhds 0, partialDerivComplex_apply, hd0.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, PiLp.proj_apply,
      PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, Complex.ofReal_one, mul_one,
      mul_zero, add_zero, Complex.real_smul, smul_eq_mul, Pi.inv_apply]
    ring
  have hp11 : partialDerivComplex 1 (partialDerivComplex 1 (fun y ↦ h (cylRadius y))) x =
      (x 1 : ℂ) * ((x 1 / cylRadius x : ℝ) : ℂ) *
        ((-(1 : ℂ) / (cylRadius x : ℂ) ^ 2) * deriv h (cylRadius x) +
          (cylRadius x : ℂ)⁻¹ * deriv (deriv h) (cylRadius x)) +
        g (cylRadius x) := by
    rw [partialDerivComplex_congr_nhds h1_nhds 1, partialDerivComplex_apply, hd1.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, PiLp.proj_apply,
      PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, Complex.ofReal_one, mul_one,
      zero_add, mul_zero, Complex.real_smul, smul_eq_mul, Pi.inv_apply]
    ring
  have hp22 : partialDerivComplex 2 (partialDerivComplex 2 (fun y ↦ h (cylRadius y))) x = 0 := by
    rw [partialDerivComplex_congr_nhds h2_nhds 2]; simp [partialDerivComplex_apply]
  have hcomp_cd : ContDiffAt ℝ 2 (fun y ↦ h (cylRadius y)) x :=
    hh.comp x ((contDiffAt_cylRadius hx).of_le (by simp))
  rw [laplacian_eq_sum_partialDerivComplex hcomp_cd, Fin.sum_univ_three, hp00, hp11, hp22,
    add_zero]
  have hsq : ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2) = (cylRadius x : ℂ) ^ 2 := by
    exact_mod_cast (cylRadius_sq x).symm
  have hcalc : (x 0 : ℂ) * ((x 0 / cylRadius x : ℝ) : ℂ) *
        ((-(1 : ℂ) / (cylRadius x : ℂ) ^ 2) * deriv h (cylRadius x) +
          (cylRadius x : ℂ)⁻¹ * deriv (deriv h) (cylRadius x)) +
        g (cylRadius x) +
      ((x 1 : ℂ) * ((x 1 / cylRadius x : ℝ) : ℂ) *
        ((-(1 : ℂ) / (cylRadius x : ℂ) ^ 2) * deriv h (cylRadius x) +
          (cylRadius x : ℂ)⁻¹ * deriv (deriv h) (cylRadius x)) +
        g (cylRadius x)) =
      ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2) / (cylRadius x : ℂ) *
        ((-(1 : ℂ) / (cylRadius x : ℂ) ^ 2) * deriv h (cylRadius x) +
          (cylRadius x : ℂ)⁻¹ * deriv (deriv h) (cylRadius x)) +
        2 * g (cylRadius x) := by
    push_cast; ring
  rw [hcalc, hsq]
  simp only [g]
  field_simp [hρc]
  ring

/-- Equivalence between the complex Helmholtz equation for `axialField h` and the order-zero
Bessel ODE at any point `x` with `0 < cylRadius x` (Eq. 191). -/
theorem helmholtz_axialField_iff_besselZeroODE {h : ℝ → ℂ} {x : Euclid3}
    (hx : 0 < cylRadius x) (hh : ContDiffAt ℝ 2 h (cylRadius x)) (kSq : ℂ) :
    Δ (axialField h) x + kSq • axialField h x = 0 ↔
      deriv (deriv h) (cylRadius x) + deriv h (cylRadius x) / (cylRadius x : ℂ) +
        kSq * h (cylRadius x) = 0 := by
  have h_ax : ContDiffAt ℝ 2 (axialField h) x := by
    refine contDiffAt_piLp' 2 fun j ↦ ?_
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp)
    · exact (hh.comp x ((contDiffAt_cylRadius hx).of_le (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp)
  have hΔ : Δ (axialField h) x =
      (deriv (deriv h) (cylRadius x) + deriv h (cylRadius x) / (cylRadius x : ℂ)) •
        axialUnit := by
    ext j
    rw [laplacian_vec3C_apply h_ax j]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [show (fun y ↦ axialField h y 0) = fun _ ↦ (0 : ℂ) from funext fun y ↦ by simp,
        laplacian_const]; simp
    · rw [show (fun y ↦ axialField h y 1) = fun _ ↦ (0 : ℂ) from funext fun y ↦ by simp,
        laplacian_const]; simp
    · rw [show (fun y ↦ axialField h y 2) = fun y ↦ h (cylRadius y) from
          funext fun y ↦ by simp, laplacian_radial_cylindrical hx hh]; simp
  rw [hΔ, axialField_def, smul_smul, ← add_smul]
  exact ⟨fun hzero ↦ by simpa using congrArg (fun v : Vec3C ↦ v 2) hzero,
    fun hode ↦ by rw [hode, zero_smul]⟩

/-- Converse Maxwell synthesis on the annular shell `0 < ρ < a`: any `C²` solution `h` to the
order-zero Bessel ODE with `k² = waveNumberSq ω μ σ` and `σ ≠ 0` defines an exact solution
`(h(ρ) ẑ, -(h'(ρ) / σ) φ̂)` to `IsTimeHarmonicMaxwellOn` (L252). -/
theorem isTimeHarmonicMaxwellOn_of_besselZeroODE {a : ℝ} {ω σ : ℝ} {μ : ℂ}
    {h : ℝ → ℂ} (hσ : σ ≠ 0) (hh : ContDiffOn ℝ 2 h (Ioo 0 a))
    (hODE : ∀ ρ ∈ Ioo 0 a,
      deriv (deriv h) ρ + deriv h ρ / (ρ : ℂ) + waveNumberSq ω μ σ * h ρ = 0) :
    IsTimeHarmonicMaxwellOn {x : Euclid3 | 0 < cylRadius x ∧ cylRadius x < a} μ ω σ
      (axialField h) (azimuthalField (fun ρ ↦ -deriv h ρ / (σ : ℂ))) := by
  let e : ℝ → ℂ := fun ρ ↦ -deriv h ρ / (σ : ℂ)
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  intro x hx
  have hCx : ContDiffAt ℝ 2 h (cylRadius x) :=
    (hh (cylRadius x) hx).contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hdh : DifferentiableAt ℝ h (cylRadius x) := hCx.differentiableAt (by norm_num)
  have hdh' : DifferentiableAt ℝ (deriv h) (cylRadius x) :=
    (hCx.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hde : HasDerivAt e (-deriv (deriv h) (cylRadius x) / (σ : ℂ)) (cylRadius x) :=
    hdh'.hasDerivAt.neg.div_const (σ : ℂ)
  refine ⟨?_, ?_, classicalDivVec3C_axialField h x⟩
  · rw [classicalCurlVec3C_axialField hx.1 hdh, azimuthalField_def, smul_smul]
    congr 1; field_simp [hσc]
  · rw [classicalCurlVec3C_azimuthalField hx.1 hde.differentiableAt, hde.deriv, axialField_def,
      smul_smul]
    congr 1
    have hode_x := hODE (cylRadius x) hx
    have hsum : -deriv (deriv h) (cylRadius x) / (σ : ℂ) +
        e (cylRadius x) / (cylRadius x : ℂ) =
        -(deriv (deriv h) (cylRadius x) + deriv h (cylRadius x) / (cylRadius x : ℂ)) /
          (σ : ℂ) := by
      simp only [e]; ring
    rw [hsum, show -(deriv (deriv h) (cylRadius x) +
        deriv h (cylRadius x) / (cylRadius x : ℂ)) = waveNumberSq ω μ σ * h (cylRadius x) by
      linear_combination -hode_x, waveNumberSq_def]
    field_simp [hσc]

/-! ### Global smoothness and exact Maxwell solution across `ρ = 0` for `J₀` -/

/-- Order-zero regularized hypergeometric representation `J₀(z) = ₀F̃₁(; 1; -(z / 2)²)` on `ℂ`. -/
theorem besselJ_zero_eq_regularizedHGFun (z : ℂ) :
    Complex.besselJ 0 z = Complex.regularizedHGFun 0 {1} (-(z / 2) ^ 2) := by
  rw [Complex.besselJ_def]; simp

/-- Order-one regularized hypergeometric representation `J₁(z) = (z / 2) ₀F̃₁(; 2; -(z / 2)²)`
on `ℂ`. -/
theorem besselJ_one_eq_mul_regularizedHGFun (z : ℂ) :
    Complex.besselJ 1 z = (z / 2) * Complex.regularizedHGFun 0 {2} (-(z / 2) ^ 2) := by
  rw [Complex.besselJ_def]; simp [show (1 : ℂ) + 1 = 2 by norm_num]

private lemma contDiff_cylRadiusSq_complex :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Euclid3 ↦ ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (((EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff.pow 2).add
      ((EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).contDiff.pow 2))

/-- Global `C^∞` smoothness of `x ↦ J₀(k ρ(x))` on all of `Euclid3`, including `ρ(x) = 0`. -/
theorem contDiff_besselJ_zero_mul_cylRadius (k : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Euclid3 ↦ Complex.besselJ 0 (k * cylRadius x)) := by
  have heq : (fun x : Euclid3 ↦ Complex.besselJ 0 (k * cylRadius x)) =
      fun x ↦ Complex.regularizedHGFun 0 {1}
        (-(k ^ 2 / 4) * ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ)) := by
    ext x
    rw [besselJ_zero_eq_regularizedHGFun]
    congr 1
    have hsq : ((cylRadius x : ℂ) ^ 2) = ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast cylRadius_sq x
    calc -(k * (cylRadius x : ℂ) / 2) ^ 2
        = -(k ^ 2 / 4) * ((cylRadius x : ℂ) ^ 2) := by ring
      _ = -(k ^ 2 / 4) * ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) := by rw [hsq]
  rw [heq]
  exact ((Complex.analyticOnNhd_regularizedHGFun_zero (b := {(1 : ℂ)})).contDiff.restrict_scalars
    ℝ).comp (contDiff_const.mul contDiff_cylRadiusSq_complex)

/-- Global `C^∞` smoothness of the axial Bessel mode `x ↦ J₀(k ρ(x)) ẑ` on all of `Euclid3`. -/
theorem contDiff_axialField_besselJ_zero (k : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (axialField (fun ρ ↦ Complex.besselJ 0 (k * ρ))) := by
  refine contDiff_piLp' 2 fun j ↦ ?_
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [show (fun x : Euclid3 ↦ axialField (fun ρ ↦ Complex.besselJ 0 (k * ρ)) x 0) =
      fun _ ↦ (0 : ℂ) from funext fun x ↦ by simp]; exact contDiff_const
  · rw [show (fun x : Euclid3 ↦ axialField (fun ρ ↦ Complex.besselJ 0 (k * ρ)) x 1) =
      fun _ ↦ (0 : ℂ) from funext fun x ↦ by simp]; exact contDiff_const
  · rw [show (fun x : Euclid3 ↦ axialField (fun ρ ↦ Complex.besselJ 0 (k * ρ)) x 2) =
      fun x ↦ Complex.besselJ 0 (k * cylRadius x) from funext fun x ↦ by simp]
    exact contDiff_besselJ_zero_mul_cylRadius k

/-- Global `C^∞` smoothness of `x ↦ c J₁(k ρ(x)) φ̂(x)` on all of `Euclid3` across `ρ = 0`. -/
theorem contDiff_azimuthalField_besselJ_one (c k : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (azimuthalField (fun ρ ↦ c * Complex.besselJ 1 (k * ρ))) := by
  let vec : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 ![-(x 1 : ℂ), (x 0 : ℂ), 0]
  have hvec : ContDiff ℝ (⊤ : ℕ∞) vec := by
    refine contDiff_piLp' 2 fun j ↦ ?_
    fin_cases j
    · exact (Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).contDiff).neg
    · exact Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff
    · exact contDiff_const
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euclid3 ↦ c * (k / 2) *
      Complex.regularizedHGFun 0 {(2 : ℂ)} (-(k ^ 2 / 4) * ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ))) :=
    contDiff_const.mul
      (((Complex.analyticOnNhd_regularizedHGFun_zero (b := {(2 : ℂ)})).contDiff.restrict_scalars
        ℝ).comp (contDiff_const.mul contDiff_cylRadiusSq_complex))
  have heq : azimuthalField (fun ρ ↦ c * Complex.besselJ 1 (k * ρ)) =
      fun x ↦ (c * (k / 2) * Complex.regularizedHGFun 0 {(2 : ℂ)}
        (-(k ^ 2 / 4) * ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ))) • vec x := by
    ext x j
    by_cases hx : cylRadius x = 0
    · obtain ⟨hx0, hx1⟩ := (cylRadius_eq_zero_iff x).mp hx
      fin_cases j <;> simp [vec, hx, hx0, hx1]
    · have hρc : (cylRadius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have hsq : ((cylRadius x : ℂ) ^ 2) = ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast cylRadius_sq x
      have harg : -(k * (cylRadius x : ℂ) / 2) ^ 2 =
          -(k ^ 2 / 4) * ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) := by rw [← hsq]; ring
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          azimuthalField_apply, azimuthUnit_apply_zero, azimuthUnit_apply_one,
          azimuthUnit_apply_two, besselJ_one_eq_mul_regularizedHGFun, harg,
          PiLp.smul_apply, smul_eq_mul, vec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Fin.succ_zero_eq_one, Matrix.cons_val_fin_one, mul_zero]
      · field_simp [hρc]
      · field_simp [hρc]
  rw [heq]
  exact hsc.smul hvec

private lemma hasDerivAt_besselJ_zero_mul (k : ℂ) (ρ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ)))
      (k * deriv (Complex.besselJ 0) (k * (ρ : ℂ))) ρ := by
  have hlin : HasDerivAt (fun r : ℝ ↦ k * (r : ℂ)) k ρ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).const_mul k
  have hb := (Complex.analyticAt_besselJ_int 0 (k * (ρ : ℂ))).differentiableAt.hasDerivAt
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using hb.scomp ρ hlin

private lemma deriv_besselJ_zero_mul (k : ℂ) (ρ : ℝ) :
    deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) ρ =
      -k * Complex.besselJ 1 (k * (ρ : ℂ)) := by
  have h := (hasDerivAt_besselJ_zero_mul k ρ).deriv
  have hd0 := Complex.deriv_besselJ_int_eq_sub_div 0 (k * (ρ : ℂ))
  have hneg : Complex.besselJ ((-1 : ℤ) : ℂ) (k * (ρ : ℂ)) =
      -Complex.besselJ 1 (k * (ρ : ℂ)) := by
    simpa using Complex.besselJ_neg_int 1 (k * (ρ : ℂ))
  simp only [Int.cast_zero, zero_sub, zero_add] at hd0
  rw [h, hd0, show Complex.besselJ (-1 : ℂ) (k * (ρ : ℂ)) =
    Complex.besselJ ((-1 : ℤ) : ℂ) (k * (ρ : ℂ)) by simp, hneg]
  ring

/-- The scaled Bessel function `ρ ↦ J₀(k ρ)` solves the order-zero Bessel ODE for `ρ ≠ 0`. -/
theorem besselJ_zero_mul_ode (k : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ)))) ρ +
        deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) ρ / (ρ : ℂ) +
        k ^ 2 * Complex.besselJ 0 (k * (ρ : ℂ)) = 0 := by
  have hlin : HasDerivAt (fun r : ℝ ↦ k * (r : ℂ)) k ρ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).const_mul k
  have hfun : deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) =
      fun r : ℝ ↦ k * deriv (Complex.besselJ 0) (k * (r : ℂ)) :=
    funext fun r ↦ (hasDerivAt_besselJ_zero_mul k r).deriv
  have hd2_b : DifferentiableAt ℂ (deriv (Complex.besselJ 0)) (k * (ρ : ℂ)) := by
    simpa using (Complex.analyticAt_besselJ_int 0 (k * (ρ : ℂ))).deriv.differentiableAt
  have hd2 : HasDerivAt (fun r : ℝ ↦ k * deriv (Complex.besselJ 0) (k * (r : ℂ)))
      (k * (k * deriv (deriv (Complex.besselJ 0)) (k * (ρ : ℂ)))) ρ := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (hd2_b.hasDerivAt.scomp ρ hlin).const_mul k
  have hd_eq : deriv (deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ)))) ρ =
      k ^ 2 * deriv (deriv (Complex.besselJ 0)) (k * (ρ : ℂ)) := by
    rw [hfun, hd2.deriv]; ring
  have hb_ode := Complex.sq_mul_deriv_deriv_besselJ_int_add 0 (k * (ρ : ℂ))
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hb_ode
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  rw [hd_eq, (hasDerivAt_besselJ_zero_mul k ρ).deriv]
  apply mul_left_cancel₀ (pow_ne_zero 2 hρc)
  calc (ρ : ℂ) ^ 2 *
        (k ^ 2 * deriv (deriv (Complex.besselJ 0)) (k * (ρ : ℂ)) +
          k * deriv (Complex.besselJ 0) (k * (ρ : ℂ)) / (ρ : ℂ) +
          k ^ 2 * Complex.besselJ 0 (k * (ρ : ℂ)))
      = (k * (ρ : ℂ)) ^ 2 * deriv (deriv (Complex.besselJ 0)) (k * (ρ : ℂ)) +
          (k * (ρ : ℂ)) * deriv (Complex.besselJ 0) (k * (ρ : ℂ)) +
          (k * (ρ : ℂ)) ^ 2 * Complex.besselJ 0 (k * (ρ : ℂ)) := by field_simp [hρc]
    _ = 0 := hb_ode
    _ = (ρ : ℂ) ^ 2 * 0 := (mul_zero _).symm

/-- Exact full-space Maxwell solution `(J₀(k ρ) ẑ, (k / σ) J₁(k ρ) φ̂)` across `ρ = 0` on all of
`Euclid3` whenever `σ ≠ 0` and `k² = waveNumberSq ω μ σ`. -/
theorem isTimeHarmonicMaxwellOn_univ_besselJ_zero {ω σ : ℝ} {μ k : ℂ}
    (hσ : σ ≠ 0) (hk : k ^ 2 = waveNumberSq ω μ σ) :
    IsTimeHarmonicMaxwellOn Set.univ μ ω σ
      (axialField (fun ρ ↦ Complex.besselJ 0 (k * (ρ : ℂ))))
      (azimuthalField (fun ρ ↦ (k / (σ : ℂ)) * Complex.besselJ 1 (k * (ρ : ℂ)))) := by
  let H : Euclid3 → Vec3C := axialField (fun ρ ↦ Complex.besselJ 0 (k * (ρ : ℂ)))
  let E : Euclid3 → Vec3C :=
    azimuthalField (fun ρ ↦ (k / (σ : ℂ)) * Complex.besselJ 1 (k * (ρ : ℂ)))
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_axialField_besselJ_zero k
  have hE_cd : ContDiff ℝ (⊤ : ℕ∞) E := contDiff_azimuthalField_besselJ_one (k / (σ : ℂ)) k
  have hE_eq : (fun ρ : ℝ ↦ -deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) ρ / (σ : ℂ)) =
      fun ρ : ℝ ↦ (k / (σ : ℂ)) * Complex.besselJ 1 (k * (ρ : ℂ)) := by
    ext ρ; rw [deriv_besselJ_zero_mul]; ring
  have hpos : ∀ x ∈ {x : Euclid3 | 0 < cylRadius x},
      classicalCurlVec3C H x = (σ : ℂ) • E x ∧
        classicalCurlVec3C E x = (-Complex.I * (ω : ℂ) * μ) • H x ∧
        classicalDivVec3C H x = 0 := by
    intro x hx
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) := by
      have hb : ContDiff ℝ (⊤ : ℕ∞) (Complex.besselJ 0) := by
        simpa using (Complex.analyticOnNhd_besselJ_int 0).contDiff.restrict_scalars ℝ
      exact hb.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have hmax := isTimeHarmonicMaxwellOn_of_besselZeroODE (a := cylRadius x + 1) hσ
      ((hc.of_le (by simp)).contDiffOn)
      (fun ρ hρ ↦ by rw [← hk]; exact besselJ_zero_mul_ode k hρ.1.ne') x ⟨hx, by linarith⟩
    simpa only [H, E, ← hE_eq] using hmax
  have h1 := (contDiff_classicalCurlVec3C hH_cd).continuous.ext_on dense_cylRadius_pos
    (hE_cd.continuous.const_smul (σ : ℂ)) fun y hy ↦ (hpos y hy).1
  have h2 := (contDiff_classicalCurlVec3C hE_cd).continuous.ext_on dense_cylRadius_pos
    (hH_cd.continuous.const_smul (-Complex.I * (ω : ℂ) * μ)) fun y hy ↦ (hpos y hy).2.1
  have h3 := (contDiff_classicalDivVec3C hH_cd).continuous.ext_on dense_cylRadius_pos
    continuous_const fun y hy ↦ (hpos y hy).2.2
  intro x _
  exact ⟨congrFun h1 x, congrFun h2 x, congrFun h3 x⟩

/-- Specialization of `isTimeHarmonicMaxwellOn_univ_besselJ_zero` to `canonicalWaveNumber`
and any `ToroidalCore` (using `c.conductivity_pos`). -/
theorem isTimeHarmonicMaxwellOn_univ_core (c : ToroidalCore) (ω : ℝ) :
    IsTimeHarmonicMaxwellOn Set.univ c.permeability ω c.conductivity
      (axialField (fun ρ ↦
        Complex.besselJ 0 (canonicalWaveNumber ω c.permeability c.conductivity * (ρ : ℂ))))
      (azimuthalField (fun ρ ↦
        (canonicalWaveNumber ω c.permeability c.conductivity / (c.conductivity : ℂ)) *
          Complex.besselJ 1 (canonicalWaveNumber ω c.permeability c.conductivity * (ρ : ℂ)))) :=
  isTimeHarmonicMaxwellOn_univ_besselJ_zero c.conductivity_pos.ne'
    (canonicalWaveNumber_sq ω c.permeability c.conductivity)

end Papers.arxiv_2606_18270
