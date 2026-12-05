module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2609_32206.VlasovAmpere.Dimensional

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Multi-Dimensional Velocity Moments, Maxwell Stress, and Conservation Laws

Formalization of Section 2.1 of Gambo and Rossmanith
(`arXiv:2609.32206v1`), covering species macroscopic moments, the electrostatic Maxwell stress
tensor divergence identity, pre- and post-Maxwell local conservation of mass, momentum, and
total energy, the periodic-box divergence theorem, and global conservation on periodic boxes.

## Main declarations

* `speciesDensity`, `speciesMomentum`, `speciesEnergy`, `speciesStress`, `speciesEnergyFlux`.
* `maxwellStressTensor`, `IsCurlFreeAt`, `isCurlFreeAt_fin_three_iff`,
  `neg_field_mul_div_eq_neg_div_maxwellStress_dim`, `neg_field_mul_div_eq_neg_div_maxwellStress`.
* `multid_mass_pre`, `multid_momentum_pre`, `multid_energy_pre`.
* `multid_mass_post`, `multid_momentum_post_of_pre`, `multid_momentum_post`,
  `multid_energy_post_of_pre`, `multid_energy_post`.
* `spatialBox`, `PeriodicBoxFlux`, `integral_spatialBox_vecDiv_eq_zero`,
  `multid_global_conservation`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`,
  lines 333–408): `\eqref{eqn:multid-mass-pre}`–`\eqref{eqn:multid-energy-post}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32206

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 3. Multi-Dimensional Moments, Maxwell Stress Tensor, and Conservation Laws -/

section MultiDMoments

/-- Species number density $\rho_s(t, x) = \int_{\mathbb{R}^d} f_s(t, x, v)\,dv$. -/
def speciesDensity {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : ℝ :=
  ∫ v : Ed(d), g t x v

/-- Definitional unfolding of `speciesDensity`. -/
lemma speciesDensity_def {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) :
    speciesDensity g = fun t x ↦ ∫ v : Ed(d), g t x v := rfl

/-- Pointwise evaluation of `speciesDensity`. -/
@[simp, grind =]
lemma speciesDensity_apply {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    speciesDensity g t x = ∫ v : Ed(d), g t x v := rfl

/-- Species momentum density $(\rho_s u_s)(t, x) = \int_{\mathbb{R}^d} v f_s(t, x, v)\,dv$. -/
def speciesMomentum {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : Ed(d) :=
  ∫ v : Ed(d), g t x v • v

/-- Definitional unfolding of `speciesMomentum`. -/
lemma speciesMomentum_def {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) :
    speciesMomentum g = fun t x ↦ ∫ v : Ed(d), g t x v • v := rfl

/-- Pointwise evaluation of `speciesMomentum`. -/
@[simp, grind =]
lemma speciesMomentum_apply {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    speciesMomentum g t x = ∫ v : Ed(d), g t x v • v := rfl

/-- Species kinetic energy density $\mathcal{E}_s(t, x) = \int_{\mathbb{R}^d}
\frac{\|v\|^2}{2} f_s(t, x, v)\,dv$. -/
def speciesEnergy {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : ℝ :=
  ∫ v : Ed(d), (‖v‖ ^ 2 / 2) * g t x v

/-- Definitional unfolding of `speciesEnergy`. -/
lemma speciesEnergy_def {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) :
    speciesEnergy g = fun t x ↦ ∫ v : Ed(d), (‖v‖ ^ 2 / 2) * g t x v := rfl

/-- Pointwise evaluation of `speciesEnergy`. -/
@[simp, grind =]
lemma speciesEnergy_apply {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    speciesEnergy g t x = ∫ v : Ed(d), (‖v‖ ^ 2 / 2) * g t x v := rfl

/-- Species stress tensor $(\mathbb{E}_s)_{ij}(t, x) = \int_{\mathbb{R}^d} v_i v_j
f_s(t, x, v)\,dv$. -/
def speciesStress {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ v : Ed(d), (v i * v j) * g t x v

/-- Definitional unfolding of `speciesStress`. -/
lemma speciesStress_def {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) :
    speciesStress g = fun t x ↦ Matrix.of fun i j ↦ ∫ v : Ed(d), (v i * v j) * g t x v := rfl

/-- Entrywise evaluation of `speciesStress`. -/
@[simp, grind =]
lemma speciesStress_apply {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d))
    (i j : Fin d) :
    speciesStress g t x i j = ∫ v : Ed(d), (v i * v j) * g t x v := rfl

/-- Species energy flux $\mathcal{F}_s(t, x) = \int_{\mathbb{R}^d} \frac{v \|v\|^2}{2}
f_s(t, x, v)\,dv$. -/
def speciesEnergyFlux {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : Ed(d) :=
  ∫ v : Ed(d), ((‖v‖ ^ 2 / 2) * g t x v) • v

/-- Definitional unfolding of `speciesEnergyFlux`. -/
lemma speciesEnergyFlux_def {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) :
    speciesEnergyFlux g = fun t x ↦ ∫ v : Ed(d), ((‖v‖ ^ 2 / 2) * g t x v) • v := rfl

/-- Pointwise evaluation of `speciesEnergyFlux`. -/
@[simp, grind =]
lemma speciesEnergyFlux_apply {d : ℕ} (g : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    speciesEnergyFlux g t x = ∫ v : Ed(d), ((‖v‖ ^ 2 / 2) * g t x v) • v := rfl

lemma nonDimTotalCharge_eq_sum_speciesDensity {S d : ℕ} (p : NonDimParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    nonDimTotalCharge p f t x = ∑ s : Fin S, p.q s * speciesDensity (f s) t x := rfl

lemma nonDimTotalCurrent_eq_sum_speciesMomentum {S d : ℕ} (p : NonDimParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    nonDimTotalCurrent p f t x = ∑ s : Fin S, p.q s • speciesMomentum (f s) t x := rfl

/-- Electrostatic Maxwell stress tensor
$T_{ij}(x) = E_i(x) E_j(x) - \frac{1}{2} \delta_{ij} \|E(x)\|^2$. -/
def maxwellStressTensor {d : ℕ} (E : Ed(d) → Ed(d)) (x : Ed(d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ E x i * E x j - (1 / 2 : ℝ) * (if i = j then ‖E x‖ ^ 2 else 0)

/-- Definitional unfolding of `maxwellStressTensor`. -/
lemma maxwellStressTensor_def {d : ℕ} (E : Ed(d) → Ed(d)) :
    maxwellStressTensor E = fun x ↦
      Matrix.of fun i j ↦ E x i * E x j - (1 / 2 : ℝ) * (if i = j then ‖E x‖ ^ 2 else 0) := rfl

/-- Entrywise evaluation of `maxwellStressTensor`. -/
@[simp, grind =]
lemma maxwellStressTensor_apply {d : ℕ} (E : Ed(d) → Ed(d)) (x : Ed(d)) (i j : Fin d) :
    maxwellStressTensor E x i j =
      E x i * E x j - (1 / 2 : ℝ) * (if i = j then ‖E x‖ ^ 2 else 0) := rfl

/-- Pointwise curl-free condition $\partial_{x_j} E_i(x) = \partial_{x_i} E_j(x)$ for all
coordinate indices `i, j`. -/
def IsCurlFreeAt {d : ℕ} (E : Ed(d) → Ed(d)) (x : Ed(d)) : Prop :=
  ∀ i j : Fin d,
    fderiv ℝ (fun y ↦ E y i) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ E y j) x (EuclideanSpace.single i 1)

/-- Characterization of `IsCurlFreeAt`. -/
@[simp, grind =]
lemma isCurlFreeAt_iff {d : ℕ} (E : Ed(d) → Ed(d)) (x : Ed(d)) :
    IsCurlFreeAt E x ↔ ∀ i j : Fin d,
      fderiv ℝ (fun y ↦ E y i) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ E y j) x (EuclideanSpace.single i 1) := Iff.rfl

/-- In three dimensions, `IsCurlFreeAt E x` holds iff all three curl components vanish at `x`. -/
theorem isCurlFreeAt_fin_three_iff (E : Ed(3) → Ed(3)) (x : Ed(3)) :
    IsCurlFreeAt E x ↔
      fderiv ℝ (fun y ↦ E y 2) x (EuclideanSpace.single 1 1) -
          fderiv ℝ (fun y ↦ E y 1) x (EuclideanSpace.single 2 1) = 0 ∧
        fderiv ℝ (fun y ↦ E y 0) x (EuclideanSpace.single 2 1) -
          fderiv ℝ (fun y ↦ E y 2) x (EuclideanSpace.single 0 1) = 0 ∧
        fderiv ℝ (fun y ↦ E y 1) x (EuclideanSpace.single 0 1) -
          fderiv ℝ (fun y ↦ E y 0) x (EuclideanSpace.single 1 1) = 0 := by
  rw [isCurlFreeAt_iff]
  constructor
  · intro h
    exact ⟨sub_eq_zero.mpr (h 2 1), sub_eq_zero.mpr (h 0 2), sub_eq_zero.mpr (h 1 0)⟩
  · rintro ⟨h0, h1, h2⟩ i j
    fin_cases i <;> fin_cases j <;> dsimp <;> linarith

/-- General-dimension Maxwell stress divergence identity for a curl-free differentiable field:
$-E_i(x) (\nabla_x \cdot E)(x) = -\sum_j \partial_{x_j} T_{ij}(x)$. -/
theorem neg_field_mul_div_eq_neg_div_maxwellStress_dim {d : ℕ} {E : Ed(d) → Ed(d)} {x : Ed(d)}
    (hE : DifferentiableAt ℝ E x) (hcurl : IsCurlFreeAt E x) (i : Fin d) :
    -(E x i) * vecDiv E x =
      -(∑ j : Fin d,
        fderiv ℝ (fun y ↦ maxwellStressTensor E y i j) x (EuclideanSpace.single j 1)) := by
  have hE_coord : ∀ k : Fin d, DifferentiableAt ℝ (fun y ↦ E y k) x := fun k ↦
    (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) k : Ed(d) →L[ℝ] ℝ).differentiableAt.comp x hE
  have hsum_fd : HasFDerivAt (fun y ↦ ∑ k : Fin d, E y k ^ 2)
      (∑ k : Fin d, (2 * E x k) • fderiv ℝ (fun y ↦ E y k) x) x :=
    HasFDerivAt.fun_sum fun k _ ↦ by
      simpa [pow_one, mul_comm] using (hE_coord k).hasFDerivAt.pow 2
  have hnorm_sq_fd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖E y‖ ^ 2)
      ((1 / 2 : ℝ) • ∑ k : Fin d, (2 * E x k) • fderiv ℝ (fun y ↦ E y k) x) x := by
    have heq : (fun y ↦ (1 / 2 : ℝ) * ‖E y‖ ^ 2) =
        fun y ↦ (1 / 2 : ℝ) * ∑ k : Fin d, E y k ^ 2 := by
      funext y
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    exact hsum_fd.const_mul (1 / 2 : ℝ)
  have hderiv_norm_sq : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ‖E y‖ ^ 2) x (EuclideanSpace.single j 1) =
        ∑ k : Fin d, E x k * fderiv ℝ (fun y ↦ E y k) x (EuclideanSpace.single j 1) := by
    intro j
    rw [hnorm_sq_fd.fderiv, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    ring
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ maxwellStressTensor E y i j) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ E y i) x (EuclideanSpace.single j 1) * E x j +
          E x i * fderiv ℝ (fun y ↦ E y j) x (EuclideanSpace.single j 1) -
          if i = j then
            ∑ k : Fin d, E x k * fderiv ℝ (fun y ↦ E y k) x (EuclideanSpace.single j 1)
          else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      have hfun : (fun y ↦ maxwellStressTensor E y i i) =
          fun y ↦ E y i * E y i - (1 / 2 : ℝ) * ‖E y‖ ^ 2 := by
        funext y
        simp [maxwellStressTensor_apply]
      have hfd := ((hE_coord i).hasFDerivAt.fun_mul (hE_coord i).hasFDerivAt).fun_sub hnorm_sq_fd
      rw [hfun, hfd.fderiv, sub_apply, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul]
      simp only [↓reduceIte]
      have hns : (1 / 2 : ℝ) * (∑ k : Fin d, (2 * E x k) • fderiv ℝ (fun y ↦ E y k) x)
            (EuclideanSpace.single i 1) =
          ∑ k : Fin d, E x k * fderiv ℝ (fun y ↦ E y k) x (EuclideanSpace.single i 1) := by
        have h1 := hderiv_norm_sq i
        rwa [hnorm_sq_fd.fderiv, smul_apply, smul_eq_mul] at h1
      rw [hns]
      ring
    · have hfun : (fun y ↦ maxwellStressTensor E y i j) = fun y ↦ E y i * E y j := by
        funext y
        simp [maxwellStressTensor_apply, hij]
      have hfd := (hE_coord i).hasFDerivAt.fun_mul (hE_coord j).hasFDerivAt
      rw [hfun, hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      simp only [hij, ↓reduceIte, sub_zero]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum, vecDiv_apply]
  have hcurl_sum : ∑ j : Fin d, fderiv ℝ (fun y ↦ E y i) x (EuclideanSpace.single j 1) * E x j =
      ∑ k : Fin d, E x k * fderiv ℝ (fun y ↦ E y k) x (EuclideanSpace.single i 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcurl i j, mul_comm]
  rw [hcurl_sum]
  ring

/-- **Maxwell stress tensor divergence identity in 3D**: for a curl-free differentiable field
`E : ℝ³ → ℝ³`, `-(E x i) * div E x = -(∑ j, ∂_j (T x i j))`, and the three components match
the explicit coordinate expansions in `x, y, z`. -/
theorem neg_field_mul_div_eq_neg_div_maxwellStress {E : Ed(3) → Ed(3)} {x : Ed(3)}
    (hE : DifferentiableAt ℝ E x) (hcurl : IsCurlFreeAt E x) :
    (∀ i : Fin 3, -(E x i) * vecDiv E x =
      -(∑ j : Fin 3,
        fderiv ℝ (fun y ↦ maxwellStressTensor E y i j) x (EuclideanSpace.single j 1))) ∧
    (-(E x 0) * vecDiv E x =
      -(fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * (E y 0 ^ 2 - E y 1 ^ 2 - E y 2 ^ 2)) x
          (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ E y 0 * E y 1) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (fun y ↦ E y 0 * E y 2) x (EuclideanSpace.single 2 1))) ∧
    (-(E x 1) * vecDiv E x =
      -(fderiv ℝ (fun y ↦ E y 1 * E y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * (E y 1 ^ 2 - E y 0 ^ 2 - E y 2 ^ 2)) x
          (EuclideanSpace.single 1 1) +
        fderiv ℝ (fun y ↦ E y 1 * E y 2) x (EuclideanSpace.single 2 1))) ∧
    (-(E x 2) * vecDiv E x =
      -(fderiv ℝ (fun y ↦ E y 2 * E y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ E y 2 * E y 1) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * (E y 2 ^ 2 - E y 0 ^ 2 - E y 1 ^ 2)) x
          (EuclideanSpace.single 2 1))) := by
  have hgen := fun i ↦ neg_field_mul_div_eq_neg_div_maxwellStress_dim hE hcurl i
  have hnorm : ∀ y : Ed(3), ‖E y‖ ^ 2 = E y 0 ^ 2 + E y 1 ^ 2 + E y 2 ^ 2 := fun y ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine ⟨hgen, ?_, ?_, ?_⟩
  · have h0 := hgen 0
    rw [Fin.sum_univ_three] at h0
    have hT00 : (fun y ↦ maxwellStressTensor E y 0 0) =
        fun y ↦ (1 / 2 : ℝ) * (E y 0 ^ 2 - E y 1 ^ 2 - E y 2 ^ 2) := by
      funext y; simp [maxwellStressTensor_apply, hnorm]; ring
    have hT01 : (fun y ↦ maxwellStressTensor E y 0 1) = fun y ↦ E y 0 * E y 1 := by
      funext y; simp [maxwellStressTensor_apply]
    have hT02 : (fun y ↦ maxwellStressTensor E y 0 2) = fun y ↦ E y 0 * E y 2 := by
      funext y; simp [maxwellStressTensor_apply]
    rwa [hT00, hT01, hT02] at h0
  · have h1 := hgen 1
    rw [Fin.sum_univ_three] at h1
    have hT10 : (fun y ↦ maxwellStressTensor E y 1 0) = fun y ↦ E y 1 * E y 0 := by
      funext y; simp [maxwellStressTensor_apply]
    have hT11 : (fun y ↦ maxwellStressTensor E y 1 1) =
        fun y ↦ (1 / 2 : ℝ) * (E y 1 ^ 2 - E y 0 ^ 2 - E y 2 ^ 2) := by
      funext y; simp [maxwellStressTensor_apply, hnorm]; ring
    have hT12 : (fun y ↦ maxwellStressTensor E y 1 2) = fun y ↦ E y 1 * E y 2 := by
      funext y; simp [maxwellStressTensor_apply]
    rwa [hT10, hT11, hT12] at h1
  · have h2 := hgen 2
    rw [Fin.sum_univ_three] at h2
    have hT20 : (fun y ↦ maxwellStressTensor E y 2 0) = fun y ↦ E y 2 * E y 0 := by
      funext y; simp [maxwellStressTensor_apply]
    have hT21 : (fun y ↦ maxwellStressTensor E y 2 1) = fun y ↦ E y 2 * E y 1 := by
      funext y; simp [maxwellStressTensor_apply]
    have hT22 : (fun y ↦ maxwellStressTensor E y 2 2) =
        fun y ↦ (1 / 2 : ℝ) * (E y 2 ^ 2 - E y 0 ^ 2 - E y 1 ^ 2) := by
      funext y; simp [maxwellStressTensor_apply, hnorm]; ring
    rwa [hT20, hT21, hT22] at h2

private lemma integrable_of_weight3 {d : ℕ} {g : Ed(d) → ℝ} {φ : Ed(d) → ℝ}
    (hφ_meas : Continuous φ) (hg_meas : Continuous g)
    (hbound : ∀ v : Ed(d), |φ v| ≤ (1 + ‖v‖) ^ 3)
    (hint : Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |g v|)) :
    Integrable (fun v : Ed(d) ↦ φ v * g v) :=
  hint.mono' (hφ_meas.mul hg_meas).aestronglyMeasurable
    (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound v) (abs_nonneg (g v)))

private lemma integrable_vec_of_weight3 {d : ℕ} {g : Ed(d) → ℝ} {φ : Ed(d) → Ed(d)}
    (hφ_meas : Continuous φ) (hg_meas : Continuous g)
    (hbound : ∀ v : Ed(d), ‖φ v‖ ≤ (1 + ‖v‖) ^ 3)
    (hint : Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |g v|)) :
    Integrable (fun v : Ed(d) ↦ g v • φ v) :=
  hint.mono' (hg_meas.smul hφ_meas).aestronglyMeasurable
    (ae_of_all _ fun v ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound v) (abs_nonneg (g v)))

private lemma le_one_add_norm_sq {d : ℕ} (v : Ed(d)) : 1 + ‖v‖ ≤ (1 + ‖v‖) ^ 2 := by
  have h : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
  nlinarith

private lemma le_one_add_norm_cube {d : ℕ} (v : Ed(d)) : (1 + ‖v‖) ^ 2 ≤ (1 + ‖v‖) ^ 3 := by
  have h : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
  nlinarith [sq_nonneg (1 + ‖v‖)]

private lemma norm_sq_half_le_cube {d : ℕ} (v : Ed(d)) : ‖v‖ ^ 2 / 2 ≤ (1 + ‖v‖) ^ 3 := by
  have hn : 0 ≤ ‖v‖ := norm_nonneg v
  have h1 : ‖v‖ ^ 2 / 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith
  exact h1.trans (le_one_add_norm_cube v)

private lemma mul_coord_le_cube {d : ℕ} (v : Ed(d)) (i j : Fin d) :
    |v i * v j| ≤ (1 + ‖v‖) ^ 3 := by
  rw [abs_mul]
  have hi : |v i| ≤ 1 + ‖v‖ := (PiLp.norm_apply_le v i).trans (le_add_of_nonneg_left zero_le_one)
  have hj : |v j| ≤ 1 + ‖v‖ := (PiLp.norm_apply_le v j).trans (le_add_of_nonneg_left zero_le_one)
  have h1 : |v i| * |v j| ≤ (1 + ‖v‖) ^ 2 := by nlinarith [abs_nonneg (v i), abs_nonneg (v j)]
  exact h1.trans (le_one_add_norm_cube v)

private lemma norm_half_norm_sq_smul_le_cube {d : ℕ} (v : Ed(d)) :
    ‖(‖v‖ ^ 2 / 2) • v‖ ≤ (1 + ‖v‖) ^ 3 := by
  have hn : 0 ≤ ‖v‖ := norm_nonneg v
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ‖v‖]

private lemma integrable_of_weight2 {d : ℕ} {g : Ed(d) → ℝ} {φ : Ed(d) → ℝ}
    (hφ_meas : Continuous φ) (hg_meas : Continuous g)
    (hbound : ∀ v : Ed(d), |φ v| ≤ (1 + ‖v‖) ^ 2)
    (hint : Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 2 * |g v|)) :
    Integrable (fun v : Ed(d) ↦ φ v * g v) :=
  hint.mono' (hφ_meas.mul hg_meas).aestronglyMeasurable
    (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound v) (abs_nonneg (g v)))

private lemma integral_coord_mul_fderiv_vel {d : ℕ} {g : Ed(d) → ℝ}
    (hg_diff : ∀ v, DifferentiableAt ℝ g v) (hg_int : Integrable g)
    (w : Ed(d)) (i : Fin d) (hvg_int : Integrable (fun v ↦ v i * g v))
    (hvgd_int : Integrable (fun v ↦ v i * fderiv ℝ g v w)) :
    ∫ v : Ed(d), v i * fderiv ℝ g v w = -(w i) * ∫ v : Ed(d), g v := by
  let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
  have hfd : ∀ v : Ed(d), fderiv ℝ (fun u : Ed(d) ↦ u i) v w = w i := fun v ↦
    congrArg (fun M : Ed(d) →L[ℝ] ℝ ↦ M w) L.hasFDerivAt.fderiv
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Ed(d))))
    (f := fun v : Ed(d) ↦ v i) (g := g) (v := w)
    (by simp_rw [hfd]; exact hg_int.const_mul (w i)) hvgd_int hvg_int
    (fun v _ ↦ L.differentiableAt) (fun v _ ↦ hg_diff v)
  simp_rw [hfd, integral_const_mul] at h
  linarith

private lemma integral_half_norm_sq_mul_fderiv_vel {d : ℕ} {g : Ed(d) → ℝ}
    (hg_diff : ∀ v, DifferentiableAt ℝ g v)
    (w : Ed(d)) (hvg_int : Integrable (fun v ↦ (‖v‖ ^ 2 / 2) * g v))
    (hing_int : Integrable (fun v ↦ ⟪v, w⟫ * g v))
    (hv_vec_int : Integrable (fun v ↦ g v • v))
    (hvgd_int : Integrable (fun v ↦ (‖v‖ ^ 2 / 2) * fderiv ℝ g v w)) :
    ∫ v : Ed(d), (‖v‖ ^ 2 / 2) * fderiv ℝ g v w = -⟪∫ v : Ed(d), g v • v, w⟫ := by
  have hderiv : ∀ v : Ed(d),
      HasFDerivAt (fun u : Ed(d) ↦ ‖u‖ ^ 2 / 2) (innerSL ℝ v) v := fun v ↦ by
    have h1 : HasFDerivAt (fun u : Ed(d) ↦ ⟪u, u⟫)
        ((fderivInnerCLM ℝ (v, v)).comp ((ContinuousLinearMap.id ℝ (Ed(d))).prod
          (ContinuousLinearMap.id ℝ (Ed(d))))) v :=
      (hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)
    have h2 : (fun u : Ed(d) ↦ ‖u‖ ^ 2 / 2) = fun u ↦ (1 / 2 : ℝ) * ⟪u, u⟫ := by
      funext u
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [h2]
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext u
    simp only [fderivInnerCLM_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      innerSL_apply_apply]
    rw [real_inner_comm v u]
    ring
  have hfd : ∀ v : Ed(d), fderiv ℝ (fun u : Ed(d) ↦ ‖u‖ ^ 2 / 2) v w = ⟪v, w⟫ := fun v ↦ by
    rw [(hderiv v).fderiv, innerSL_apply_apply]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Ed(d))))
    (f := fun u : Ed(d) ↦ ‖u‖ ^ 2 / 2) (g := g) (v := w)
    (by simp_rw [hfd]; exact hing_int) hvgd_int hvg_int
    (fun v _ ↦ (hderiv v).differentiableAt) (fun v _ ↦ hg_diff v)
  simp_rw [hfd] at h
  have hinner : ∫ v : Ed(d), ⟪v, w⟫ * g v = ⟪∫ v : Ed(d), g v • v, w⟫ := by
    have hcomm := (innerSL ℝ w).integral_comp_comm hv_vec_int
    simp only [innerSL_apply_apply, real_inner_smul_right] at hcomm
    calc ∫ v : Ed(d), ⟪v, w⟫ * g v = ∫ v : Ed(d), g v * ⟪w, v⟫ := by
          refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
          dsimp only
          rw [real_inner_comm v w, mul_comm]
      _ = ⟪w, ∫ v : Ed(d), g v • v⟫ := hcomm
      _ = ⟪∫ v : Ed(d), g v • v, w⟫ := real_inner_comm _ _
  rw [h, hinner]

/-- **Multi-dimensional local mass balance**: from the Vlasov PDE and velocity decay,
$\partial_t (\sum_s m_s \rho_s) + \nabla_x \cdot (\sum_s m_s \rho_s u_s) = 0$. -/
theorem multid_mass_pre {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d))
    (hmom : ∀ s, Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |f s t x v|))
    (hvderiv : ∀ s, Integrable (fun v : Ed(d) ↦
      (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w ↦ f s t x w) v (E t x)|))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + ‖v‖) ^ 2 * |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v,
        (1 + ‖v‖) ^ 3 * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b v) :
    deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesDensity (f s) τ x) t +
      vecDiv (fun y ↦ ∑ s : Fin S, p.m s • speciesMomentum (f s) t y) x = 0 := by
  choose δt hδt bt hbt hdomt using hdom_t
  choose δx hδx bx hbx hdomx using hdom_x
  have hfs_cont : ∀ s τ y, Continuous fun v ↦ f s τ y v := fun s τ y ↦
    (hf_cd s).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hf_int : ∀ s, Integrable (fun v ↦ f s t x v) := fun s ↦ by
    simpa using integrable_of_weight3 (φ := fun _ : Ed(d) ↦ (1 : ℝ)) continuous_const
      (hfs_cont s t x)
      (fun v ↦ by
        simpa using ((le_add_of_nonneg_right (norm_nonneg v)).trans
          (le_one_add_norm_sq v)).trans (le_one_add_norm_cube v))
      (hmom s)
  have hvf_int : ∀ s, Integrable (fun v ↦ f s t x v • v) := fun s ↦
    integrable_vec_of_weight3 continuous_id (hfs_cont s t x)
      (fun v ↦ ((le_add_of_nonneg_left zero_le_one).trans (le_one_add_norm_sq v)).trans
        (le_one_add_norm_cube v)) (hmom s)
  have hdt_s : ∀ s, HasDerivAt (fun τ ↦ speciesDensity (f s) τ x)
      (∫ v : Ed(d), deriv (fun τ' ↦ f s τ' x v) t) t := fun s ↦ by
    simpa [speciesDensity_apply] using
      Detail.hasDerivAt_velIntegral_of_dom (φ := fun _ : Ed(d) ↦ (1 : ℝ)) continuous_const
        (hf_cd s) (by simpa using hf_int s) (hδt s) (hbt s) (fun τ hτ v ↦ by
          have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ 2 := by
            have : 0 ≤ ‖v‖ := norm_nonneg v; nlinarith
          simpa using (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (hdomt s τ hτ v))
  have hdt : deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesDensity (f s) τ x) t =
      ∑ s : Fin S, p.m s * ∫ v : Ed(d), deriv (fun τ' ↦ f s τ' x v) t :=
    (HasDerivAt.fun_sum fun s _ ↦ (hdt_s s).const_mul (p.m s)).deriv
  have hdom_x1 : ∀ s, ∀ y ∈ Metric.ball x (δx s), ∀ v : Ed(d),
      ‖v‖ * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ bx s v := fun s y hy v ↦ by
    have h1 : ‖v‖ ≤ (1 + ‖v‖) ^ 3 :=
      ((le_add_of_nonneg_left zero_le_one).trans (le_one_add_norm_sq v)).trans
        (le_one_add_norm_cube v)
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hdomx s y hy v)
  have hvf_near : ∀ s : Fin S, ∀ᶠ y in 𝓝 x, Integrable (fun v ↦ f s t y v • v) := fun s ↦
    Filter.eventually_of_mem (Metric.ball_mem_nhds x (hδx s))
      (Detail.integrable_near_vec_of_dom_x continuous_id (hf_cd s) (hvf_int s) (hδx s) (hbx s)
        (hdom_x1 s))
  have hdiff_s : ∀ s : Fin S, ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ (speciesMomentum (f s) t y) i) x := fun s i ↦ by
    let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
    have hcoord : (fun y ↦ (speciesMomentum (f s) t y) i) =ᶠ[𝓝 x]
        fun y ↦ ∫ v : Ed(d), v i * f s t y v := by
      filter_upwards [hvf_near s] with y hy
      simpa [speciesMomentum_apply, L, mul_comm] using (L.integral_comp_comm hy).symm
    have hint_i : Integrable (fun v ↦ v i * f s t x v) := by
      simpa [L, mul_comm] using L.integrable_comp (hvf_int s)
    exact (Detail.hasFDerivAt_velIntegral_of_dom L.continuous (hf_cd s) hint_i (hδx s) (hbx s)
      (fun y hy v ↦ (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i)
        (norm_nonneg _)).trans (hdom_x1 s y hy v))).differentiableAt.congr_of_eventuallyEq
      hcoord
  have hdiv_s : ∀ s : Fin S,
      vecDiv (fun y ↦ speciesMomentum (f s) t y) x =
        ∫ v : Ed(d), fderiv ℝ (fun y' ↦ f s t y' v) x v := fun s ↦
    Detail.vecDiv_velIntegral_eq continuous_id (hf_cd s) (hvf_int s) (hδx s) (hbx s) (hdom_x1 s)
  have hdiv : vecDiv (fun y ↦ ∑ s : Fin S, p.m s • speciesMomentum (f s) t y) x =
      ∑ s : Fin S, p.m s * ∫ v : Ed(d), fderiv ℝ (fun y' ↦ f s t y' v) x v := by
    rw [vecDiv_apply]
    have hcoord : ∀ i : Fin d,
        fderiv ℝ (fun y ↦ (∑ s : Fin S, p.m s • speciesMomentum (f s) t y) i) x
            (EuclideanSpace.single i 1) =
          ∑ s : Fin S, p.m s * fderiv ℝ (fun y ↦ speciesMomentum (f s) t y i) x
            (EuclideanSpace.single i 1) := by
      intro i
      have hfun : (fun y ↦ (∑ s : Fin S, p.m s • speciesMomentum (f s) t y) i) =
          fun y ↦ ∑ s : Fin S, p.m s * speciesMomentum (f s) t y i := by
        funext y; simp
      rw [hfun, fderiv_fun_sum fun s _ ↦ (hdiff_s s i).const_mul (p.m s)]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [fderiv_const_mul (hdiff_s s i)]
      rfl
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← vecDiv_apply, hdiv_s s]
  rw [hdt, hdiv, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hint_t : Integrable (fun v ↦ deriv (fun τ' ↦ f s τ' x v) t) :=
    (hbt s).mono' (Detail.continuous_t_deriv (hf_cd s) t x).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs]
        have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ 2 := by
          have : 0 ≤ ‖v‖ := norm_nonneg v; nlinarith
        exact ((le_mul_of_one_le_left (abs_nonneg _) h1).trans
          (hdomt s t (Metric.mem_ball_self (hδt s)) v)))
  have hint_x : Integrable (fun v ↦ fderiv ℝ (fun y' ↦ f s t y' v) x v) :=
    (hbx s).mono'
      ((Detail.continuous_x_fderiv (hf_cd s) t x).clm_apply continuous_id).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs]
        exact ((fderiv ℝ (fun y' ↦ f s t y' v) x).le_opNorm v).trans
          (by rw [mul_comm]; exact hdom_x1 s x (Metric.mem_ball_self (hδx s)) v))
  rw [← mul_add, ← integral_add hint_t hint_x]
  have hpde : ∀ v : Ed(d),
      deriv (fun τ' ↦ f s τ' x v) t + fderiv ℝ (fun y' ↦ f s t y' v) x v =
        -(p.q s / p.m s) * fderiv ℝ (fun w ↦ f s t x w) v (E t x) := fun v ↦ by
    have h1 := hva.vlasov s t x v
    rw [map_smul, smul_eq_mul] at h1
    linarith
  have hfv_int : Integrable (fun v ↦ fderiv ℝ (fun w ↦ f s t x w) v (E t x)) := by
    simpa using integrable_of_weight2 (φ := fun _ : Ed(d) ↦ (1 : ℝ)) continuous_const
      (Detail.continuous_vel_deriv (hf_cd s) t x (E t x))
      (fun v ↦ by
        have : 0 ≤ ‖v‖ := norm_nonneg v
        simpa using (by nlinarith : (1 : ℝ) ≤ (1 + ‖v‖) ^ 2)) (hvderiv s)
  simp_rw [hpde, integral_const_mul,
    Detail.integral_fderiv_vel_eq_zero (Detail.diff_v_slice (hf_cd s) t x) (hf_int s) (E t x)
      hfv_int,
    mul_zero]

/-- **Multi-dimensional local momentum balance (pre-Maxwell-stress)**:
$\partial_t (\sum_s m_s \rho_s u_s)_i + \sum_j \partial_{x_j} (\sum_s m_s (\mathbb{E}_s)_{ij})
- E_i (\sum_s q_s \rho_s) = 0$. -/
theorem multid_momentum_pre {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d))
    (hmom : ∀ s, Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |f s t x v|))
    (hvderiv : ∀ s, Integrable (fun v : Ed(d) ↦
      (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w ↦ f s t x w) v (E t x)|))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + ‖v‖) ^ 2 * |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v,
        (1 + ‖v‖) ^ 3 * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b v)
    (i : Fin d) :
    deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesMomentum (f s) τ x i) t +
      ∑ j : Fin d, fderiv ℝ (fun y ↦ ∑ s : Fin S, p.m s * speciesStress (f s) t y i j) x
        (EuclideanSpace.single j 1) -
      E t x i * (∑ s : Fin S, p.q s * speciesDensity (f s) t x) = 0 := by
  choose δt hδt bt hbt hdomt using hdom_t
  choose δx hδx bx hbx hdomx using hdom_x
  have hfs_cont : ∀ s τ y, Continuous fun v ↦ f s τ y v := fun s τ y ↦
    (hf_cd s).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hf_int : ∀ s, Integrable (fun v ↦ f s t x v) := fun s ↦ by
    simpa using integrable_of_weight3 (φ := fun _ : Ed(d) ↦ (1 : ℝ)) continuous_const
      (hfs_cont s t x)
      (fun v ↦ by
        simpa using ((le_add_of_nonneg_right (norm_nonneg v)).trans
          (le_one_add_norm_sq v)).trans (le_one_add_norm_cube v))
      (hmom s)
  have hvf_int : ∀ s, Integrable (fun v ↦ f s t x v • v) := fun s ↦
    integrable_vec_of_weight3 continuous_id (hfs_cont s t x)
      (fun v ↦ ((le_add_of_nonneg_left zero_le_one).trans (le_one_add_norm_sq v)).trans
        (le_one_add_norm_cube v)) (hmom s)
  let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
  have hdt_s : ∀ s, HasDerivAt (fun τ ↦ speciesMomentum (f s) τ x i)
      (∫ v : Ed(d), v i * deriv (fun τ' ↦ f s τ' x v) t) t := by
    intro s
    have hnear : ∀ᶠ τ in 𝓝 t, Integrable (fun v ↦ f s τ x v • v) := by
      filter_upwards [Metric.ball_mem_nhds t (hδt s)] with τ hτ
      have hmeas : AEStronglyMeasurable (fun v : Ed(d) ↦ f s τ x v • v) volume :=
        ((hfs_cont s τ x).smul continuous_id).aestronglyMeasurable
      refine integrable_of_norm_sub_le hmeas (hvf_int s) ((hbt s).const_mul |τ - t|)
        (ae_of_all _ fun v ↦ ?_)
      have hlip := (convex_ball t (δt s)).norm_image_sub_le_of_norm_deriv_le
        (f := fun τ' ↦ f s τ' x v • v)
        (fun τ' _ ↦
          ((Detail.diff_t_slice (hf_cd s) τ' x v).hasDerivAt.smul_const v).differentiableAt)
        (fun τ' hτ' ↦ by
          rw [((Detail.diff_t_slice (hf_cd s) τ' x v).hasDerivAt.smul_const v).deriv, norm_smul,
            Real.norm_eq_abs, mul_comm]
          have h1 : ‖v‖ ≤ (1 + ‖v‖) ^ 2 :=
            (le_add_of_nonneg_left zero_le_one).trans (le_one_add_norm_sq v)
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (hdomt s τ' hτ' v))
        (Metric.mem_ball_self (hδt s)) hτ
      rw [norm_sub_rev] at hlip
      simpa only [Real.norm_eq_abs, mul_comm (bt s v) |τ - t|] using hlip
    have hev : (fun τ ↦ speciesMomentum (f s) τ x i) =ᶠ[𝓝 t]
        fun τ ↦ ∫ v : Ed(d), v i * f s τ x v := by
      filter_upwards [hnear] with τ hτ
      simpa [speciesMomentum_apply, L, mul_comm] using (L.integral_comp_comm hτ).symm
    have hint_i : Integrable (fun v ↦ v i * f s t x v) := by
      simpa [L, mul_comm] using L.integrable_comp (hvf_int s)
    have hderiv := Detail.hasDerivAt_velIntegral_of_dom L.continuous (hf_cd s) hint_i (hδt s)
      (hbt s) (fun τ hτ v ↦ by
        have h1 : ‖v i‖ ≤ (1 + ‖v‖) ^ 2 := by
          rw [Real.norm_eq_abs]
          exact ((PiLp.norm_apply_le v i).trans (le_add_of_nonneg_left zero_le_one)).trans
            (le_one_add_norm_sq v)
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (hdomt s τ hτ v))
    exact hderiv.congr_of_eventuallyEq hev
  have hdt : deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesMomentum (f s) τ x i) t =
      ∑ s : Fin S, p.m s * ∫ v : Ed(d), v i * deriv (fun τ' ↦ f s τ' x v) t :=
    (HasDerivAt.fun_sum fun s _ ↦ (hdt_s s).const_mul (p.m s)).deriv
  have hfd_stress : ∀ s j, HasFDerivAt (fun y ↦ speciesStress (f s) t y i j)
      (∫ v : Ed(d), (v i * v j) • fderiv ℝ (fun y' ↦ f s t y' v) x) x := by
    intro s j
    let Lj : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) j
    exact Detail.hasFDerivAt_velIntegral_of_dom
      (L.continuous.mul Lj.continuous) (hf_cd s)
      (integrable_of_weight3 (L.continuous.mul Lj.continuous) (hfs_cont s t x)
        (fun v ↦ mul_coord_le_cube v i j) (hmom s))
      (hδx s) (hbx s)
      (fun y hy v ↦ (mul_le_mul_of_nonneg_right (mul_coord_le_cube v i j)
        (norm_nonneg _)).trans (hdomx s y hy v))
  have hgrad_stress : ∀ s j, Integrable (fun v : Ed(d) ↦
      (v i * v j) • fderiv ℝ (fun y' ↦ f s t y' v) x) := by
    intro s j
    let Lj : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) j
    refine (hbx s).mono'
      ((L.continuous.mul Lj.continuous).smul
        (Detail.continuous_x_fderiv (hf_cd s) t x)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (mul_coord_le_cube v i j) (norm_nonneg _)).trans
          (hdomx s x (Metric.mem_ball_self (hδx s)) v))
  have hdiv_stress : ∑ j : Fin d, fderiv ℝ
        (fun y ↦ ∑ s : Fin S, p.m s * speciesStress (f s) t y i j) x
          (EuclideanSpace.single j 1) =
      ∑ s : Fin S, p.m s *
        ∫ v : Ed(d), v i * fderiv ℝ (fun y' ↦ f s t y' v) x v := by
    have hterm : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ ∑ s : Fin S, p.m s * speciesStress (f s) t y i j) x
            (EuclideanSpace.single j 1) =
          ∑ s : Fin S, p.m s * ∫ v : Ed(d),
            (v i * v j) * fderiv ℝ (fun y' ↦ f s t y' v) x (EuclideanSpace.single j 1) := by
      intro j
      rw [fderiv_fun_sum fun s _ ↦ (hfd_stress s j).differentiableAt.const_mul (p.m s)]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [fderiv_const_mul (hfd_stress s j).differentiableAt, smul_apply, smul_eq_mul,
        (hfd_stress s j).fderiv, ContinuousLinearMap.integral_apply (hgrad_stress s j)]
      simp only [smul_apply, smul_eq_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    have hint_j : ∀ j : Fin d, Integrable (fun v : Ed(d) ↦
        (v i * v j) * fderiv ℝ (fun y' ↦ f s t y' v) x (EuclideanSpace.single j 1)) := fun j ↦ by
      have h1 := ContinuousLinearMap.integrable_comp
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) (hgrad_stress s j)
      simpa using h1
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hv : ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) = v := by
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v
    calc ∑ j : Fin d, (v i * v j) *
            fderiv ℝ (fun y' ↦ f s t y' v) x (EuclideanSpace.single j 1)
        = v i * ∑ j : Fin d, v j *
            fderiv ℝ (fun y' ↦ f s t y' v) x (EuclideanSpace.single j 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = v i * fderiv ℝ (fun y' ↦ f s t y' v) x v := by
          congr 1
          have hlin := congrArg (fderiv ℝ (fun y' ↦ f s t y' v) x) hv.symm
          rw [map_sum] at hlin
          rw [hlin]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hdt, hdiv_stress, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hint_t : Integrable (fun v : Ed(d) ↦ v i * deriv (fun τ' ↦ f s τ' x v) t) :=
    (hbt s).mono' (L.continuous.mul (Detail.continuous_t_deriv (hf_cd s) t x)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |v i| ≤ (1 + ‖v‖) ^ 2 :=
          ((PiLp.norm_apply_le v i).trans (le_add_of_nonneg_left zero_le_one)).trans
            (le_one_add_norm_sq v)
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
          (hdomt s t (Metric.mem_ball_self (hδt s)) v))
  have hint_x : Integrable (fun v : Ed(d) ↦ v i * fderiv ℝ (fun y' ↦ f s t y' v) x v) :=
    (hbx s).mono'
      (L.continuous.mul ((Detail.continuous_x_fderiv (hf_cd s) t x).clm_apply
        continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |v i| * ‖fderiv ℝ (fun y' ↦ f s t y' v) x v‖ ≤
            (1 + ‖v‖) ^ 2 * ‖fderiv ℝ (fun y' ↦ f s t y' v) x‖ := by
          have ha : |v i| ≤ 1 + ‖v‖ :=
            (PiLp.norm_apply_le v i).trans (le_add_of_nonneg_left zero_le_one)
          have hb1 : ‖fderiv ℝ (fun y' ↦ f s t y' v) x v‖ ≤
              ‖fderiv ℝ (fun y' ↦ f s t y' v) x‖ * (1 + ‖v‖) := by
            refine ((fderiv ℝ (fun y' ↦ f s t y' v) x).le_opNorm v).trans ?_
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
          calc |v i| * ‖fderiv ℝ (fun y' ↦ f s t y' v) x v‖
              ≤ (1 + ‖v‖) * (‖fderiv ℝ (fun y' ↦ f s t y' v) x‖ * (1 + ‖v‖)) :=
                mul_le_mul ha hb1 (norm_nonneg _) (by positivity)
            _ = (1 + ‖v‖) ^ 2 * ‖fderiv ℝ (fun y' ↦ f s t y' v) x‖ := by ring
        exact (h1.trans (mul_le_mul_of_nonneg_right (le_one_add_norm_cube v) (norm_nonneg _))).trans
          (hdomx s x (Metric.mem_ball_self (hδx s)) v))
  rw [← mul_add, ← integral_add hint_t hint_x]
  have hpde : ∀ v : Ed(d),
      v i * deriv (fun τ' ↦ f s τ' x v) t + v i * fderiv ℝ (fun y' ↦ f s t y' v) x v =
        -(p.q s / p.m s) * (v i * fderiv ℝ (fun w ↦ f s t x w) v (E t x)) := fun v ↦ by
    have h1 := hva.vlasov s t x v
    rw [map_smul, smul_eq_mul] at h1
    linear_combination v i * h1
  have hv_int_i : Integrable (fun v : Ed(d) ↦ v i * f s t x v) := by
    simpa [L, mul_comm] using L.integrable_comp (hvf_int s)
  have hvd_int_i : Integrable (fun v : Ed(d) ↦ v i * fderiv ℝ (fun w ↦ f s t x w) v (E t x)) :=
    integrable_of_weight2 L.continuous (Detail.continuous_vel_deriv (hf_cd s) t x (E t x))
      (fun v ↦ ((PiLp.norm_apply_le v i).trans (le_add_of_nonneg_left zero_le_one)).trans
        (le_one_add_norm_sq v))
      (hvderiv s)
  simp_rw [hpde, integral_const_mul,
    integral_coord_mul_fderiv_vel (Detail.diff_v_slice (hf_cd s) t x) (hf_int s) (E t x) i
      hv_int_i hvd_int_i, speciesDensity_apply]
  have hmne : p.m s ≠ 0 := p.m_ne_zero s
  field_simp [hmne]
  ring

/-- **Multi-dimensional local energy balance (pre-Ampère)**:
$\partial_t (\sum_s m_s \mathcal{E}_s) + \nabla_x \cdot (\sum_s m_s \mathcal{F}_s)
- \langle E, \sum_s q_s \rho_s u_s \rangle = 0$. -/
theorem multid_energy_pre {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d))
    (hmom : ∀ s, Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |f s t x v|))
    (hvderiv : ∀ s, Integrable (fun v : Ed(d) ↦
      (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w ↦ f s t x w) v (E t x)|))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + ‖v‖) ^ 2 * |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v,
        (1 + ‖v‖) ^ 3 * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b v) :
    deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesEnergy (f s) τ x) t +
      vecDiv (fun y ↦ ∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y) x -
      ⟪E t x, ∑ s : Fin S, p.q s • speciesMomentum (f s) t x⟫ = 0 := by
  choose δt hδt bt hbt hdomt using hdom_t
  choose δx hδx bx hbx hdomx using hdom_x
  have hfs_cont : ∀ s τ y, Continuous fun v ↦ f s τ y v := fun s τ y ↦
    (hf_cd s).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hE_cont : Continuous (fun v : Ed(d) ↦ ‖v‖ ^ 2 / 2) :=
    (continuous_norm.pow 2).div_const 2
  have hF_cont : Continuous (fun v : Ed(d) ↦ (‖v‖ ^ 2 / 2) • v) := hE_cont.smul continuous_id
  have hE_int : ∀ s, Integrable (fun v ↦ (‖v‖ ^ 2 / 2) * f s t x v) := fun s ↦
    integrable_of_weight3 hE_cont (hfs_cont s t x)
      (fun v ↦ by rw [abs_of_nonneg (by positivity)]; exact norm_sq_half_le_cube v)
      (hmom s)
  have hvf_int : ∀ s, Integrable (fun v ↦ f s t x v • v) := fun s ↦
    integrable_vec_of_weight3 continuous_id (hfs_cont s t x)
      (fun v ↦ ((le_add_of_nonneg_left zero_le_one).trans (le_one_add_norm_sq v)).trans
        (le_one_add_norm_cube v)) (hmom s)
  have hF_int : ∀ s, Integrable (fun v ↦ f s t x v • ((‖v‖ ^ 2 / 2) • v)) := fun s ↦
    integrable_vec_of_weight3 hF_cont (hfs_cont s t x) norm_half_norm_sq_smul_le_cube (hmom s)
  have hdt_s : ∀ s, HasDerivAt (fun τ ↦ speciesEnergy (f s) τ x)
      (∫ v : Ed(d), (‖v‖ ^ 2 / 2) * deriv (fun τ' ↦ f s τ' x v) t) t := fun s ↦ by
    simpa [speciesEnergy_apply] using Detail.hasDerivAt_velIntegral_of_dom hE_cont (hf_cd s)
      (hE_int s) (hδt s) (hbt s) (fun τ hτ v ↦ by
        have h1 : ‖‖v‖ ^ 2 / 2‖ ≤ (1 + ‖v‖) ^ 2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [norm_nonneg v]
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (hdomt s τ hτ v))
  have hdt : deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesEnergy (f s) τ x) t =
      ∑ s : Fin S, p.m s * ∫ v : Ed(d), (‖v‖ ^ 2 / 2) * deriv (fun τ' ↦ f s τ' x v) t :=
    (HasDerivAt.fun_sum fun s _ ↦ (hdt_s s).const_mul (p.m s)).deriv
  have hdom_xF : ∀ s, ∀ y ∈ Metric.ball x (δx s), ∀ v : Ed(d),
      ‖(‖v‖ ^ 2 / 2) • v‖ * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ bx s v := fun s y hy v ↦
    (mul_le_mul_of_nonneg_right (norm_half_norm_sq_smul_le_cube v) (norm_nonneg _)).trans
      (hdomx s y hy v)
  have hF_near : ∀ s : Fin S, ∀ᶠ y in 𝓝 x,
      Integrable (fun v ↦ f s t y v • ((‖v‖ ^ 2 / 2) • v)) := fun s ↦
    Filter.eventually_of_mem (Metric.ball_mem_nhds x (hδx s))
      (Detail.integrable_near_vec_of_dom_x hF_cont (hf_cd s) (hF_int s) (hδx s) (hbx s)
        (hdom_xF s))
  have hflux_eq : ∀ s y, speciesEnergyFlux (f s) t y =
      ∫ v : Ed(d), f s t y v • ((‖v‖ ^ 2 / 2) • v) := fun s y ↦ by
    simp only [speciesEnergyFlux_apply, smul_smul, mul_comm]
  have hdiff_s : ∀ s : Fin S, ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ (speciesEnergyFlux (f s) t y) i) x := fun s i ↦ by
    let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
    have hcoord : (fun y ↦ (speciesEnergyFlux (f s) t y) i) =ᶠ[𝓝 x]
        fun y ↦ ∫ v : Ed(d), ((‖v‖ ^ 2 / 2) * v i) * f s t y v := by
      filter_upwards [hF_near s] with y hy
      rw [hflux_eq]
      simpa [L, mul_comm, smul_eq_mul] using (L.integral_comp_comm hy).symm
    have hint_i : Integrable (fun v ↦ ((‖v‖ ^ 2 / 2) * v i) * f s t x v) := by
      simpa [L, mul_comm, smul_eq_mul] using L.integrable_comp (hF_int s)
    have hφi_cont : Continuous fun v : Ed(d) ↦ (‖v‖ ^ 2 / 2) * v i := hE_cont.mul L.continuous
    exact (Detail.hasFDerivAt_velIntegral_of_dom hφi_cont (hf_cd s) hint_i (hδx s) (hbx s)
      (fun y hy v ↦ by
        have h1 : ‖(‖v‖ ^ 2 / 2) * v i‖ ≤ ‖(‖v‖ ^ 2 / 2) • v‖ := by
          calc ‖(‖v‖ ^ 2 / 2) * v i‖ = ‖((‖v‖ ^ 2 / 2) • v) i‖ := by simp [smul_eq_mul]
            _ ≤ ‖(‖v‖ ^ 2 / 2) • v‖ := PiLp.norm_apply_le _ i
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
          (hdom_xF s y hy v))).differentiableAt.congr_of_eventuallyEq hcoord
  have hdiv_s : ∀ s : Fin S,
      vecDiv (fun y ↦ speciesEnergyFlux (f s) t y) x =
        ∫ v : Ed(d), fderiv ℝ (fun y' ↦ f s t y' v) x ((‖v‖ ^ 2 / 2) • v) := fun s ↦ by
    simp_rw [hflux_eq]
    exact Detail.vecDiv_velIntegral_eq hF_cont (hf_cd s) (hF_int s) (hδx s) (hbx s) (hdom_xF s)
  have hdiv : vecDiv (fun y ↦ ∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y) x =
      ∑ s : Fin S, p.m s *
        ∫ v : Ed(d), (‖v‖ ^ 2 / 2) * fderiv ℝ (fun y' ↦ f s t y' v) x v := by
    rw [vecDiv_apply]
    have hcoord : ∀ i : Fin d,
        fderiv ℝ (fun y ↦ (∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y) i) x
            (EuclideanSpace.single i 1) =
          ∑ s : Fin S, p.m s * fderiv ℝ (fun y ↦ speciesEnergyFlux (f s) t y i) x
            (EuclideanSpace.single i 1) := by
      intro i
      have hfun : (fun y ↦ (∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y) i) =
          fun y ↦ ∑ s : Fin S, p.m s * speciesEnergyFlux (f s) t y i := by
        funext y; simp
      rw [hfun, fderiv_fun_sum fun s _ ↦ (hdiff_s s i).const_mul (p.m s)]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [fderiv_const_mul (hdiff_s s i)]
      rfl
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← vecDiv_apply, hdiv_s s]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [map_smul, smul_eq_mul]
  have hinner : ⟪E t x, ∑ s : Fin S, p.q s • speciesMomentum (f s) t x⟫ =
      ∑ s : Fin S, p.q s * ⟪speciesMomentum (f s) t x, E t x⟫ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by
      rw [real_inner_smul_right, real_inner_comm (E t x) (speciesMomentum (f s) t x)]
  rw [hdt, hdiv, hinner, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hint_t : Integrable (fun v : Ed(d) ↦
      (‖v‖ ^ 2 / 2) * deriv (fun τ' ↦ f s τ' x v) t) :=
    (hbt s).mono' (hE_cont.mul (Detail.continuous_t_deriv (hf_cd s) t x)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := ‖v‖ ^ 2 / 2) (by positivity)]
        have h1 : ‖v‖ ^ 2 / 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
          (hdomt s t (Metric.mem_ball_self (hδt s)) v))
  have hint_x : Integrable (fun v : Ed(d) ↦
      (‖v‖ ^ 2 / 2) * fderiv ℝ (fun y' ↦ f s t y' v) x v) :=
    (hbx s).mono'
      (hE_cont.mul ((Detail.continuous_x_fderiv (hf_cd s) t x).clm_apply
        continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := ‖v‖ ^ 2 / 2) (by positivity),
          ← Real.norm_eq_abs (fderiv ℝ (fun y' ↦ f s t y' v) x v)]
        have h1 : ‖v‖ ^ 2 / 2 * ‖fderiv ℝ (fun y' ↦ f s t y' v) x v‖ ≤
            ‖(‖v‖ ^ 2 / 2) • v‖ * ‖fderiv ℝ (fun y' ↦ f s t y' v) x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg ‖v‖) two_pos.le)]
          calc ‖v‖ ^ 2 / 2 * ‖fderiv ℝ (fun y' ↦ f s t y' v) x v‖
              ≤ ‖v‖ ^ 2 / 2 * (‖fderiv ℝ (fun y' ↦ f s t y' v) x‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left ((fderiv ℝ (fun y' ↦ f s t y' v) x).le_opNorm v)
                  (by positivity)
            _ = (‖v‖ ^ 2 / 2 * ‖v‖) * ‖fderiv ℝ (fun y' ↦ f s t y' v) x‖ := by ring
        exact h1.trans (hdom_xF s x (Metric.mem_ball_self (hδx s)) v))
  rw [← mul_add, ← integral_add hint_t hint_x]
  have hpde : ∀ v : Ed(d),
      (‖v‖ ^ 2 / 2) * deriv (fun τ' ↦ f s τ' x v) t +
        (‖v‖ ^ 2 / 2) * fderiv ℝ (fun y' ↦ f s t y' v) x v =
        -(p.q s / p.m s) * ((‖v‖ ^ 2 / 2) * fderiv ℝ (fun w ↦ f s t x w) v (E t x)) := fun v ↦ by
    have h1 := hva.vlasov s t x v
    rw [map_smul, smul_eq_mul] at h1
    linear_combination (‖v‖ ^ 2 / 2) * h1
  have hing_int : Integrable (fun v : Ed(d) ↦ ⟪v, E t x⟫ * f s t x v) :=
    (hmom s).const_mul ‖E t x‖ |>.mono'
      (((innerSL ℝ (E t x)).continuous.congr fun v ↦ by simp [real_inner_comm]).mul
        (hfs_cont s t x)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hcs : |⟪v, E t x⟫| ≤ ‖v‖ * ‖E t x‖ := abs_real_inner_le_norm v (E t x)
        have h1 : ‖v‖ ≤ (1 + ‖v‖) ^ 3 :=
          ((le_add_of_nonneg_left zero_le_one).trans (le_one_add_norm_sq v)).trans
            (le_one_add_norm_cube v)
        calc |⟪v, E t x⟫| * |f s t x v|
            ≤ (‖v‖ * ‖E t x‖) * |f s t x v| :=
              mul_le_mul_of_nonneg_right hcs (abs_nonneg _)
          _ ≤ ((1 + ‖v‖) ^ 3 * ‖E t x‖) * |f s t x v| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (abs_nonneg _)
          _ = ‖E t x‖ * ((1 + ‖v‖) ^ 3 * |f s t x v|) := by ring)
  have hvd_int : Integrable (fun v : Ed(d) ↦
      (‖v‖ ^ 2 / 2) * fderiv ℝ (fun w ↦ f s t x w) v (E t x)) :=
    integrable_of_weight2 hE_cont (Detail.continuous_vel_deriv (hf_cd s) t x (E t x))
      (fun v ↦ by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [norm_nonneg v]) (hvderiv s)
  simp_rw [hpde, integral_const_mul,
    integral_half_norm_sq_mul_fderiv_vel (Detail.diff_v_slice (hf_cd s) t x) (E t x)
      (hE_int s) hing_int (hvf_int s) hvd_int, speciesMomentum_apply]
  have hmne : p.m s ≠ 0 := p.m_ne_zero s
  field_simp [hmne]
  ring

/-- **Multi-dimensional local mass balance (post-Maxwell substitution)**: identical to
`multid_mass_pre`. -/
theorem multid_mass_post {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d))
    (hmom : ∀ s, Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |f s t x v|))
    (hvderiv : ∀ s, Integrable (fun v : Ed(d) ↦
      (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w ↦ f s t x w) v (E t x)|))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + ‖v‖) ^ 2 * |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v,
        (1 + ‖v‖) ^ 3 * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b v) :
    deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesDensity (f s) τ x) t +
      vecDiv (fun y ↦ ∑ s : Fin S, p.m s • speciesMomentum (f s) t y) x = 0 :=
  multid_mass_pre hva hf_cd t x hmom hvderiv hdom_t hdom_x

/-- **Multi-dimensional local momentum balance (post-Maxwell-stress)** from `multid_momentum_pre`,
Gauss's law, and the curl-free Maxwell stress identity. -/
theorem multid_momentum_post_of_pre {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    {t : ℝ} {x : Ed(d)} (hE_diff : DifferentiableAt ℝ (E t) x) (hcurl : IsCurlFreeAt (E t) x)
    (i : Fin d)
    (hstress_diff : ∀ s j, DifferentiableAt ℝ (fun y ↦ speciesStress (f s) t y i j) x)
    (hT_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ maxwellStressTensor (E t) y i j) x)
    (hpre : deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesMomentum (f s) τ x i) t +
      ∑ j : Fin d, fderiv ℝ (fun y ↦ ∑ s : Fin S, p.m s * speciesStress (f s) t y i j) x
        (EuclideanSpace.single j 1) -
      E t x i * (∑ s : Fin S, p.q s * speciesDensity (f s) t x) = 0) :
    deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesMomentum (f s) τ x i) t +
      ∑ j : Fin d, fderiv ℝ (fun y ↦
        (∑ s : Fin S, p.m s * speciesStress (f s) t y i j) -
          maxwellStressTensor (E t) y i j) x (EuclideanSpace.single j 1) = 0 := by
  have hgauss : (∑ s : Fin S, p.q s * speciesDensity (f s) t x) = vecDiv (E t) x := by
    rw [← nonDimTotalCharge_eq_sum_speciesDensity, ← hva.gauss t x, vecDiv_apply]
  have hmax := neg_field_mul_div_eq_neg_div_maxwellStress_dim hE_diff hcurl i
  have hsub_deriv : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (∑ s : Fin S, p.m s * speciesStress (f s) t y i j) -
          maxwellStressTensor (E t) y i j) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ ∑ s : Fin S, p.m s * speciesStress (f s) t y i j) x
            (EuclideanSpace.single j 1) -
          fderiv ℝ (fun y ↦ maxwellStressTensor (E t) y i j) x (EuclideanSpace.single j 1) := by
    intro j
    have hsum_diff : DifferentiableAt ℝ
        (fun y ↦ ∑ s : Fin S, p.m s * speciesStress (f s) t y i j) x :=
      DifferentiableAt.fun_sum fun s _ ↦ (hstress_diff s j).const_mul (p.m s)
    rw [fderiv_fun_sub hsum_diff (hT_diff j), sub_apply]
  simp_rw [hsub_deriv, Finset.sum_sub_distrib]
  rw [hgauss] at hpre
  linarith

/-- **Multi-dimensional local momentum balance (post-Maxwell-stress)** directly from
`IsNonDimVlasovAmpere`, differentiable curl-free `E`, and velocity decay. -/
theorem multid_momentum_post {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d)) (hE_diff : DifferentiableAt ℝ (E t) x) (hcurl : IsCurlFreeAt (E t) x)
    (hmom : ∀ s, Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |f s t x v|))
    (hvderiv : ∀ s, Integrable (fun v : Ed(d) ↦
      (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w ↦ f s t x w) v (E t x)|))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + ‖v‖) ^ 2 * |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v,
        (1 + ‖v‖) ^ 3 * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b v)
    (i : Fin d) :
    deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesMomentum (f s) τ x i) t +
      ∑ j : Fin d, fderiv ℝ (fun y ↦
        (∑ s : Fin S, p.m s * speciesStress (f s) t y i j) -
          maxwellStressTensor (E t) y i j) x (EuclideanSpace.single j 1) = 0 := by
  have hdom_x0 := hdom_x
  choose δx hδx bx hbx hdomx using hdom_x0
  have hfs_cont : ∀ s τ y, Continuous fun v ↦ f s τ y v := fun s τ y ↦
    (hf_cd s).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  let Li : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
  have hstress_diff : ∀ s j, DifferentiableAt ℝ (fun y ↦ speciesStress (f s) t y i j) x := by
    intro s j
    let Lj : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) j
    have hint_ij : Integrable (fun v : Ed(d) ↦ (v i * v j) * f s t x v) :=
      integrable_of_weight3 (Li.continuous.mul Lj.continuous) (hfs_cont s t x)
        (fun v ↦ mul_coord_le_cube v i j) (hmom s)
    exact (Detail.hasFDerivAt_velIntegral_of_dom (Li.continuous.mul Lj.continuous) (hf_cd s)
      hint_ij (hδx s) (hbx s) (fun y hy v ↦ (mul_le_mul_of_nonneg_right
        (mul_coord_le_cube v i j) (norm_nonneg _)).trans (hdomx s y hy v))).differentiableAt
  have hT_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ maxwellStressTensor (E t) y i j) x := by
    intro j
    have hE_coord : ∀ k : Fin d, DifferentiableAt ℝ (fun y ↦ E t y k) x := fun k ↦
      (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) k : Ed(d) →L[ℝ] ℝ).differentiableAt.comp x hE_diff
    by_cases hij : i = j
    · subst hij
      have heq : (fun y ↦ maxwellStressTensor (E t) y i i) =
          fun y ↦ E t y i * E t y i - (1 / 2 : ℝ) * ∑ k : Fin d, E t y k ^ 2 := by
        funext y
        simp [maxwellStressTensor_apply, EuclideanSpace.real_norm_sq_eq]
      rw [heq]
      exact ((hE_coord i).mul (hE_coord i)).sub
        ((DifferentiableAt.fun_sum fun k _ ↦ (hE_coord k).pow 2).const_mul (1 / 2))
    · have heq : (fun y ↦ maxwellStressTensor (E t) y i j) = fun y ↦ E t y i * E t y j := by
        funext y; simp [maxwellStressTensor_apply, hij]
      rw [heq]
      exact (hE_coord i).mul (hE_coord j)
  exact multid_momentum_post_of_pre hva hE_diff hcurl i hstress_diff hT_diff
    (multid_momentum_pre hva hf_cd t x hmom hvderiv hdom_t hdom_x i)

/-- **Multi-dimensional local energy balance (post-Ampère)** from `multid_energy_pre` and
Ampère's law:
$\partial_t \left(\frac{1}{2}\|E\|^2 + \sum_s m_s \mathcal{E}_s\right)
+ \nabla_x \cdot (\sum_s m_s \mathcal{F}_s) = 0$. -/
theorem multid_energy_post_of_pre {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    {t : ℝ} {x : Ed(d)} (hEt : DifferentiableAt ℝ (fun τ ↦ E τ x) t)
    (hE_kin : DifferentiableAt ℝ (fun τ ↦ ∑ s : Fin S, p.m s * speciesEnergy (f s) τ x) t)
    (hpre : deriv (fun τ ↦ ∑ s : Fin S, p.m s * speciesEnergy (f s) τ x) t +
      vecDiv (fun y ↦ ∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y) x -
      ⟪E t x, ∑ s : Fin S, p.q s • speciesMomentum (f s) t x⟫ = 0) :
    deriv (fun τ ↦ (1 / 2 : ℝ) * ‖E τ x‖ ^ 2 +
        ∑ s : Fin S, p.m s * speciesEnergy (f s) τ x) t +
      vecDiv (fun y ↦ ∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y) x = 0 := by
  have hnorm_deriv : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖E τ x‖ ^ 2)
      ⟪E t x, deriv (fun τ ↦ E τ x) t⟫ t := by
    have heq : (fun τ ↦ (1 / 2 : ℝ) * ‖E τ x‖ ^ 2) = fun τ ↦ (1 / 2 : ℝ) * ⟪E τ x, E τ x⟫ := by
      funext τ; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    refine ((hEt.hasDerivAt.inner ℝ hEt.hasDerivAt).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [real_inner_comm (deriv (fun τ ↦ E τ x) t) (E t x)]
    ring
  have hamp : ⟪E t x, ∑ s : Fin S, p.q s • speciesMomentum (f s) t x⟫ =
      -⟪E t x, deriv (fun τ ↦ E τ x) t⟫ := by
    have h1 := hva.ampere t x
    rw [nonDimTotalCurrent_eq_sum_speciesMomentum] at h1
    have h2 : ∑ s : Fin S, p.q s • speciesMomentum (f s) t x = -deriv (fun τ ↦ E τ x) t :=
      eq_neg_of_add_eq_zero_right h1
    rw [h2, inner_neg_right]
  rw [deriv_fun_add hnorm_deriv.differentiableAt hE_kin, hnorm_deriv.deriv]
  rw [hamp] at hpre
  linarith

/-- **Multi-dimensional local energy balance (post-Ampère)** directly from
`IsNonDimVlasovAmpere`, differentiable `t ↦ E t x`, and velocity decay. -/
theorem multid_energy_post {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d)) (hEt : DifferentiableAt ℝ (fun τ ↦ E τ x) t)
    (hmom : ∀ s, Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |f s t x v|))
    (hvderiv : ∀ s, Integrable (fun v : Ed(d) ↦
      (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w ↦ f s t x w) v (E t x)|))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + ‖v‖) ^ 2 * |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v,
        (1 + ‖v‖) ^ 3 * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b v) :
    deriv (fun τ ↦ (1 / 2 : ℝ) * ‖E τ x‖ ^ 2 +
        ∑ s : Fin S, p.m s * speciesEnergy (f s) τ x) t +
      vecDiv (fun y ↦ ∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y) x = 0 := by
  have hfs_cont : ∀ s τ y, Continuous fun v ↦ f s τ y v := fun s τ y ↦
    (hf_cd s).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hE_cont : Continuous (fun v : Ed(d) ↦ ‖v‖ ^ 2 / 2) :=
    (continuous_norm.pow 2).div_const 2
  have hdt_s : ∀ s, DifferentiableAt ℝ (fun τ ↦ speciesEnergy (f s) τ x) t := fun s ↦ by
    obtain ⟨δ, hδ, b, hb, hdom⟩ := hdom_t s
    have hE_int : Integrable (fun v ↦ (‖v‖ ^ 2 / 2) * f s t x v) :=
      integrable_of_weight3 hE_cont (hfs_cont s t x)
        (fun v ↦ by rw [abs_of_nonneg (by positivity)]; exact norm_sq_half_le_cube v)
        (hmom s)
    exact (Detail.hasDerivAt_velIntegral_of_dom hE_cont (hf_cd s) hE_int hδ hb
      (fun τ hτ v ↦ by
        have h1 : ‖‖v‖ ^ 2 / 2‖ ≤ (1 + ‖v‖) ^ 2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [norm_nonneg v]
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (hdom τ hτ v))).differentiableAt
  exact multid_energy_post_of_pre hva hEt
    (DifferentiableAt.fun_sum fun s _ ↦ (hdt_s s).const_mul (p.m s))
    (multid_energy_pre hva hf_cd t x hmom hvderiv hdom_t hdom_x)

/-- Rectangular spatial box $\prod_i [a_i, b_i] \subseteq \mathbb{R}^d$. -/
def spatialBox {d : ℕ} (a b : Fin d → ℝ) : Set (Ed(d)) :=
  {x : Ed(d) | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)}

/-- Definitional unfolding of `spatialBox`. -/
lemma spatialBox_def {d : ℕ} (a b : Fin d → ℝ) :
    spatialBox a b = {x : Ed(d) | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)} := rfl

/-- Membership characterization for `spatialBox`. -/
@[simp, grind =]
lemma mem_spatialBox_iff {d : ℕ} (a b : Fin d → ℝ) (x : Ed(d)) :
    x ∈ spatialBox a b ↔ ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i) := Iff.rfl

/-- Periodic / zero-net-flux boundary condition on the faces of `spatialBox a b`: matching normal
components on opposite faces `x_i = a_i` and `x_i = b_i`. -/
def PeriodicBoxFlux {d : ℕ} (a b : Fin d → ℝ) (F : Ed(d) → Ed(d)) : Prop :=
  ∀ x ∈ spatialBox a b, ∀ i : Fin d, x i = a i →
    F (x + (b i - a i) • EuclideanSpace.single i 1) i = F x i

/-- Characterization of `PeriodicBoxFlux`. -/
@[simp, grind =]
lemma periodicBoxFlux_iff {d : ℕ} (a b : Fin d → ℝ) (F : Ed(d) → Ed(d)) :
    PeriodicBoxFlux a b F ↔
      ∀ x ∈ spatialBox a b, ∀ i : Fin d, x i = a i →
        F (x + (b i - a i) • EuclideanSpace.single i 1) i = F x i := Iff.rfl

private lemma isCompact_spatialBox {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact (spatialBox a b) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  have himg : spatialBox a b = e '' Set.Icc a b := by
    ext x
    simp only [mem_spatialBox_iff, Set.mem_image, Set.mem_Icc]
    constructor
    · intro hx
      refine ⟨x.ofLp, ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, rfl⟩
    · rintro ⟨u, ⟨ha, hb⟩, rfl⟩ i
      exact ⟨ha i, hb i⟩
  rw [himg]
  exact isCompact_Icc.image e.continuous

/-- **Divergence theorem on a periodic box**: if `F` is `C¹` and has matching normal fluxes on
opposite faces of `spatialBox a b`, then $\int_{\Omega} \nabla_x \cdot F\,dx = 0$. -/
theorem integral_spatialBox_vecDiv_eq_zero {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {F : Ed(d) → Ed(d)} (hF : ContDiff ℝ 1 F) (hbc : PeriodicBoxFlux a b F) :
    ∫ x in spatialBox a b, vecDiv F x = 0 := by
  cases d with
  | zero =>
      simp [vecDiv_apply]
  | succ n =>
      let e : (Fin (n + 1) → ℝ) ≃L[ℝ] Ed(n + 1) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm
      have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) volume volume :=
        PiLp.volume_preserving_ofLp (Fin (n + 1))
      have hemb : MeasurableEmbedding (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).toHomeomorph.measurableEmbedding
      have hpre : (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) ⁻¹' Set.Icc a b = spatialBox a b := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Icc, mem_spatialBox_iff, Pi.le_def]
        exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
      let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i u ↦ F (e u) i
      let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
        fun i u ↦ fderiv ℝ (f i) u
      have hf_cd : ∀ i, ContDiff ℝ 1 (f i) := fun i ↦
        (PiLp.proj (p := 2) (fun _ : Fin (n + 1) ↦ ℝ) i : Ed(n + 1) →L[ℝ] ℝ).contDiff.comp
          (hF.comp e.contDiff)
      have hvec_eq : ∀ u : Fin (n + 1) → ℝ,
          vecDiv F (e u) = ∑ i : Fin (n + 1), f' i u (Pi.single i 1) := fun u ↦ by
        rw [vecDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let Li : Ed(n + 1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin (n + 1) ↦ ℝ) i
        have hcomp : HasFDerivAt (f i)
            ((fderiv ℝ (fun z ↦ F z i) (e u)).comp (e : (Fin (n + 1) → ℝ) →L[ℝ] Ed(n + 1)))
            u :=
          ((Li.differentiableAt.comp (e u)
            (hF.differentiable one_ne_zero (e u))).hasFDerivAt).comp u e.hasFDerivAt
        have hsingle : e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
          ext j
          simp [e, PiLp.single_apply]
        dsimp [f']
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsingle]
      have hset : ∫ x in spatialBox a b, vecDiv F x =
          ∫ u in Set.Icc a b, ∑ i : Fin (n + 1), f' i u (Pi.single i 1) := by
        have h1 := hmp.setIntegral_preimage_emb hemb
          (fun u ↦ ∑ i : Fin (n + 1), f' i u (Pi.single i 1)) (Set.Icc a b)
        rw [hpre] at h1
        rw [← h1]
        refine setIntegral_congr_fun (isCompact_spatialBox a b).measurableSet fun x _ ↦ ?_
        exact hvec_eq x.ofLp
      have hint : IntegrableOn (fun u ↦ ∑ i : Fin (n + 1), f' i u (Pi.single i 1))
          (Set.Icc a b) := by
        refine ContinuousOn.integrableOn_Icc (Continuous.continuousOn ?_)
        have hterm : ∀ i : Fin (n + 1), Continuous fun u ↦ f' i u (Pi.single i 1) := fun i ↦
          ((hf_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
        fun_prop
      rw [hset, integral_divergence_of_hasFDerivAt_off_countable' a b hab f f' ∅ countable_empty
        (fun i ↦ (hf_cd i).continuous.continuousOn)
        (fun u _ i ↦ ((hf_cd i).differentiable one_ne_zero u).hasFDerivAt) hint]
      refine Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.mpr ?_
      refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      let xa : Ed(n + 1) := e (i.insertNth (a i) y)
      let xb : Ed(n + 1) := e (i.insertNth (b i) y)
      have hxa_box : xa ∈ spatialBox a b := by
        intro j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp [xa, e, hab i]
        · intro k
          have hyk := hy
          rw [Set.mem_Icc] at hyk
          simpa [xa, e] using ⟨hyk.1 k, hyk.2 k⟩
      have hxa_i : xa i = a i := by simp [xa, e]
      have hxb_eq : xa + (b i - a i) • EuclideanSpace.single i 1 = xb := by
        ext j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp [xa, xb, e]
        · intro k
          have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
          simp [xa, xb, e, hne]
      have hbc_i := hbc xa hxa_box i hxa_i
      rw [hxb_eq] at hbc_i
      exact hbc_i

private lemma hasDerivAt_setIntegral_spatialBox_zero_of_balance {d : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ℝ → Ed(d) → ℝ} {flux : Ed(d) → Ed(d)} {t : ℝ}
    (hu : ContDiff ℝ 1 (fun q : ℝ × Ed(d) ↦ u q.1 q.2))
    (hflux : ContDiff ℝ 1 flux)
    (hbal : ∀ x ∈ spatialBox a b, deriv (fun τ ↦ u τ x) t + vecDiv flux x = 0)
    (hbc : PeriodicBoxFlux a b flux) :
    HasDerivAt (fun τ ↦ ∫ x in spatialBox a b, u τ x) 0 t := by
  let μB : Measure (Ed(d)) := volume.restrict (spatialBox a b)
  have hK : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ spatialBox a b) :=
    isCompact_Icc.prod (isCompact_spatialBox a b)
  have hdt_eq : ∀ τ x, deriv (fun τ' ↦ u τ' x) τ =
      fderiv ℝ (fun q : ℝ × Ed(d) ↦ u q.1 q.2) (τ, x) (1, 0) := fun τ x ↦ by
    have hd : HasDerivAt (fun τ' ↦ (τ', x)) (1, (0 : Ed(d))) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
    exact ((hu.differentiable one_ne_zero (τ, x)).hasFDerivAt.comp_hasDerivAt τ hd).deriv
  have hdt_cont : Continuous fun q : ℝ × Ed(d) ↦ deriv (fun τ' ↦ u τ' q.2) q.1 := by
    simp_rw [hdt_eq]
    exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ q ∈ Set.Icc (t - 1) (t + 1) ×ˢ spatialBox a b,
      ‖deriv (fun τ' ↦ u τ' q.2) q.1‖ ≤ C :=
    hK.exists_bound_of_continuousOn hdt_cont.continuousOn
  have hC_int : Integrable (fun _ : Ed(d) ↦ C) μB :=
    integrableOn_const (hs := (isCompact_spatialBox a b).measure_lt_top.ne)
  have hF_meas : ∀ τ, AEStronglyMeasurable (fun x ↦ u τ x) μB := fun τ ↦
    (hu.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ u t x) μB :=
    (hu.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_spatialBox a b)
  have hF'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun τ' ↦ u τ' x) t) μB :=
    (hdt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μB)
    (F := u) (F' := fun τ x ↦ deriv (fun τ' ↦ u τ' x) τ)
    (Metric.ball_mem_nhds t one_pos) (Eventually.of_forall hF_meas) hF_int hF'_meas
    ?_ hC_int ?_).2
  · have hzero : ∫ x in spatialBox a b, deriv (fun τ' ↦ u τ' x) t = 0 := by
      rw [setIntegral_congr_fun (isCompact_spatialBox a b).measurableSet fun x hx ↦
        eq_neg_of_add_eq_zero_left (hbal x hx)]
      rw [integral_neg, integral_spatialBox_vecDiv_eq_zero hab hflux hbc, neg_zero]
    rwa [hzero] at hd
  · refine ae_restrict_of_forall_mem (isCompact_spatialBox a b).measurableSet fun x hx τ hτ ↦ ?_
    have hτ' : τ ∈ Set.Icc (t - 1) (t + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
      exact ⟨by linarith, by linarith⟩
    exact hC (τ, x) ⟨hτ', hx⟩
  · refine ae_of_all _ fun x τ _ ↦ ?_
    exact (hu.differentiable one_ne_zero).fun_comp
      (differentiable_id.prodMk (differentiable_const x)) τ |>.hasDerivAt

/-- **Global conservation laws on a periodic box**: given a `C¹` solution `(E, f)` to the
multi-dimensional Vlasov–Ampère system with curl-free `E t` and velocity decay on
`spatialBox a b`, `C¹` macroscopic moments, and periodic normal fluxes on the faces of
`spatialBox a b`, the box integrals of total mass, total momentum, and total energy each have
time derivative `0` at `t`. -/
theorem multid_global_conservation {S d : ℕ} (p : NonDimParams S)
    {E : ℝ → Ed(d) → Ed(d)} {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ}
    (hva : IsNonDimVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) {t : ℝ}
    (hE_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) ↦ E q.1 q.2))
    (hcurl : ∀ x ∈ spatialBox a b, IsCurlFreeAt (E t) x)
    (hmom : ∀ x ∈ spatialBox a b, ∀ s, Integrable (fun v : Ed(d) ↦ (1 + ‖v‖) ^ 3 * |f s t x v|))
    (hvderiv : ∀ x ∈ spatialBox a b, ∀ s, Integrable (fun v : Ed(d) ↦
      (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w ↦ f s t x w) v (E t x)|))
    (hdom_t : ∀ x ∈ spatialBox a b, ∀ s, ∃ δ > (0 : ℝ), ∃ b' : Ed(d) → ℝ, Integrable b' ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + ‖v‖) ^ 2 * |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b' v)
    (hdom_x : ∀ x ∈ spatialBox a b, ∀ s, ∃ δ > (0 : ℝ), ∃ b' : Ed(d) → ℝ, Integrable b' ∧
      ∀ y ∈ Metric.ball x δ, ∀ v,
        (1 + ‖v‖) ^ 3 * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b' v)
    (hrho_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) ↦ ∑ s : Fin S, p.m s * speciesDensity (f s) q.1 q.2))
    (hmom_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) ↦
      ∑ s : Fin S, p.m s • speciesMomentum (f s) q.1 q.2))
    (hEkin_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) ↦
      ∑ s : Fin S, p.m s * speciesEnergy (f s) q.1 q.2))
    (hstress_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun y : Ed(d) ↦
      (WithLp.toLp 2 fun j : Fin d ↦
        (∑ s : Fin S, p.m s * speciesStress (f s) t y i j) -
          maxwellStressTensor (E t) y i j : Ed(d))))
    (hflux_cd : ContDiff ℝ 1 (fun y : Ed(d) ↦
      ∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y))
    (hbc_mom : PeriodicBoxFlux a b (fun y ↦ ∑ s : Fin S, p.m s • speciesMomentum (f s) t y))
    (hbc_stress : ∀ i : Fin d, PeriodicBoxFlux a b (fun y ↦
      (WithLp.toLp 2 fun j : Fin d ↦
        (∑ s : Fin S, p.m s * speciesStress (f s) t y i j) -
          maxwellStressTensor (E t) y i j : Ed(d))))
    (hbc_flux : PeriodicBoxFlux a b (fun y ↦ ∑ s : Fin S, p.m s • speciesEnergyFlux (f s) t y)) :
    HasDerivAt (fun τ ↦ ∫ x in spatialBox a b,
      ∑ s : Fin S, p.m s * speciesDensity (f s) τ x) 0 t ∧
    HasDerivAt (fun τ ↦ ∫ x in spatialBox a b,
      ∑ s : Fin S, p.m s • speciesMomentum (f s) τ x) 0 t ∧
    HasDerivAt (fun τ ↦ ∫ x in spatialBox a b,
      (1 / 2 : ℝ) * ‖E τ x‖ ^ 2 + ∑ s : Fin S, p.m s * speciesEnergy (f s) τ x) 0 t := by
  have hEt : ∀ x : Ed(d), DifferentiableAt ℝ (fun τ ↦ E τ x) t := fun x ↦
    (hE_cd.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const x)) t
  have hEx : ∀ x : Ed(d), DifferentiableAt ℝ (E t) x := fun x ↦
    (hE_cd.differentiable one_ne_zero).comp ((differentiable_const t).prodMk differentiable_id) x
  refine ⟨?_, ?_, ?_⟩
  · exact hasDerivAt_setIntegral_spatialBox_zero_of_balance hab hrho_cd
      (hmom_cd.comp (contDiff_const.prodMk contDiff_id))
      (fun x hx ↦ multid_mass_post hva hf_cd t x (hmom x hx) (hvderiv x hx)
        (hdom_t x hx) (hdom_x x hx))
      hbc_mom
  · let e : (Fin d → ℝ) ≃L[ℝ] Ed(d) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
    have hcoord : ∀ i : Fin d,
        HasDerivAt (fun τ ↦ ∫ x in spatialBox a b,
          (∑ s : Fin S, p.m s • speciesMomentum (f s) τ x) i) 0 t := fun i ↦ by
      let Li : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
      have hi_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) ↦
          (∑ s : Fin S, p.m s • speciesMomentum (f s) q.1 q.2) i) :=
        Li.contDiff.comp hmom_cd
      have hi_bal : ∀ x ∈ spatialBox a b,
          deriv (fun τ ↦ (∑ s : Fin S, p.m s • speciesMomentum (f s) τ x) i) t +
            vecDiv (fun y ↦ (WithLp.toLp 2 fun j : Fin d ↦
              (∑ s : Fin S, p.m s * speciesStress (f s) t y i j) -
                maxwellStressTensor (E t) y i j : Ed(d))) x = 0 := fun x hx ↦ by
        have h1 := multid_momentum_post hva hf_cd t x (hEx x) (hcurl x hx)
          (hmom x hx) (hvderiv x hx) (hdom_t x hx) (hdom_x x hx) i
        simp only [vecDiv_apply] at h1 ⊢
        simpa [PiLp.smul_apply, smul_eq_mul] using h1
      exact hasDerivAt_setIntegral_spatialBox_zero_of_balance hab hi_cd (hstress_cd i) hi_bal
        (hbc_stress i)
    have hvec_coord : ∀ τ i,
        (∫ x in spatialBox a b, ∑ s : Fin S, p.m s • speciesMomentum (f s) τ x) i =
          ∫ x in spatialBox a b, (∑ s : Fin S, p.m s • speciesMomentum (f s) τ x) i := by
      intro τ i
      let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
      have hint : IntegrableOn
          (fun x ↦ ∑ s : Fin S, p.m s • speciesMomentum (f s) τ x) (spatialBox a b) :=
        (hmom_cd.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          (isCompact_spatialBox a b)
      exact (L.integral_comp_comm hint).symm
    have hpi : HasDerivAt
        (fun τ i ↦ (∫ x in spatialBox a b, ∑ s : Fin S, p.m s • speciesMomentum (f s) τ x) i)
        0 t :=
      hasDerivAt_pi.mpr fun i ↦ (hcoord i).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ hvec_coord τ i)
    have hcomp := e.hasFDerivAt.comp_hasDerivAt t hpi
    rw [map_zero] at hcomp
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by ext i; rfl)
  · have hE2_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) ↦ (1 / 2 : ℝ) * ‖E q.1 q.2‖ ^ 2) :=
      contDiff_const.mul (ContDiff.norm_sq ℝ hE_cd)
    exact hasDerivAt_setIntegral_spatialBox_zero_of_balance hab (hE2_cd.add hEkin_cd) hflux_cd
      (fun x hx ↦ multid_energy_post hva hf_cd t x (hEt x) (hmom x hx) (hvderiv x hx)
        (hdom_t x hx) (hdom_x x hx))
      hbc_flux

end MultiDMoments

end

end Papers.arxiv_2609_32206
