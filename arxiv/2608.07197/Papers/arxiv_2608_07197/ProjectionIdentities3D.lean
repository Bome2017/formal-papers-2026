module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.ScalingDefs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multidimensional Maxwellian Moments and Projection Identities

Formalization of the dimensional and dimensionless multidimensional Maxwellian moment formulas
(`lines 200--210` and `\eqref{eq:Maxwellian:adim}`) and the six hydrodynamic projection identities
of the unnumbered Lemma in Section 2.3 (`lines 364--385`) of `arXiv:2608.07197`.

## Main declarations

- `integrable_dimlessMaxwellian`, `integral_dimlessMaxwellian_eq`,
  `integral_sub_mul_dimlessMaxwellian_eq_zero`, `integral_vel_mul_dimlessMaxwellian_eq`,
  `integral_sub_mul_sub_dimlessMaxwellian`.
- `integral_dimMaxwellian_eq`, `integral_vel_mul_dimMaxwellian_eq`,
  `integral_energy_dimMaxwellian_eq`.
- `integral_maxwellianProjMD_eq`, `integral_vel_mul_maxwellianProjMD_eq`,
  `integral_maxwellianProjPerpMD_eq_zero`, `integral_vel_mul_maxwellianProjPerpMD_eq_zero`.
- Six Section 2.3 identities: `maxwellianProjMD_dimlessMaxwellian`,
  `maxwellianProjMD_dt_dimlessMaxwellian`, `maxwellianProjMD_dv_dimlessMaxwellian`,
  `maxwellianProjMD_micro`, `maxwellianProjMD_dt_micro`, `maxwellianProjMD_dv_micro`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Filter Real
open scoped Matrix Topology

/-! ### 1. Multidimensional Gaussian and Maxwellian Moments and Derivatives -/

section MomentsMD

/-- Dimensional Maxwellian expressed as a `M = 1` dimensionless Maxwellian with temperature
`k_B T / m_e`. -/
theorem dimMaxwellian_eq_dimless (d : ℕ) (mE kB n T : ℝ) (u v : Fin d → ℝ) :
    dimMaxwellian d mE kB n T u v = dimlessMaxwellian d 1 ((kB * T) / mE) n u v := by
  simp [dimMaxwellian_apply, dimlessMaxwellian_apply]

private lemma integrable_sub_prod_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    (n : ℝ) (u : Fin d → ℝ) (m : Fin d → ℕ) :
    Integrable (fun v ↦ (∏ k, (v k - M * u k) ^ m k) * dimlessMaxwellian d M T0 n u v)
      volume := by
  rw [show (fun v ↦ (∏ k, (v k - M * u k) ^ m k) * dimlessMaxwellian d M T0 n u v) =
      fun v ↦ n * ∏ k, (v k - M * u k) ^ m k * maxwellian1D 1 (M * u k) T0 (v k) by
    funext v; rw [dimlessMaxwellian_apply, Finset.prod_mul_distrib]; ring, volume_pi]
  exact (Integrable.fintype_prod fun k ↦
    integrable_sub_pow_mul_maxwellian1D 1 (M * u k) hT (m k)).const_mul n

private lemma integral_sub_prod_dimlessMaxwellian {d : ℕ} (M T0 n : ℝ) (u : Fin d → ℝ)
    (m : Fin d → ℕ) :
    (∫ v, (∏ k, (v k - M * u k) ^ m k) * dimlessMaxwellian d M T0 n u v) =
      n * ∏ k, ∫ w : ℝ, (w - M * u k) ^ m k * maxwellian1D 1 (M * u k) T0 w := by
  rw [show (fun v ↦ (∏ k, (v k - M * u k) ^ m k) * dimlessMaxwellian d M T0 n u v) =
      fun v ↦ n * ∏ k, (v k - M * u k) ^ m k * maxwellian1D 1 (M * u k) T0 (v k) by
    funext v; rw [dimlessMaxwellian_apply, Finset.prod_mul_distrib]; ring, integral_const_mul,
    integral_fintype_prod_volume_eq_prod
      (f := fun k w ↦ (w - M * u k) ^ m k * maxwellian1D 1 (M * u k) T0 w)]

private lemma prod_ite2 {d : ℕ} (a b : Fin d) (f : Fin d → ℝ) :
    (∏ k : Fin d, f k ^ ((if k = a then 1 else 0) + (if k = b then 1 else 0))) = f a * f b := by
  simp_rw [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]

/-- Integrability of `v ↦ dimlessMaxwellian d M T0 n u v` on `Fin d → ℝ` for `0 < T0`. -/
theorem integrable_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    (n : ℝ) (u : Fin d → ℝ) :
    Integrable (fun v : Fin d → ℝ ↦ dimlessMaxwellian d M T0 n u v) volume := by
  simpa using integrable_sub_prod_dimlessMaxwellian M hT n u (fun _ ↦ 0)

private lemma integrable_sub_mul_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    (n : ℝ) (u : Fin d → ℝ) (j : Fin d) :
    Integrable (fun v : Fin d → ℝ ↦ (v j - M * u j) * dimlessMaxwellian d M T0 n u v) volume :=
  (integrable_sub_prod_dimlessMaxwellian M hT n u (fun k ↦ if k = j then 1 else 0)).congr
    (Eventually.of_forall fun _ ↦ by dsimp only; simp)

private lemma integrable_sub2_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    (n : ℝ) (u : Fin d → ℝ) (i j : Fin d) :
    Integrable (fun v ↦ (v i - M * u i) * (v j - M * u j) * dimlessMaxwellian d M T0 n u v)
      volume :=
  (integrable_sub_prod_dimlessMaxwellian M hT n u
    (fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0))).congr
    (Eventually.of_forall fun v ↦ by dsimp only; rw [prod_ite2 i j (fun k ↦ v k - M * u k)])

/-- Zeroth moment of `dimlessMaxwellian d M T0 n u` is `n` for `0 < T0`. -/
theorem integral_dimlessMaxwellian_eq {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    (n : ℝ) (u : Fin d → ℝ) : (∫ v : Fin d → ℝ, dimlessMaxwellian d M T0 n u v) = n := by
  simp_rw [dimlessMaxwellian_apply, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (f := fun i w ↦ maxwellian1D 1 (M * u i) T0 w),
    integral_maxwellian1D 1 _ hT, Finset.prod_const_one, mul_one]

/-- Centered first moment of `dimlessMaxwellian d M T0 n u` vanishes identically. -/
theorem integral_sub_mul_dimlessMaxwellian_eq_zero {d : ℕ} (M T0 n : ℝ) (u : Fin d → ℝ)
    (j : Fin d) : (∫ v : Fin d → ℝ, (v j - M * u j) * dimlessMaxwellian d M T0 n u v) = 0 := by
  have h := integral_sub_prod_dimlessMaxwellian M T0 n u (fun k ↦ if k = j then 1 else 0)
  simp_rw [pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  exact h ▸ mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j)
    (by simp only [↓reduceIte, integral_sub_mul_maxwellian1D]))

/-- First velocity moment of `dimlessMaxwellian d M T0 n u` in coordinate `j` is `M * n * u j`. -/
theorem integral_vel_mul_dimlessMaxwellian_eq {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    (n : ℝ) (u : Fin d → ℝ) (j : Fin d) :
    (∫ v : Fin d → ℝ, v j * dimlessMaxwellian d M T0 n u v) = M * n * u j := by
  rw [show (fun v : Fin d → ℝ ↦ v j * dimlessMaxwellian d M T0 n u v) = fun v ↦
      (v j - M * u j) * dimlessMaxwellian d M T0 n u v +
        (M * u j) * dimlessMaxwellian d M T0 n u v by funext v; ring,
    integral_add (integrable_sub_mul_dimlessMaxwellian M hT n u j)
      ((integrable_dimlessMaxwellian M hT n u).const_mul _),
    integral_sub_mul_dimlessMaxwellian_eq_zero, integral_const_mul,
    integral_dimlessMaxwellian_eq M hT]; ring

/-- Centered covariance moment of `dimlessMaxwellian` is `if i = j then n * T0 else 0`. -/
theorem integral_sub_mul_sub_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    (n : ℝ) (u : Fin d → ℝ) (i j : Fin d) :
    (∫ v : Fin d → ℝ, (v i - M * u i) * (v j - M * u j) * dimlessMaxwellian d M T0 n u v) =
      if i = j then n * T0 else 0 := by
  have h := integral_sub_prod_dimlessMaxwellian M T0 n u
    (fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0))
  simp_rw [prod_ite2] at h; rw [h]; split_ifs with hij
  · subst hij; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (∫ w : ℝ, (w - M * u i) ^ (1 + 1) * maxwellian1D 1 (M * u i) T0 w) = T0 := by
      simpa using integral_sub_sq_mul_maxwellian1D 1 (M * u i) hT
    have hr : (∏ k ∈ Finset.univ.erase i, ∫ w : ℝ,
        (w - M * u k) ^ ((if k = i then 1 else 0) + (if k = i then 1 else 0)) *
          maxwellian1D 1 (M * u k) T0 w) = 1 := Finset.prod_eq_one fun k hk ↦ by
      simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, add_zero, pow_zero, one_mul,
        integral_maxwellian1D 1 _ hT]
    simp only [↓reduceIte] at hi ⊢; rw [hi, hr, mul_one, mul_comm]
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp only [↓reduceIte, hij, add_zero, pow_one, integral_sub_mul_maxwellian1D]))

/-- Zeroth moment of dimensional `dimMaxwellian` is `n`. -/
theorem integral_dimMaxwellian_eq {d : ℕ} {mE kB : ℝ} (hmE : 0 < mE) (hkB : 0 < kB)
    (n : ℝ) {T : ℝ} (hT : 0 < T) (u : Fin d → ℝ) :
    (∫ v : Fin d → ℝ, dimMaxwellian d mE kB n T u v) = n := by
  simp_rw [dimMaxwellian_eq_dimless]; exact integral_dimlessMaxwellian_eq 1 (by positivity) n u

/-- First velocity moment of dimensional `dimMaxwellian` in coordinate `j` is `n * u j`. -/
theorem integral_vel_mul_dimMaxwellian_eq {d : ℕ} {mE kB : ℝ} (hmE : 0 < mE) (hkB : 0 < kB)
    (n : ℝ) {T : ℝ} (hT : 0 < T) (u : Fin d → ℝ) (j : Fin d) :
    (∫ v : Fin d → ℝ, v j * dimMaxwellian d mE kB n T u v) = n * u j := by
  simp_rw [dimMaxwellian_eq_dimless]
  rw [integral_vel_mul_dimlessMaxwellian_eq 1 (by positivity) n u j, one_mul]

/-- Kinetic energy density `(m_e / 2) ∫ |v - u|^2 M_e dv = (d / 2) n k_B T` (lines 206--210). -/
theorem integral_energy_dimMaxwellian_eq {d : ℕ} {mE kB : ℝ} (hmE : 0 < mE) (hkB : 0 < kB)
    (n : ℝ) {T : ℝ} (hT : 0 < T) (u : Fin d → ℝ) :
    (mE / 2) * (∫ v : Fin d → ℝ, (∑ j : Fin d, (v j - u j) ^ 2) * dimMaxwellian d mE kB n T u v) =
      (d : ℝ) / 2 * n * kB * T := by
  have ht : 0 < (kB * T) / mE := by positivity
  rw [show (fun v : Fin d → ℝ ↦ (∑ j, (v j - u j) ^ 2) * dimMaxwellian d mE kB n T u v) =
      fun v ↦ ∑ j, (v j - 1 * u j) * (v j - 1 * u j) *
        dimlessMaxwellian d 1 ((kB * T) / mE) n u v by
      funext v; rw [dimMaxwellian_eq_dimless, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring,
    integral_finsetSum _ fun j _ ↦ integrable_sub2_dimlessMaxwellian 1 ht n u j j]
  simp_rw [integral_sub_mul_sub_dimlessMaxwellian 1 ht n u, ite_true, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]; field_simp [hmE.ne']

/-- Element of the collision null-space basis `\eqref{9}` parameterized by `(a, b)`. -/
@[expose] noncomputable def maxwellianBasisComb {d : ℕ} (M T0 n : ℝ) (u : Fin d → ℝ) (a : ℝ)
    (b : Fin d → ℝ) (v : Fin d → ℝ) : ℝ :=
  a * dimlessMaxwellian d M T0 1 u v +
    ∑ k : Fin d, b k * ((v k - M * u k) * dimlessMaxwellian d M T0 n u v)

@[simp] theorem maxwellianBasisComb_apply {d : ℕ} (M T0 n : ℝ) (u : Fin d → ℝ) (a : ℝ)
    (b : Fin d → ℝ) (v : Fin d → ℝ) :
    maxwellianBasisComb M T0 n u a b v = a * dimlessMaxwellian d M T0 1 u v +
      ∑ k : Fin d, b k * ((v k - M * u k) * dimlessMaxwellian d M T0 n u v) := rfl

private lemma linM_mul {d : ℕ} (M T0 n : ℝ) (u : Fin d → ℝ) (a : ℝ) (b : Fin d → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (h0 : Integrable (fun v ↦ φ v * dimlessMaxwellian d M T0 1 u v) volume)
    (h1 : ∀ k, Integrable (fun v ↦ φ v * ((v k - M * u k) * dimlessMaxwellian d M T0 n u v))
      volume) :
    Integrable (fun v ↦ φ v * maxwellianBasisComb M T0 n u a b v) volume ∧
      (∫ v, φ v * maxwellianBasisComb M T0 n u a b v) =
        a * (∫ v, φ v * dimlessMaxwellian d M T0 1 u v) +
          ∑ k, b k * (∫ v, φ v * ((v k - M * u k) * dimlessMaxwellian d M T0 n u v)) := by
  have heq : ∀ v, φ v * maxwellianBasisComb M T0 n u a b v =
      a * (φ v * dimlessMaxwellian d M T0 1 u v) +
        ∑ k, b k * (φ v * ((v k - M * u k) * dimlessMaxwellian d M T0 n u v)) := fun v ↦ by
    simp only [maxwellianBasisComb, mul_add, Finset.mul_sum]; congr 1; · ring
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨((h0.const_mul a).add (integrable_finsetSum _ fun k _ ↦ (h1 k).const_mul (b k))).congr
      (Eventually.of_forall fun v ↦ (heq v).symm), ?_⟩
  rw [show (fun v ↦ φ v * maxwellianBasisComb M T0 n u a b v) = _ from funext heq,
    integral_add (h0.const_mul a) (integrable_finsetSum _ fun k _ ↦ (h1 k).const_mul (b k)),
    integral_const_mul, integral_finsetSum _ fun k _ ↦ (h1 k).const_mul (b k)]
  simp_rw [integral_const_mul]

/-- Integrability and zeroth/first/second moments of `maxwellianBasisComb`. -/
theorem maxwellianBasisComb_moments {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0) (n : ℝ) (u : Fin d → ℝ)
    (a : ℝ) (b : Fin d → ℝ) :
    Integrable (maxwellianBasisComb M T0 n u a b) volume ∧
    (∀ j : Fin d, Integrable (fun v ↦ v j * maxwellianBasisComb M T0 n u a b v) volume) ∧
    (∀ i j : Fin d, Integrable (fun v ↦ v i * v j * maxwellianBasisComb M T0 n u a b v) volume) ∧
    (∫ v, maxwellianBasisComb M T0 n u a b v) = a ∧
    (∀ j : Fin d, (∫ v, (v j - M * u j) * maxwellianBasisComb M T0 n u a b v) = b j * (n * T0)) ∧
    (∀ j : Fin d, (∫ v, v j * maxwellianBasisComb M T0 n u a b v) = b j * (n * T0) + M * u j * a) ∧
    (∀ i j : Fin d, (∫ v, v i * v j * maxwellianBasisComb M T0 n u a b v) =
      (if i = j then a * T0 else 0) + M * u i * (b j * (n * T0)) +
        M * u j * (b i * (n * T0)) + M ^ 2 * u i * u j * a) := by
  have m0 := linM_mul M T0 n u a b (φ := fun _ ↦ 1)
    (by simpa using integrable_dimlessMaxwellian M hT 1 u)
    (fun k ↦ by simpa using integrable_sub_mul_dimlessMaxwellian M hT n u k)
  have hI0 : Integrable (maxwellianBasisComb M T0 n u a b) volume :=
    m0.1.congr (Eventually.of_forall fun _ ↦ one_mul _)
  have hm0 : (∫ v, maxwellianBasisComb M T0 n u a b v) = a := by
    have h := m0.2; simp only [one_mul, integral_dimlessMaxwellian_eq M hT,
      integral_sub_mul_dimlessMaxwellian_eq_zero, mul_zero, Finset.sum_const_zero,
      add_zero, mul_one] at h; exact h
  have mc1 : ∀ j, Integrable (fun v ↦ (v j - M * u j) * maxwellianBasisComb M T0 n u a b v)
      volume ∧ (∫ v, (v j - M * u j) * maxwellianBasisComb M T0 n u a b v) = b j * (n * T0) :=
    fun j ↦ by
      have m := linM_mul M T0 n u a b (φ := fun v ↦ v j - M * u j)
        (integrable_sub_mul_dimlessMaxwellian M hT 1 u j)
        (fun k ↦ (integrable_sub2_dimlessMaxwellian M hT n u j k).congr
          (Eventually.of_forall fun _ ↦ by dsimp only; ring))
      refine ⟨m.1, ?_⟩; rw [m.2, integral_sub_mul_dimlessMaxwellian_eq_zero, mul_zero, zero_add]
      simp_rw [show ∀ k v, (v j - M * u j) * ((v k - M * u k) * dimlessMaxwellian d M T0 n u v) =
          (v j - M * u j) * (v k - M * u k) * dimlessMaxwellian d M T0 n u v from fun _ _ ↦ by
          ring, integral_sub_mul_sub_dimlessMaxwellian M hT]; simp
  have hI1 : ∀ j, Integrable (fun v ↦ v j * maxwellianBasisComb M T0 n u a b v) volume := fun j ↦
    ((mc1 j).1.add (hI0.const_mul (M * u j))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hm1 : ∀ j, (∫ v, v j * maxwellianBasisComb M T0 n u a b v) = b j * (n * T0) + M * u j * a :=
    fun j ↦ by
      rw [show (fun v ↦ v j * maxwellianBasisComb M T0 n u a b v) = fun v ↦
          (v j - M * u j) * maxwellianBasisComb M T0 n u a b v +
            (M * u j) * maxwellianBasisComb M T0 n u a b v by funext v; ring,
        integral_add (mc1 j).1 (hI0.const_mul _), (mc1 j).2, integral_const_mul, hm0]
  have mc2 : ∀ i j,
      Integrable (fun v ↦ (v i - M * u i) * (v j - M * u j) * maxwellianBasisComb M T0 n u a b v)
        volume ∧ (∫ v, (v i - M * u i) * (v j - M * u j) * maxwellianBasisComb M T0 n u a b v) =
        if i = j then a * T0 else 0 := fun i j ↦ by
    have m := linM_mul M T0 n u a b (φ := fun v ↦ (v i - M * u i) * (v j - M * u j))
      (integrable_sub2_dimlessMaxwellian M hT 1 u i j) fun k ↦
        (integrable_sub_prod_dimlessMaxwellian M hT n u fun r ↦
          (if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = k then 1 else 0)).congr
          (Eventually.of_forall fun v ↦ by
            dsimp only; simp_rw [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
              Finset.prod_ite_eq', Finset.mem_univ, ite_true]; ring)
    refine ⟨m.1, ?_⟩; rw [m.2, integral_sub_mul_sub_dimlessMaxwellian M hT]
    have hz : ∀ k, (∫ w, (w i - M * u i) * (w j - M * u j) *
        ((w k - M * u k) * dimlessMaxwellian d M T0 n u w)) = 0 := fun k ↦ by
      let ex : Fin d → ℕ :=
        fun r ↦ (if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = k then 1 else 0)
      rw [show (fun w ↦ (w i - M * u i) * (w j - M * u j) *
            ((w k - M * u k) * dimlessMaxwellian d M T0 n u w)) =
          fun w ↦ (∏ r, (w r - M * u r) ^ ex r) * dimlessMaxwellian d M T0 n u w by
        funext w; simp_rw [ex, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
          Finset.prod_ite_eq', Finset.mem_univ, ite_true]; ring,
        integral_sub_prod_dimlessMaxwellian]
      have hf : ∀ r, ex r = 1 ∨ ex r = 3 →
          (∫ w : ℝ, (w - M * u r) ^ ex r * maxwellian1D 1 (M * u r) T0 w) = 0 := by
        rintro r (h1 | h3) <;> [rw [h1]; rw [h3]]
        · simpa using integral_sub_mul_maxwellian1D 1 (M * u r) T0
        · exact integral_sub_cube_mul_maxwellian1D 1 (M * u r) T0
      refine mul_eq_zero_of_right _ ?_
      by_cases hij : i = j <;> by_cases hik : i = k
      · subst hij hik
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hf i (Or.inr (by simp [ex])))
      · subst hij
        exact Finset.prod_eq_zero (Finset.mem_univ k) (hf k (Or.inl (by simp [ex, Ne.symm hik])))
      · subst hik
        exact Finset.prod_eq_zero (Finset.mem_univ j) (hf j (Or.inl (by simp [ex, Ne.symm hij])))
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (hf i (Or.inl (by simp [ex, hij, hik])))
    simp_rw [hz, mul_zero, Finset.sum_const_zero, add_zero]; split_ifs <;> ring
  refine ⟨hI0, hI1, fun i j ↦ ((((mc2 i j).1.add ((mc1 j).1.const_mul (M * u i))).add
      ((mc1 i).1.const_mul (M * u j))).add (hI0.const_mul (M ^ 2 * u i * u j))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring),
    hm0, fun j ↦ (mc1 j).2, hm1, fun i j ↦ ?_⟩
  have h12 := integral_add (mc2 i j).1 ((mc1 j).1.const_mul (M * u i))
  have h34 := integral_add ((mc1 i).1.const_mul (M * u j)) (hI0.const_mul (M ^ 2 * u i * u j))
  have h14 := integral_add ((mc2 i j).1.add ((mc1 j).1.const_mul (M * u i)))
    (((mc1 i).1.const_mul (M * u j)).add (hI0.const_mul (M ^ 2 * u i * u j)))
  simp only [Pi.add_apply] at h12 h34 h14
  rw [show (fun v ↦ v i * v j * maxwellianBasisComb M T0 n u a b v) = fun v ↦
        ((v i - M * u i) * (v j - M * u j) * maxwellianBasisComb M T0 n u a b v +
          M * u i * ((v j - M * u j) * maxwellianBasisComb M T0 n u a b v)) +
        (M * u j * ((v i - M * u i) * maxwellianBasisComb M T0 n u a b v) +
          (M ^ 2 * u i * u j) * maxwellianBasisComb M T0 n u a b v) by funext v; ring,
    h14, h12, h34, (mc2 i j).2, integral_const_mul, (mc1 j).2, integral_const_mul, (mc1 i).2,
    integral_const_mul, hm0]; ring

private lemma maxwellianProjMD_eq_linM {d : ℕ} (M T : ℝ) {n : ℝ} (hn : n ≠ 0) (u : Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) :
    maxwellianProjMD d M T n u φ =
      maxwellianBasisComb M T n u (∫ w, φ w)
        (fun k ↦ (1 / n) * (1 / T) * ∫ w, (w k - M * u k) * φ w) :=
  funext fun v ↦ by
    simp only [maxwellianProjMD_apply, maxwellianBasisComb, dotProduct, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dimlessMaxwellian_apply, one_mul]
    field_simp [hn]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar linearity of `maxwellianProjMD`. -/
theorem maxwellianProjMD_smul (d : ℕ) (M T n a : ℝ) (u : Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    maxwellianProjMD d M T n u (fun w ↦ a * φ w) v = a * maxwellianProjMD d M T n u φ v := by
  rw [maxwellianProjMD_apply, maxwellianProjMD_apply, integral_const_mul,
    show (fun j : Fin d ↦ ∫ w, (w j - M * u j) * (a * φ w)) =
      fun j ↦ a * ∫ w, (w j - M * u j) * φ w from funext fun j ↦ by
      rw [← integral_const_mul]; congr 1; funext w; ring]
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a,
    ← Finset.mul_sum]; ring

/-- Mass preservation of `maxwellianProjMD`: `∫ v, Π_M φ v = ∫ w, φ w`. -/
theorem integral_maxwellianProjMD_eq {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0) {n : ℝ}
    (hn : n ≠ 0) (u : Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ) :
    (∫ v : Fin d → ℝ, maxwellianProjMD d M T0 n u φ v) = ∫ w : Fin d → ℝ, φ w := by
  rw [maxwellianProjMD_eq_linM M T0 hn, (maxwellianBasisComb_moments M hT n u _ _).2.2.2.1]

/-- Raw momentum preservation of `maxwellianProjMD`: `∫ v, v j * Π_M φ v = ∫ w, w j * φ w`. -/
theorem integral_vel_mul_maxwellianProjMD_eq {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0) {n : ℝ}
    (hn : n ≠ 0) (u : Fin d → ℝ) {φ : (Fin d → ℝ) → ℝ} (hφ0 : Integrable φ volume) (j : Fin d)
    (hφ1 : Integrable (fun w : Fin d → ℝ ↦ w j * φ w) volume) :
    (∫ v : Fin d → ℝ, v j * maxwellianProjMD d M T0 n u φ v) = ∫ w : Fin d → ℝ, w j * φ w := by
  rw [maxwellianProjMD_eq_linM M T0 hn, (maxwellianBasisComb_moments M hT n u _ _).2.2.2.2.2.1 j,
    show (1 / n) * (1 / T0) * (∫ w, (w j - M * u j) * φ w) * (n * T0) =
      ∫ w, (w j - M * u j) * φ w by field_simp [hn, hT.ne'],
    show (fun w ↦ (w j - M * u j) * φ w) = fun w ↦ w j * φ w - (M * u j) * φ w by funext w; ring,
    integral_sub hφ1 (hφ0.const_mul _), integral_const_mul]; ring

/-- Zeroth moment of `maxwellianProjPerpMD` vanishes identically. -/
theorem integral_maxwellianProjPerpMD_eq_zero {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0) {n : ℝ}
    (hn : n ≠ 0) (u : Fin d → ℝ) {φ : (Fin d → ℝ) → ℝ} (hφ0 : Integrable φ volume) :
    (∫ v : Fin d → ℝ, maxwellianProjPerpMD d M T0 n u φ v) = 0 := by
  rw [maxwellianProjPerpMD_def, integral_sub hφ0
      (by rw [maxwellianProjMD_eq_linM M T0 hn]
          exact (maxwellianBasisComb_moments M hT n u _ _).1),
    integral_maxwellianProjMD_eq M hT hn u φ, sub_self]

/-- First moment of `maxwellianProjPerpMD` vanishes in every coordinate. -/
theorem integral_vel_mul_maxwellianProjPerpMD_eq_zero {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    {n : ℝ} (hn : n ≠ 0) (u : Fin d → ℝ) {φ : (Fin d → ℝ) → ℝ}
    (hφ0 : Integrable φ volume) (j : Fin d)
    (hφ1 : Integrable (fun w : Fin d → ℝ ↦ w j * φ w) volume) :
    (∫ v : Fin d → ℝ, v j * maxwellianProjPerpMD d M T0 n u φ v) = 0 := by
  rw [show (fun v ↦ v j * maxwellianProjPerpMD d M T0 n u φ v) =
      fun v ↦ v j * φ v - v j * maxwellianProjMD d M T0 n u φ v by
      funext v; rw [maxwellianProjPerpMD_apply]; ring,
    integral_sub hφ1
      (by rw [maxwellianProjMD_eq_linM M T0 hn]
          exact (maxwellianBasisComb_moments M hT n u _ _).2.1 j),
    integral_vel_mul_maxwellianProjMD_eq M hT hn u hφ0 j hφ1, sub_self]

/-- Vanishing of `maxwellianProjMD` on any function with zero zeroth and first moments. -/
theorem maxwellianProjMD_eq_zero_of_moments_zero {d : ℕ} (M T0 n : ℝ) (u : Fin d → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ0 : Integrable φ volume)
    (hφ1 : ∀ j : Fin d, Integrable (fun w : Fin d → ℝ ↦ w j * φ w) volume)
    (hm0 : (∫ w : Fin d → ℝ, φ w) = 0)
    (hm1 : ∀ j : Fin d, (∫ w : Fin d → ℝ, w j * φ w) = 0) (v : Fin d → ℝ) :
    maxwellianProjMD d M T0 n u φ v = 0 := by
  have hsub : ∀ j : Fin d, (∫ w, (w j - M * u j) * φ w) = 0 := fun j ↦ by
    rw [show (fun w ↦ (w j - M * u j) * φ w) = fun w ↦ w j * φ w - (M * u j) * φ w by
      funext w; ring, integral_sub (hφ1 j) (hφ0.const_mul _), integral_const_mul, hm1 j, hm0]; ring
  rw [maxwellianProjMD_apply, hm0]; simp [dotProduct, hsub]

private lemma dimlessMaxwellian_eq_exp_sum (d : ℕ) (M T0 n : ℝ) (u v : Fin d → ℝ) :
    dimlessMaxwellian d M T0 n u v =
      n * (1 / Real.sqrt (2 * Real.pi * T0)) ^ d *
        Real.exp (-(∑ i : Fin d, (v i - M * u i) ^ 2) / (2 * T0)) := by
  rw [dimlessMaxwellian_apply]
  simp_rw [maxwellian1D_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    one_div, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]; ring

private lemma hasFDerivAt_dimlessMaxwellian_general {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : T0 ≠ 0) {n : E → ℝ} {u v : E → Fin d → ℝ}
    {n' : E →L[ℝ] ℝ} {u' v' : Fin d → E →L[ℝ] ℝ} {z : E} (hn : HasFDerivAt n n' z)
    (hu : ∀ i : Fin d, HasFDerivAt (fun y ↦ u y i) (u' i) z)
    (hv : ∀ i : Fin d, HasFDerivAt (fun y ↦ v y i) (v' i) z) :
    HasFDerivAt (fun y ↦ dimlessMaxwellian d M T0 (n y) (u y) (v y))
      (dimlessMaxwellian d M T0 1 (u z) (v z) • n' + dimlessMaxwellian d M T0 (n z) (u z) (v z) •
        ∑ i : Fin d, (-((v z i - M * u z i) / T0)) • (v' i - M • u' i)) z := by
  let c0 : ℝ := (1 / Real.sqrt (2 * Real.pi * T0)) ^ d
  have hterm : ∀ i : Fin d, HasFDerivAt (fun y ↦ (v y i - M * u y i) ^ 2)
      ((2 * (v z i - M * u z i)) • (v' i - M • u' i)) z := fun i ↦ by
    have hp := (hv i).sub ((hu i).const_mul M)
    have heq : (v z i - M * u z i) • (v' i - M • u' i) + (v z i - M * u z i) • (v' i - M • u' i) =
        (2 * (v z i - M * u z i)) • (v' i - M • u' i) := by
      ext e; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
    simpa only [sq] using heq ▸ hp.fun_mul hp
  have hexp := ((Real.hasDerivAt_exp (-(2 * T0)⁻¹ * ∑ i, (v z i - M * u z i) ^ 2))
    |>.comp_hasFDerivAt z ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul
      (-(2 * T0)⁻¹))).const_mul c0
  rw [show (fun y ↦ dimlessMaxwellian d M T0 (n y) (u y) (v y)) =
      fun y ↦ n y * (c0 * Real.exp (-(2 * T0)⁻¹ * ∑ i, (v y i - M * u y i) ^ 2)) by
      funext y; rw [dimlessMaxwellian_eq_exp_sum, mul_assoc]; congr 3; ring]
  have hm : HasFDerivAt _ _ z := hn.fun_mul hexp
  refine hm.congr_fderiv ?_
  ext e
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply,
    Function.comp_apply, smul_eq_mul, dimlessMaxwellian_eq_exp_sum, one_mul]
  rw [show -(∑ k, (v z k - M * u z k) ^ 2) / (2 * T0) =
      -(2 * T0)⁻¹ * ∑ k, (v z k - M * u z k) ^ 2 by ring,
    show (∑ i, -((v z i - M * u z i) / T0) * (v' i e - M * u' i e)) =
      -(2 * T0)⁻¹ * ∑ i, 2 * (v z i - M * u z i) * (v' i e - M * u' i e) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hT]]
  dsimp only [c0]; ring

/-- Velocity Fréchet derivative of `dimlessMaxwellian d M T0 n u`. -/
theorem hasFDerivAt_dimlessMaxwellian_vel {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : T0 ≠ 0)
    (n : ℝ) (u v : Fin d → ℝ) :
    HasFDerivAt (dimlessMaxwellian d M T0 n u)
      (∑ i : Fin d, (-((v i - M * u i) / T0) * dimlessMaxwellian d M T0 n u v) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) v := by
  convert hasFDerivAt_dimlessMaxwellian_general (u := fun _ ↦ u) (v := fun w ↦ w) M hT
    (hasFDerivAt_const n v) (fun i ↦ hasFDerivAt_const (u i) v)
    (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt (x := v))
    using 1
  ext e; simp only [_root_.add_apply, _root_.sub_apply, _root_.zero_apply, _root_.smul_apply,
    _root_.sum_apply, smul_eq_mul, mul_zero, zero_add, sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Velocity partial derivative `∂_{v_j} M_e` of the dimensionless Maxwellian. -/
theorem velPartial_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : T0 ≠ 0)
    (n : ℝ → (Fin d → ℝ) → ℝ) (u : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (t : ℝ) (x v : Fin d → ℝ) (j : Fin d) :
    velPartial (fun τ y w ↦ dimlessMaxwellian d M T0 (n τ y) (u τ y) w) t x v j =
      -((v j - M * u t x j) / T0) * dimlessMaxwellian d M T0 (n t x) (u t x) v := by
  rw [velPartial_apply, (hasFDerivAt_dimlessMaxwellian_vel M hT (n t x) (u t x) v).fderiv]
  simp [Pi.single_apply]

/-- Parametric Fréchet derivative of `dimlessMaxwellian d M T0 (n y) (u y) v`. -/
theorem hasFDerivAt_dimlessMaxwellian_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : T0 ≠ 0) {n : E → ℝ} {u : E → Fin d → ℝ}
    {n' : E →L[ℝ] ℝ} {u' : Fin d → E →L[ℝ] ℝ} {z : E} (hn : HasFDerivAt n n' z)
    (hu : ∀ i : Fin d, HasFDerivAt (fun y ↦ u y i) (u' i) z) (v : Fin d → ℝ) :
    HasFDerivAt (fun y ↦ dimlessMaxwellian d M T0 (n y) (u y) v)
      (dimlessMaxwellian d M T0 1 (u z) v • n' + dimlessMaxwellian d M T0 (n z) (u z) v •
        ∑ i : Fin d, (M * (v i - M * u z i) / T0) • u' i) z := by
  convert hasFDerivAt_dimlessMaxwellian_general (v := fun _ ↦ v) M hT hn hu
    (fun i ↦ hasFDerivAt_const (v i) z) using 1
  ext e; simp only [_root_.add_apply, _root_.sub_apply, _root_.zero_apply, _root_.smul_apply,
    _root_.sum_apply, smul_eq_mul]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Parametric derivative of `dimlessMaxwellian d M T0 (n τ) (u τ) v` wrt a scalar parameter. -/
theorem hasDerivAt_dimlessMaxwellian_param {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : T0 ≠ 0)
    {n : ℝ → ℝ} {u : ℝ → Fin d → ℝ} {n' : ℝ} {u' : Fin d → ℝ} {s : ℝ}
    (hn : HasDerivAt n n' s) (hu : ∀ i : Fin d, HasDerivAt (fun τ ↦ u τ i) (u' i) s)
    (v : Fin d → ℝ) :
    HasDerivAt (fun τ ↦ dimlessMaxwellian d M T0 (n τ) (u τ) v)
      (maxwellianBasisComb M T0 (n s) (u s) n' (fun i ↦ M * u' i / T0) v) s := by
  convert (hasFDerivAt_dimlessMaxwellian_param M hT hn.hasFDerivAt
    (fun i ↦ (hu i).hasFDerivAt) v).hasDerivAt using 1
  simp only [maxwellianBasisComb, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    _root_.sum_apply, ContinuousLinearMap.toSpanSingleton_apply, Finset.mul_sum]
  congr 1; · ring
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Spatial partial derivative `∂_{x_j} M_e` expressed as a `maxwellianBasisComb`. -/
theorem spatialPartial_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : T0 ≠ 0)
    {n : ℝ → (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → Fin d → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hn : DifferentiableAt ℝ (fun y ↦ n t y) x)
    (hu : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ u t y i) x) (v : Fin d → ℝ) (j : Fin d) :
    spatialPartial (fun τ y ↦ dimlessMaxwellian d M T0 (n τ y) (u τ y) v) t x j =
      maxwellianBasisComb M T0 (n t x) (u t x) (spatialPartial n t x j)
        (fun i ↦ M * spatialPartial (fun τ y ↦ u τ y i) t x j / T0) v := by
  rw [spatialPartial_apply, (hasFDerivAt_dimlessMaxwellian_param M hT hn.hasFDerivAt
    (fun i ↦ (hu i).hasFDerivAt) v).fderiv]
  simp only [maxwellianBasisComb, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    _root_.sum_apply, spatialPartial_apply, Finset.mul_sum]; congr 1; · ring
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end MomentsMD

/-! ### 2. Velocity Integration by Parts and Section 2.3 Projection Identities -/

section ProjectionLemma

/-- Velocity integration by parts: integral of `∂_{v_j} g` over `ℝ^(d+1)` vanishes. -/
theorem integral_velPartial_eq_zero {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_int : Integrable g volume) (j : Fin (d + 1))
    (hd_int : Integrable (fun w : Fin (d + 1) → ℝ ↦ fderiv ℝ g w (Pi.single j 1)) volume) :
    (∫ w : Fin (d + 1) → ℝ, fderiv ℝ g w (Pi.single j 1)) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) j
  have he : MeasurePreserving e.symm volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) j).symm
  have hprod : ∀ {F : (Fin (d + 1) → ℝ) → ℝ}, Integrable F volume →
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦ F (j.insertNth p.1 p.2)) (volume.prod volume) :=
    fun hF ↦ by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  let ins0 : (Fin d → ℝ) → Fin (d + 1) → ℝ := fun y ↦ j.insertNth (0 : ℝ) y
  have hins : ∀ (y : Fin d → ℝ) (r : ℝ),
      HasDerivAt (fun s : ℝ ↦ j.insertNth s y) (Pi.single j (1 : ℝ) : Fin (d + 1) → ℝ) r :=
    fun y r ↦ by
      rw [show (fun s : ℝ ↦ j.insertNth s y) =
          fun s ↦ ins0 y + s • (Pi.single j (1 : ℝ) : Fin (d + 1) → ℝ) from
        funext fun s ↦ by
          ext k; by_cases hki : k = j
          · subst hki; simp [ins0, Fin.insertNth_apply_same]
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hki
            simp [ins0, Fin.insertNth_apply_succAbove]]
      simpa using ((hasDerivAt_id r).smul_const (Pi.single j (1 : ℝ))).const_add (ins0 y)
  have hae : ∀ᵐ y : Fin d → ℝ ∂volume,
      (∫ r : ℝ, fderiv ℝ g (j.insertNth r y) (Pi.single j 1)) = 0 := by
    filter_upwards [(hprod hg_int).prod_left_ae, (hprod hd_int).prod_left_ae] with y hyg hyd
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun r ↦ (hg_diff (j.insertNth r y)).hasFDerivAt.comp_hasDerivAt r (hins y r)) hyd hyg
  rw [← he.integral_comp' (fun w ↦ fderiv ℝ g w (Pi.single j 1)),
    MeasureTheory.Measure.volume_eq_prod]
  change (∫ p : ℝ × (Fin d → ℝ), fderiv ℝ g (j.insertNth p.1 p.2) (Pi.single j 1)
    ∂volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm _ (hprod hd_int), integral_congr_ae hae, integral_zero]

/-- Velocity integration by parts for `∫ w_k ∂_{v_j} g = -δ_{kj} ∫ g`. -/
theorem integral_vel_mul_velPartial_eq {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_int : Integrable g volume) (k j : Fin (d + 1))
    (hkg_int : Integrable (fun w : Fin (d + 1) → ℝ ↦ w k * g w) volume)
    (hkd_int : Integrable (fun w : Fin (d + 1) → ℝ ↦ w k * fderiv ℝ g w (Pi.single j 1)) volume) :
    (∫ w : Fin (d + 1) → ℝ, w k * fderiv ℝ g w (Pi.single j 1)) =
      if k = j then -(∫ w : Fin (d + 1) → ℝ, g w) else 0 := by
  let h : (Fin (d + 1) → ℝ) → ℝ := fun w ↦ w k * g w
  have hfderiv : ∀ w, fderiv ℝ h w (Pi.single j 1) =
      (if k = j then g w else 0) + w k * fderiv ℝ g w (Pi.single j 1) := fun w ↦ by
    have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) k).hasFDerivAt
      (x := w)).fun_mul (hg_diff w).hasFDerivAt
    change HasFDerivAt h _ w at hpr; rw [hpr.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply]; split_ifs <;> ring
  have h1_int : Integrable (fun w : Fin (d + 1) → ℝ ↦ if k = j then g w else 0) volume := by
    by_cases hkj : k = j <;> simp [hkj, hg_int]
  have hzero := integral_velPartial_eq_zero ((differentiable_apply k).mul hg_diff) hkg_int j
    ((h1_int.add hkd_int).congr (Eventually.of_forall fun w ↦ (hfderiv w).symm))
  change (∫ w, fderiv ℝ h w (Pi.single j 1)) = 0 at hzero
  simp_rw [hfderiv] at hzero; rw [integral_add h1_int hkd_int] at hzero
  by_cases hkj : k = j
  · subst hkj; simp only [ite_true] at hzero ⊢; linarith
  · simp only [hkj, ite_false, integral_zero, zero_add] at hzero ⊢; exact hzero

/-- Time-differentiated zeroth and first moments of `gE` vanish under `HasZeroMoments3D`. -/
theorem timeMoment_zero {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} (hg : HasZeroMoments3D gE)
    {t : ℝ} {x : Fin 3 → ℝ} (hT : TimeMomentDiffAt3D gE t x) :
    Integrable (fun w : Fin 3 → ℝ ↦ deriv (fun r ↦ gE r x w) t) volume ∧
    (∀ k : Fin 3, Integrable (fun w : Fin 3 → ℝ ↦ w k * deriv (fun r ↦ gE r x w) t) volume) ∧
    (∫ w : Fin 3 → ℝ, deriv (fun r ↦ gE r x w) t) = 0 ∧
    (∀ k : Fin 3, (∫ w : Fin 3 → ℝ, w k * deriv (fun r ↦ gE r x w) t) = 0) := by
  rcases (timeMomentDiffAt3D_iff gE t x).mp hT with
    ⟨s, b0, b1, hs, hFm, hFi, hFd, hF'm, hb0, b0i, hF1i, hb1, b1i⟩
  have d0 := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFm hFi hF'm hb0 b0i
    (hFd.mono fun _ hw τ hτ ↦ (hw τ hτ).hasDerivAt)
  have d1 := fun k : Fin 3 ↦ hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (hFm.mono fun _ hτ ↦ (continuous_apply k).aestronglyMeasurable.mul hτ)
    (hF1i k) ((continuous_apply k).aestronglyMeasurable.mul hF'm) (hb1 k) (b1i k)
    (hFd.mono fun _ hw τ hτ ↦ (hw τ hτ).hasDerivAt.const_mul _)
  refine ⟨d0.1, fun k ↦ (d1 k).1, d0.2.unique (by
      rw [show (fun τ ↦ ∫ w, gE τ x w) = fun _ ↦ 0 from
        funext fun τ ↦ ((hasZeroMoments3D_iff gE).mp hg).1 τ x]; exact hasDerivAt_const t 0),
    fun k ↦ (d1 k).2.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by
        dsimp only [Pi.mul_apply]
        exact ((hasZeroMoments3D_iff gE).mp hg).2 τ x k))⟩

private lemma maxwellianProjMD_linM {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0) {n : ℝ} (hn : n ≠ 0)
    (u : Fin d → ℝ) (a : ℝ) (b : Fin d → ℝ) (v : Fin d → ℝ) :
    maxwellianProjMD d M T0 n u (maxwellianBasisComb M T0 n u a b) v =
      maxwellianBasisComb M T0 n u a b v := by
  have hm := maxwellianBasisComb_moments M hT n u a b
  rw [maxwellianProjMD_eq_linM M T0 hn, hm.2.2.2.1]; simp_rw [hm.2.2.2.2.1]
  simp only [maxwellianBasisComb]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn, hT.ne']

/-- Identity 1 of Section 2.3 lemma: `Π_M(M_e) = M_e`. -/
theorem maxwellianProjMD_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    {n : ℝ} (hn : n ≠ 0) (u v : Fin d → ℝ) :
    maxwellianProjMD d M T0 n u (dimlessMaxwellian d M T0 n u) v =
      dimlessMaxwellian d M T0 n u v := by
  have h : dimlessMaxwellian d M T0 n u = maxwellianBasisComb M T0 n u n (fun _ ↦ 0) :=
    funext fun w ↦ by simp [maxwellianBasisComb, dimlessMaxwellian_apply]
  rw [h, maxwellianProjMD_linM M hT hn]

/-- Identity 2 of Section 2.3 lemma: `Π_M(∂_t M_e) = ∂_t M_e`. -/
theorem maxwellianProjMD_dt_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    {nE : ℝ → (Fin d → ℝ) → ℝ} {uE : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {t : ℝ} {x : Fin d → ℝ} (hn0 : nE t x ≠ 0)
    (hn_diff : DifferentiableAt ℝ (fun τ ↦ nE τ x) t)
    (hu_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun τ ↦ uE τ x i) t) (v : Fin d → ℝ) :
    maxwellianProjMD d M T0 (nE t x) (uE t x)
      (fun w ↦ deriv (fun τ ↦ dimlessMaxwellian d M T0 (nE τ x) (uE τ x) w) t) v =
      deriv (fun τ ↦ dimlessMaxwellian d M T0 (nE τ x) (uE τ x) v) t := by
  have hdt : (fun w ↦ deriv (fun τ ↦ dimlessMaxwellian d M T0 (nE τ x) (uE τ x) w) t) =
      maxwellianBasisComb M T0 (nE t x) (uE t x) (deriv (fun τ ↦ nE τ x) t)
        (fun i ↦ M * deriv (fun τ ↦ uE τ x i) t / T0) := funext fun w ↦
    (hasDerivAt_dimlessMaxwellian_param M hT.ne' hn_diff.hasDerivAt
      (fun i ↦ (hu_diff i).hasDerivAt) w).deriv
  rw [hdt, maxwellianProjMD_linM M hT hn0, ← congrFun hdt v]

/-- Identity 3 of Section 2.3 lemma: `Π_M(∂_{v_j} M_e) = ∂_{v_j} M_e`. -/
theorem maxwellianProjMD_dv_dimlessMaxwellian {d : ℕ} (M : ℝ) {T0 : ℝ} (hT : 0 < T0)
    {n : ℝ} (hn : n ≠ 0) (u : Fin d → ℝ) (t : ℝ) (x v : Fin d → ℝ) (j : Fin d) :
    maxwellianProjMD d M T0 n u
      (fun w ↦ velPartial (fun _ _ z ↦ dimlessMaxwellian d M T0 n u z) t x w j) v =
      velPartial (fun _ _ z ↦ dimlessMaxwellian d M T0 n u z) t x v j := by
  have hdv : (fun w ↦ velPartial (fun _ _ z ↦ dimlessMaxwellian d M T0 n u z) t x w j) =
      maxwellianBasisComb M T0 n u 0 (fun i ↦ if i = j then -1 / T0 else 0) := funext fun w ↦ by
    rw [velPartial_dimlessMaxwellian M hT.ne' (fun _ _ ↦ n) (fun _ _ ↦ u), maxwellianBasisComb]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, zero_add]; ring
  rw [hdv, maxwellianProjMD_linM M hT hn, ← congrFun hdv v]

/-- Identity 4 of Section 2.3 lemma: `Π_M(g_e) = 0`. -/
theorem maxwellianProjMD_micro {M T0 : ℝ} {nE : ℝ → (Fin 3 → ℝ) → ℝ}
    {uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hg : HasZeroMoments3D gE) {t : ℝ} {x : Fin 3 → ℝ} (hg_int : Integrable (gE t x) volume)
    (hg1_int : ∀ k : Fin 3, Integrable (fun w : Fin 3 → ℝ ↦ w k * gE t x w) volume)
    (v : Fin 3 → ℝ) :
    maxwellianProjMD 3 M T0 (nE t x) (uE t x) (gE t x) v = 0 :=
  maxwellianProjMD_eq_zero_of_moments_zero M T0 (nE t x) (uE t x) hg_int hg1_int
    (((hasZeroMoments3D_iff gE).mp hg).1 t x) (((hasZeroMoments3D_iff gE).mp hg).2 t x) v

/-- Identity 5 of Section 2.3 lemma: `Π_M(∂_t g_e) = 0`. -/
theorem maxwellianProjMD_dt_micro {M T0 : ℝ} {nE : ℝ → (Fin 3 → ℝ) → ℝ}
    {uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hg : HasZeroMoments3D gE) {t : ℝ} {x : Fin 3 → ℝ}
    (hT : TimeMomentDiffAt3D gE t x) (v : Fin 3 → ℝ) :
    maxwellianProjMD 3 M T0 (nE t x) (uE t x) (fun w ↦ deriv (fun τ ↦ gE τ x w) t) v = 0 :=
  let ⟨hi0, hi1, hz0, hz1⟩ := timeMoment_zero hg hT
  maxwellianProjMD_eq_zero_of_moments_zero M T0 (nE t x) (uE t x) hi0 hi1 hz0 hz1 v

/-- Identity 6 of Section 2.3 lemma: `Π_M(∂_{v_j} g_e) = 0`. -/
theorem maxwellianProjMD_dv_micro {M T0 : ℝ} {nE : ℝ → (Fin 3 → ℝ) → ℝ}
    {uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hg : HasZeroMoments3D gE) {t : ℝ} {x : Fin 3 → ℝ}
    (hg_diff : Differentiable ℝ (gE t x)) (hg_int : Integrable (gE t x) volume)
    (hg1_int : ∀ k : Fin 3, Integrable (fun w : Fin 3 → ℝ ↦ w k * gE t x w) volume) (j : Fin 3)
    (hd_int : Integrable (fun w : Fin 3 → ℝ ↦ velPartial gE t x w j) volume)
    (hd1_int : ∀ k : Fin 3, Integrable (fun w : Fin 3 → ℝ ↦ w k * velPartial gE t x w j) volume)
    (v : Fin 3 → ℝ) :
    maxwellianProjMD 3 M T0 (nE t x) (uE t x) (fun w ↦ velPartial gE t x w j) v = 0 := by
  have hm0 : (∫ w : Fin 3 → ℝ, velPartial gE t x w j) = 0 := by
    simp_rw [velPartial_apply]
    exact integral_velPartial_eq_zero hg_diff hg_int j (by simpa [velPartial_apply] using hd_int)
  have hm1 : ∀ k : Fin 3, (∫ w : Fin 3 → ℝ, w k * velPartial gE t x w j) = 0 := fun k ↦ by
    simp_rw [velPartial_apply]
    rw [integral_vel_mul_velPartial_eq hg_diff hg_int k j (hg1_int k)
      (by simpa [velPartial_apply] using hd1_int k),
      ((hasZeroMoments3D_iff gE).mp hg).1 t x, neg_zero, ite_self]
  exact maxwellianProjMD_eq_zero_of_moments_zero M T0 (nE t x) (uE t x) hd_int hd1_int hm0 hm1 v

end ProjectionLemma

end Papers.arxiv_2608_07197
