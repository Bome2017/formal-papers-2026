module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2609_27178.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Classical Christ–Lee Kink Dynamics, Exact Mass Formula, and Two-Subkink Geometry

`(1+1)`-dimensional classical Euler–Lagrange wave equation, central false-vacuum local extrema,
static classical field equations, Bogomol'nyi first integrals, asymptotic vacuum boundary values,
exact classical kink mass integrals and limiting regimes (`ε → ∞` and `ε → 0⁺`), and uniform
matched two-subkink decomposition in the small-deformation regime.

## Main declarations

* Classical wave operator, central false vacuum, static kink equations, and boundary limits:
  `classicalWaveOp`, `classicalWaveOp_def`, `classicalWaveOp_apply`,
  `classicalWaveOp_eq_sub_add_deriv_potential`, `potential_zero_isLocalMin_of_lt`,
  `potential_zero_isLocalMax_of_gt`, `deriv_kinkProfile_pos`, `strictMono_kinkProfile`,
  `deriv_kinkProfile_sq`, `static_eom_kinkProfile`, `classicalWaveOp_kinkProfile`,
  `static_eom_shiftedKink`, `tendsto_kinkProfile_atBot`, `tendsto_kinkProfile_atTop`,
  `tendsto_shiftedKink_atBot`, `tendsto_shiftedKink_atTop`, `deriv_elemKinkProfile_sq`,
  `static_eom_elemKinkProfile`, `classicalWaveOp_elemKinkProfile`,
  `tendsto_elemKinkProfile_atBot`, `tendsto_elemKinkProfile_atTop`.
* Classical kink mass and asymptotic limits: `classicalMass`, `classicalMass_def`,
  `integrable_deriv_kinkProfile_sq`, `integral_shiftedClassicalEnergy_eq`,
  `integral_deriv_kinkProfile_sq_eq_intervalIntegral`, `integral_deriv_kinkProfile_sq`,
  `classicalMass_pos`, `tendsto_classicalMass_atTop`, `tendsto_classicalMass_nhdsGT_zero`.
* Two-subkink geometry as `ε → 0⁺`: `abs_dimlessKink_sub_subkinks_le`,
  `tendstoUniformly_dimlessKink_sub_subkinks`, `tendstoUniformlyOn_dimlessKink_right_subkink`,
  `tendstoUniformlyOn_dimlessKink_left_subkink`, `tendsto_dimlessKink_nhdsGT_zero`,
  `tendsto_subkinkCenter_nhdsGT_zero`, `tendsto_subkinkSep_nhdsGT_zero`,
  `not_tendstoUniformly_dimlessKink_zero`.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`):
  `\label{eq:classical-eom}` (`classicalWaveOp`, `classicalWaveOp_eq_sub_add_deriv_potential`,
  `classicalWaveOp_kinkProfile`, `classicalWaveOp_elemKinkProfile`),
  `\label{eq:central-vacuum-data}` (`potential_zero_isLocalMin_of_lt`,
  `potential_zero_isLocalMax_of_gt`),
  `\label{eq:unshifted-kink}` (`deriv_kinkProfile_sq`, `static_eom_kinkProfile`,
  `tendsto_kinkProfile_atBot`, `tendsto_kinkProfile_atTop`),
  `\label{eq:epsilon-zero-kink}` (`deriv_elemKinkProfile_sq`, `static_eom_elemKinkProfile`,
  `tendsto_elemKinkProfile_atBot`, `tendsto_elemKinkProfile_atTop`),
  `\label{eq:classical-kink-mass}` (`classicalMass`,
  `integrable_deriv_kinkProfile_sq`, `integral_shiftedClassicalEnergy_eq`,
  `integral_deriv_kinkProfile_sq_eq_intervalIntegral`, `integral_deriv_kinkProfile_sq`,
  `tendsto_classicalMass_atTop`, `tendsto_classicalMass_nhdsGT_zero`),
  `\label{eq:shifted-kink}` (`static_eom_shiftedKink`, `tendsto_shiftedKink_atBot`,
  `tendsto_shiftedKink_atTop`),
  `\label{eq:subkink-separation}` (`abs_dimlessKink_sub_subkinks_le`,
  `tendstoUniformly_dimlessKink_sub_subkinks`, `tendstoUniformlyOn_dimlessKink_right_subkink`,
  `tendstoUniformlyOn_dimlessKink_left_subkink`, `tendsto_dimlessKink_nhdsGT_zero`,
  `tendsto_subkinkCenter_nhdsGT_zero`, `tendsto_subkinkSep_nhdsGT_zero`,
  `not_tendstoUniformly_dimlessKink_zero`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Classical Wave Equation, Central False Vacuum, Static Kink EOM, and Boundary Limits -/

/-- Classical `(1+1)`-dimensional Euler–Lagrange wave operator
`∂_t² Φ - ∂_x² Φ + λ / (2 v² (1 + ε²)) Φ (v² - Φ²) (v² - 2 ε² v² - 3 Φ²)`. -/
noncomputable def classicalWaveOp (lam v eps : ℝ) (Φ : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun t ↦ Φ (t, tx.2)) tx.1 -
    iteratedDeriv 2 (fun x ↦ Φ (tx.1, x)) tx.2 +
    lam / (2 * v ^ 2 * (1 + eps ^ 2)) * Φ tx * (v ^ 2 - Φ tx ^ 2) *
      (v ^ 2 - 2 * eps ^ 2 * v ^ 2 - 3 * Φ tx ^ 2)

theorem classicalWaveOp_def (lam v eps : ℝ) (Φ : ℝ × ℝ → ℝ) :
    classicalWaveOp lam v eps Φ = fun tx ↦
      iteratedDeriv 2 (fun t ↦ Φ (t, tx.2)) tx.1 -
        iteratedDeriv 2 (fun x ↦ Φ (tx.1, x)) tx.2 +
        lam / (2 * v ^ 2 * (1 + eps ^ 2)) * Φ tx * (v ^ 2 - Φ tx ^ 2) *
          (v ^ 2 - 2 * eps ^ 2 * v ^ 2 - 3 * Φ tx ^ 2) := by rfl

@[simp] theorem classicalWaveOp_apply (lam v eps : ℝ) (Φ : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) :
    classicalWaveOp lam v eps Φ tx =
      iteratedDeriv 2 (fun t ↦ Φ (t, tx.2)) tx.1 -
        iteratedDeriv 2 (fun x ↦ Φ (tx.1, x)) tx.2 +
        lam / (2 * v ^ 2 * (1 + eps ^ 2)) * Φ tx * (v ^ 2 - Φ tx ^ 2) *
          (v ^ 2 - 2 * eps ^ 2 * v ^ 2 - 3 * Φ tx ^ 2) := by rfl

/-- Variational form `∂_t² Φ - ∂_x² Φ + V'(Φ)` of the `(1+1)`-dimensional wave operator. -/
theorem classicalWaveOp_eq_sub_add_deriv_potential (lam v eps : ℝ) (Φ : ℝ × ℝ → ℝ)
    (tx : ℝ × ℝ) :
    classicalWaveOp lam v eps Φ tx =
      iteratedDeriv 2 (fun t ↦ Φ (t, tx.2)) tx.1 -
        iteratedDeriv 2 (fun x ↦ Φ (tx.1, x)) tx.2 +
        deriv (potential lam v eps) (Φ tx) := by
  rw [classicalWaveOp_apply, deriv_potential]

private lemma potential_sub_zero (lam v eps Φ : ℝ) :
    potential lam v eps Φ - potential lam v eps 0 =
      lam / (4 * v ^ 2 * (1 + eps ^ 2)) * Φ ^ 2 *
        (v ^ 4 * (1 - 2 * eps ^ 2) - v ^ 2 * (2 - eps ^ 2) * Φ ^ 2 + Φ ^ 4) := by
  rw [potential_def, potential_def]; ring

/-- For `0 ≤ eps < 1 / √2` (`0 < lam, v`), `Φ = 0` is a local minimum of `potential lam v eps`
(and for `0 < eps < 1 / √2`, a positive-energy false vacuum by `potential_zero_pos`). -/
theorem potential_zero_isLocalMin_of_lt {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 ≤ eps) (hlt : eps < 1 / Real.sqrt 2) :
    IsLocalMin (potential lam v eps) 0 := by
  have hsq : eps ^ 2 < 1 / 2 := by
    have h := pow_lt_pow_left₀ hlt heps (by norm_num : 2 ≠ 0)
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h
  have h0 : 0 < v ^ 4 * (1 - 2 * eps ^ 2) := mul_pos (by positivity) (by linarith)
  have hcont : Continuous (fun Φ : ℝ ↦
      v ^ 4 * (1 - 2 * eps ^ 2) - v ^ 2 * (2 - eps ^ 2) * Φ ^ 2 + Φ ^ 4) := by fun_prop
  have hev := (hcont.tendsto 0).eventually (Ioi_mem_nhds (by simpa using h0))
  filter_upwards [hev] with Φ (hΦ : 0 < _)
  have hsub := potential_sub_zero lam v eps Φ
  have hnonneg : 0 ≤ lam / (4 * v ^ 2 * (1 + eps ^ 2)) * Φ ^ 2 *
      (v ^ 4 * (1 - 2 * eps ^ 2) - v ^ 2 * (2 - eps ^ 2) * Φ ^ 2 + Φ ^ 4) :=
    mul_nonneg (by positivity) hΦ.le
  linarith

/-- For `1 / √2 < eps` (`0 < lam, v`), `Φ = 0` is a local maximum of `potential lam v eps`. -/
theorem potential_zero_isLocalMax_of_gt {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hgt : 1 / Real.sqrt 2 < eps) :
    IsLocalMax (potential lam v eps) 0 := by
  have hsq : 1 / 2 < eps ^ 2 := by
    have h := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h
  have h0 : v ^ 4 * (1 - 2 * eps ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hcont : Continuous (fun Φ : ℝ ↦
      v ^ 4 * (1 - 2 * eps ^ 2) - v ^ 2 * (2 - eps ^ 2) * Φ ^ 2 + Φ ^ 4) := by fun_prop
  have hev := (hcont.tendsto 0).eventually (Iio_mem_nhds (by simpa using h0))
  filter_upwards [hev] with Φ (hΦ : _ < 0)
  have hsub := potential_sub_zero lam v eps Φ
  have hnonpos : lam / (4 * v ^ 2 * (1 + eps ^ 2)) * Φ ^ 2 *
      (v ^ 4 * (1 - 2 * eps ^ 2) - v ^ 2 * (2 - eps ^ 2) * Φ ^ 2 + Φ ^ 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hΦ.le
  linarith

/-- Strict positivity `0 < χ_ε'(X)` of the dimensionless kink derivative for `0 < eps`. -/
theorem deriv_dimlessKink_pos {eps : ℝ} (heps : 0 < eps) (X : ℝ) :
    0 < deriv (dimlessKink eps) X := by rw [deriv_dimlessKink]; positivity

/-- Strict monotonicity of `dimlessKink eps` for `0 < eps`. -/
theorem strictMono_dimlessKink {eps : ℝ} (heps : 0 < eps) : StrictMono (dimlessKink eps) :=
  strictMono_of_deriv_pos (deriv_dimlessKink_pos heps)

/-- Strict positivity `0 < Φ_K'(x)` of the centered kink derivative for `0 < lam, v, eps`. -/
theorem deriv_kinkProfile_pos {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (x : ℝ) : 0 < deriv (kinkProfile lam v eps) x := by
  rw [deriv_kinkProfile]
  have hm := vacuumMass_pos hlam hv
  have hd := deriv_dimlessKink_pos heps (vacuumMass lam v * x)
  positivity

/-- Strict monotonicity of `kinkProfile lam v eps` for `0 < lam, v, eps`. -/
theorem strictMono_kinkProfile {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps) :
    StrictMono (kinkProfile lam v eps) :=
  strictMono_of_deriv_pos (deriv_kinkProfile_pos hlam hv heps)

/-- Dimensionless Bogomol'nyi identity `χ_ε'(X)² = (χ_ε(X)² + ε²)(1 - χ_ε(X)²)² / (4(1 + ε²))`. -/
theorem deriv_dimlessKink_sq (eps X : ℝ) :
    deriv (dimlessKink eps) X ^ 2 =
      (dimlessKink eps X ^ 2 + eps ^ 2) * (1 - dimlessKink eps X ^ 2) ^ 2 /
        (4 * (1 + eps ^ 2)) := by
  rw [deriv_dimlessKink, one_sub_dimlessKink_sq, dimlessKink_sq]
  have hDpos : 0 < 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 := by positivity
  have h1 : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [div_pow, mul_pow, Real.sq_sqrt hDpos.le]
  have hcs : Real.cosh (X / 2) ^ 2 = 1 + Real.sinh (X / 2) ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq (X / 2)
  field_simp [hDpos.ne']; rw [hcs]; ring

/-- First-order Bogomol'nyi ODE `χ_ε'(X) = (1 - χ_ε(X)²) √(χ_ε(X)² + ε²) / (2 √(1 + ε²))`
for `0 < eps`. -/
theorem deriv_dimlessKink_eq_bogomolny {eps : ℝ} (heps : 0 < eps) (X : ℝ) :
    deriv (dimlessKink eps) X =
      (1 - dimlessKink eps X ^ 2) * Real.sqrt (dimlessKink eps X ^ 2 + eps ^ 2) /
        (2 * Real.sqrt (1 + eps ^ 2)) := by
  have hsub : 0 < 1 - dimlessKink eps X ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one (a := dimlessKink eps X)).mpr (abs_dimlessKink_lt_one _ _)
    linarith
  have hL : 0 ≤ deriv (dimlessKink eps) X := (deriv_dimlessKink_pos heps X).le
  have hR : 0 ≤ (1 - dimlessKink eps X ^ 2) * Real.sqrt (dimlessKink eps X ^ 2 + eps ^ 2) /
      (2 * Real.sqrt (1 + eps ^ 2)) := by positivity
  rw [← sq_eq_sq₀ hL hR, deriv_dimlessKink_sq]
  simp only [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ dimlessKink eps X ^ 2 + eps ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + eps ^ 2)]; ring

/-- Static first integral `(Φ_K'(x))² = 2 V(Φ_K(x))` of the Christ–Lee kink (`0 < lam, v`). -/
theorem deriv_kinkProfile_sq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (eps x : ℝ) :
    deriv (kinkProfile lam v eps) x ^ 2 = 2 * potential lam v eps (kinkProfile lam v eps x) := by
  rw [deriv_kinkProfile, mul_pow, mul_pow, vacuumMass_sq hlam.le, deriv_dimlessKink_sq,
    potential_def, kinkProfile_eq_mul_dimlessKink]
  have : v ≠ 0 := hv.ne'; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

private lemma second_order_eom_of_first_integral {f V : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hV : ContDiff ℝ ⊤ V) (hfirst : ∀ x, deriv f x ^ 2 = 2 * V (f x))
    (hpos : ∀ x, 0 < deriv f x) (x : ℝ) :
    -iteratedDeriv 2 f x + deriv V (f x) = 0 := by
  have hdf : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hd2f : DifferentiableAt ℝ (deriv f) x := by
    rw [← iteratedDeriv_one]
    exact (hf.differentiable_iteratedDeriv 1 (by simp)).differentiableAt
  have hdV : DifferentiableAt ℝ V (f x) := (hV.differentiable (by simp)).differentiableAt
  have hL : HasDerivAt (fun y ↦ deriv f y ^ 2) (2 * deriv (deriv f) x * deriv f x) x := by
    convert hd2f.hasDerivAt.mul hd2f.hasDerivAt using 1
    · ext y; simp only [Pi.mul_apply, sq]
    · ring
  have hR : HasDerivAt (fun y ↦ 2 * V (f y)) (2 * deriv V (f x) * deriv f x) x := by
    change HasDerivAt ((fun z ↦ 2 * V z) ∘ f) _ x
    simpa [mul_assoc] using (hdV.hasDerivAt.const_mul 2).comp x hdf.hasDerivAt
  rw [funext hfirst] at hL
  have h2 := mul_right_cancel₀ (hpos x).ne' (hL.unique hR)
  rw [iteratedDeriv_succ, iteratedDeriv_one]; linarith

/-- Static Euler–Lagrange equation `-Φ_K''(x) + V'(Φ_K(x)) = 0` (`0 < lam, v, eps`). -/
theorem static_eom_kinkProfile {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (x : ℝ) : -iteratedDeriv 2 (kinkProfile lam v eps) x +
      deriv (potential lam v eps) (kinkProfile lam v eps x) = 0 :=
  second_order_eom_of_first_integral (contDiff_kinkProfile lam v eps)
    (contDiff_potential lam v eps) (deriv_kinkProfile_sq hlam hv eps)
    (deriv_kinkProfile_pos hlam hv heps) x

/-- The static finite-`ε` kink field `(t, x) ↦ Φ_K(x)` solves the `(1+1)`-dimensional
Euler–Lagrange wave equation `classicalWaveOp lam v eps Φ tx = 0` (`0 < lam, v, eps`). -/
theorem classicalWaveOp_kinkProfile {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (tx : ℝ × ℝ) :
    classicalWaveOp lam v eps (fun y ↦ kinkProfile lam v eps y.2) tx = 0 := by
  rw [classicalWaveOp_eq_sub_add_deriv_potential]
  have ht : iteratedDeriv 2 (fun _ : ℝ ↦ kinkProfile lam v eps tx.2) tx.1 = 0 := by
    simp [iteratedDeriv_const]
  rw [ht, zero_sub]
  exact static_eom_kinkProfile hlam hv heps tx.2

/-- Static Euler–Lagrange equation `-f''(x) + 𝒱'(f(x)) = 0` for `shiftedKink`
(`0 < lam, v, eps`). -/
theorem static_eom_shiftedKink {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (x : ℝ) : -iteratedDeriv 2 (shiftedKink lam v eps) x +
      deriv (shiftedPotential lam v eps) (shiftedKink lam v eps x) = 0 := by
  have hd1 : deriv (shiftedKink lam v eps) = deriv (kinkProfile lam v eps) := by
    ext y; rw [show shiftedKink lam v eps = fun z ↦ kinkProfile lam v eps z + v from
      funext (shiftedKink_def lam v eps), deriv_add_const]
  have heom := static_eom_kinkProfile hlam hv heps x
  rw [iteratedDeriv_succ, iteratedDeriv_one] at heom ⊢
  rwa [hd1, deriv_shiftedPotential, shiftedKink_def, add_sub_cancel_right]

/-- Right asymptotic limit `lim_{X → +∞} χ_ε(X) = 1` for `0 < eps`. -/
theorem tendsto_dimlessKink_atTop {eps : ℝ} (heps : 0 < eps) :
    Tendsto (dimlessKink eps) atTop (𝓝 1) := by
  have hexp : Tendsto (fun X : ℝ ↦ 1 - 4 * (1 + eps ^ 2) / eps ^ 2 * Real.exp (-X))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
        (4 * (1 + eps ^ 2) / eps ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp tendsto_const_nhds ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with X (hX : 0 ≤ X)
    have hsinh : 0 ≤ Real.sinh (X / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    have hnn : 0 ≤ dimlessKink eps X := by rw [dimlessKink_def]; positivity
    have hlt := (abs_lt.mp (abs_dimlessKink_lt_one eps X)).2
    have h2 := one_sub_dimlessKink_sq_le_exp heps X
    rw [abs_of_nonneg hX] at h2; nlinarith
  · filter_upwards with X using (abs_lt.mp (abs_dimlessKink_lt_one eps X)).2.le

/-- Left asymptotic limit `lim_{X → -∞} χ_ε(X) = -1` for `0 < eps`. -/
theorem tendsto_dimlessKink_atBot {eps : ℝ} (heps : 0 < eps) :
    Tendsto (dimlessKink eps) atBot (𝓝 (-1)) := by
  have h := (tendsto_dimlessKink_atTop heps).neg.comp tendsto_neg_atBot_atTop
  exact h.congr (fun X ↦ by simp [dimlessKink_neg])

/-- Left true-vacuum limit `lim_{x → -∞} Φ_K(x) = -v` (`0 < lam, v, eps`). -/
theorem tendsto_kinkProfile_atBot {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps) :
    Tendsto (kinkProfile lam v eps) atBot (𝓝 (-v)) := by
  have h := ((tendsto_dimlessKink_atBot heps).comp
    (tendsto_id.const_mul_atBot (vacuumMass_pos hlam hv))).const_mul v
  rw [mul_neg_one] at h
  exact h.congr (fun x ↦ (kinkProfile_eq_mul_dimlessKink lam v eps x).symm)

/-- Right true-vacuum limit `lim_{x → +∞} Φ_K(x) = v` (`0 < lam, v, eps`). -/
theorem tendsto_kinkProfile_atTop {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps) :
    Tendsto (kinkProfile lam v eps) atTop (𝓝 v) := by
  have h := ((tendsto_dimlessKink_atTop heps).comp
    (tendsto_id.const_mul_atTop (vacuumMass_pos hlam hv))).const_mul v
  rw [mul_one] at h
  exact h.congr (fun x ↦ (kinkProfile_eq_mul_dimlessKink lam v eps x).symm)

/-- Left shifted-kink boundary limit `lim_{x → -∞} f(x) = 0` (`0 < lam, v, eps`). -/
theorem tendsto_shiftedKink_atBot {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps) :
    Tendsto (shiftedKink lam v eps) atBot (𝓝 0) := by
  have h := (tendsto_kinkProfile_atBot hlam hv heps).add_const v
  rw [neg_add_cancel] at h
  exact h.congr (fun x ↦ (shiftedKink_def lam v eps x).symm)

/-- Right shifted-kink boundary limit `lim_{x → +∞} f(x) = 2 v` (`0 < lam, v, eps`). -/
theorem tendsto_shiftedKink_atTop {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps) :
    Tendsto (shiftedKink lam v eps) atTop (𝓝 (2 * v)) := by
  have h := (tendsto_kinkProfile_atTop hlam hv heps).add_const v
  rw [← two_mul] at h
  exact h.congr (fun x ↦ (shiftedKink_def lam v eps x).symm)

private lemma hasDerivAt_elemDimlessKink (X : ℝ) :
    HasDerivAt elemDimlessKink
      (Real.exp (-X) / (2 * (1 + Real.exp (-X)) * Real.sqrt (1 + Real.exp (-X)))) X := by
  rw [show elemDimlessKink = fun y ↦ 1 / Real.sqrt (1 + Real.exp (-y)) from
    funext elemDimlessKink_def]
  have hexp : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-y)) (-Real.exp (-X)) X := by
    simpa using ((Real.hasDerivAt_exp (-X)).comp X (hasDerivAt_neg X)).const_add 1
  have hpos : 0 < 1 + Real.exp (-X) := by positivity
  convert (hasDerivAt_const X (1 : ℝ)).div (hexp.sqrt hpos.ne')
    (Real.sqrt_pos.mpr hpos).ne' using 1
  have hne : Real.sqrt (1 + Real.exp (-X)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne, hpos.ne']; rw [Real.sq_sqrt hpos.le]; ring

/-- Static first integral `(Φ_{0+}'(x))² = 2 V_{ε=0}(Φ_{0+}(x))` for `elemKinkProfile`
(`0 < lam, v`). -/
theorem deriv_elemKinkProfile_sq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    deriv (elemKinkProfile lam v) x ^ 2 =
      2 * potential lam v 0 (elemKinkProfile lam v x) := by
  have hfn : elemKinkProfile lam v = fun y ↦ v * elemDimlessKink (vacuumMass lam v * y) :=
    funext (elemKinkProfile_eq_mul_elemDimlessKink lam v)
  have hd : deriv (elemKinkProfile lam v) x =
      v * vacuumMass lam v * deriv elemDimlessKink (vacuumMass lam v * x) := by
    rw [hfn, deriv_const_mul_field, deriv_comp_mul_left]; ring
  set X := vacuumMass lam v * x
  have hpos : 0 < 1 + Real.exp (-X) := by positivity
  rw [hd, (hasDerivAt_elemDimlessKink X).deriv, mul_pow, mul_pow, vacuumMass_sq hlam.le,
    potential_def, elemKinkProfile_def, show vacuumMass lam v * x = X from rfl]
  simp only [div_pow, mul_pow, Real.sq_sqrt hpos.le]
  have : v ≠ 0 := hv.ne'; field_simp [hpos.ne']; ring

/-- Static Euler–Lagrange equation `-Φ_{0+}''(x) + V'_{ε=0}(Φ_{0+}(x)) = 0` (`0 < lam, v`). -/
theorem static_eom_elemKinkProfile {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    -iteratedDeriv 2 (elemKinkProfile lam v) x +
      deriv (potential lam v 0) (elemKinkProfile lam v x) = 0 := by
  have hfn : elemKinkProfile lam v = fun y ↦ v * elemDimlessKink (vacuumMass lam v * y) :=
    funext (elemKinkProfile_eq_mul_elemDimlessKink lam v)
  have hcd : ContDiff ℝ ⊤ (elemKinkProfile lam v) := by
    rw [hfn]; exact contDiff_const.mul (contDiff_elemDimlessKink.comp (by fun_prop))
  refine second_order_eom_of_first_integral hcd (contDiff_potential lam v 0)
    (deriv_elemKinkProfile_sq hlam hv) (fun y ↦ ?_) x
  rw [hfn, deriv_const_mul_field, deriv_comp_mul_left,
    (hasDerivAt_elemDimlessKink (vacuumMass lam v * y)).deriv]
  have hm := vacuumMass_pos hlam hv; positivity

/-- The static `ε = 0` elementary kink field `(t, x) ↦ Φ_{0+}(x)` solves the `(1+1)`-dimensional
Euler–Lagrange wave equation at `eps = 0` (`0 < lam, v`). -/
theorem classicalWaveOp_elemKinkProfile {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (tx : ℝ × ℝ) :
    classicalWaveOp lam v 0 (fun y ↦ elemKinkProfile lam v y.2) tx = 0 := by
  rw [classicalWaveOp_eq_sub_add_deriv_potential]
  have ht : iteratedDeriv 2 (fun _ : ℝ ↦ elemKinkProfile lam v tx.2) tx.1 = 0 := by
    simp [iteratedDeriv_const]
  rw [ht, zero_sub]
  exact static_eom_elemKinkProfile hlam hv tx.2

/-- Left boundary limit `lim_{x → -∞} Φ_{0+}(x) = 0` of `elemKinkProfile` (`0 < lam, v`). -/
theorem tendsto_elemKinkProfile_atBot {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (elemKinkProfile lam v) atBot (𝓝 0) := by
  have hX : Tendsto (fun x ↦ -(vacuumMass lam v * x)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot (vacuumMass_pos hlam hv))
  have hden : Tendsto (fun x ↦ Real.sqrt (1 + Real.exp (-(vacuumMass lam v * x)))) atBot atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp hX))
  exact (tendsto_const_nhds.div_atTop (a := v) hden).congr
    (fun x ↦ (elemKinkProfile_def lam v x).symm)

/-- Right boundary limit `lim_{x → +∞} Φ_{0+}(x) = v` of `elemKinkProfile` (`0 < lam, v`). -/
theorem tendsto_elemKinkProfile_atTop {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (elemKinkProfile lam v) atTop (𝓝 v) := by
  have hX : Tendsto (fun x ↦ -(vacuumMass lam v * x)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (vacuumMass_pos hlam hv))
  have hden :
      Tendsto (fun x ↦ Real.sqrt (1 + Real.exp (-(vacuumMass lam v * x)))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp hX)).sqrt
  have h := (tendsto_const_nhds (x := v)).div hden one_ne_zero
  rw [div_one] at h
  exact h.congr (fun x ↦ by rw [Pi.div_apply, elemKinkProfile_def])

/-! ### 2. Exact Classical Kink Mass, Closed Form, and Asymptotic Regimes -/

/-- Closed-form classical Christ–Lee kink mass
`M_cl = m³ / (16 λ) * (2 - ε² + ε² (ε² + 4) / √(1 + ε²) * arsinh(1 / ε))`. -/
noncomputable def classicalMass (lam v eps : ℝ) : ℝ :=
  vacuumMass lam v ^ 3 / (16 * lam) *
    (2 - eps ^ 2 + eps ^ 2 * (eps ^ 2 + 4) / Real.sqrt (1 + eps ^ 2) * Real.arsinh (1 / eps))
theorem classicalMass_def (lam v eps : ℝ) : classicalMass lam v eps =
    vacuumMass lam v ^ 3 / (16 * lam) *
      (2 - eps ^ 2 + eps ^ 2 * (eps ^ 2 + 4) / Real.sqrt (1 + eps ^ 2) *
        Real.arsinh (1 / eps)) := by rfl

private noncomputable def massAntideriv (eps s : ℝ) : ℝ :=
  ((4 - eps ^ 2) * s - 2 * s ^ 3) * Real.sqrt (s ^ 2 + eps ^ 2) / 8 +
    eps ^ 2 * (eps ^ 2 + 4) / 8 * Real.arsinh (s / eps)

private lemma massAntideriv_zero (eps : ℝ) : massAntideriv eps 0 = 0 := by simp [massAntideriv]

private lemma massAntideriv_neg (eps s : ℝ) : massAntideriv eps (-s) = -massAntideriv eps s := by
  simp only [massAntideriv, neg_sq, neg_div, Real.arsinh_neg]; ring

private lemma hasDerivAt_massAntideriv {eps : ℝ} (heps : 0 < eps) (s : ℝ) :
    HasDerivAt (massAntideriv eps) ((1 - s ^ 2) * Real.sqrt (s ^ 2 + eps ^ 2)) s := by
  unfold massAntideriv
  have hSpos : 0 < s ^ 2 + eps ^ 2 := by positivity
  have hu : HasDerivAt (fun y : ℝ ↦ (4 - eps ^ 2) * y - 2 * y ^ 3)
      (4 - eps ^ 2 - 6 * s ^ 2) s := by
    convert ((hasDerivAt_pow 1 s).const_mul (4 - eps ^ 2)).sub
      ((hasDerivAt_pow 3 s).const_mul 2) using 1
    · ext y; simp only [Pi.sub_apply, pow_one]
    · norm_num; ring
  have hw : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + eps ^ 2))
      (2 * s / (2 * Real.sqrt (s ^ 2 + eps ^ 2))) s :=
    ((by simpa using (hasDerivAt_pow 2 s).add_const (eps ^ 2) :
      HasDerivAt (fun y : ℝ ↦ y ^ 2 + eps ^ 2) (2 * s) s)).sqrt hSpos.ne'
  have hars : HasDerivAt (fun y : ℝ ↦ Real.arsinh (y / eps))
      ((Real.sqrt (1 + (s / eps) ^ 2))⁻¹ * (1 / eps)) s := by
    change HasDerivAt (Real.arsinh ∘ fun y : ℝ ↦ y / eps) _ s
    exact (Real.hasDerivAt_arsinh (s / eps)).comp s
      (by simpa using (hasDerivAt_id s).div_const eps)
  convert ((hu.mul hw).div_const 8).add (hars.const_mul (eps ^ 2 * (eps ^ 2 + 4) / 8)) using 1
  have hscale : Real.sqrt (1 + (s / eps) ^ 2) * eps = Real.sqrt (s ^ 2 + eps ^ 2) := by
    calc Real.sqrt (1 + (s / eps) ^ 2) * eps
        = Real.sqrt (1 + (s / eps) ^ 2) * Real.sqrt (eps ^ 2) := by rw [Real.sqrt_sq heps.le]
      _ = Real.sqrt ((1 + (s / eps) ^ 2) * eps ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (s ^ 2 + eps ^ 2) := by congr 1; field_simp [heps.ne']; ring
  have hinv_scale :
      (Real.sqrt (1 + (s / eps) ^ 2))⁻¹ * (1 / eps) = (Real.sqrt (s ^ 2 + eps ^ 2))⁻¹ := by
    rw [one_div, ← mul_inv, hscale]
  rw [hinv_scale]
  have hSne : Real.sqrt (s ^ 2 + eps ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hSpos).ne'
  field_simp [hSne]; rw [Real.sq_sqrt hSpos.le]; ring

private lemma intervalIntegral_massIntegrand {eps : ℝ} (heps : 0 < eps) :
    (∫ s in (0 : ℝ)..1, (1 - s ^ 2) * Real.sqrt (s ^ 2 + eps ^ 2)) = massAntideriv eps 1 := by
  have hcont : Continuous (fun s : ℝ ↦ (1 - s ^ 2) * Real.sqrt (s ^ 2 + eps ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_massAntideriv heps s) (hcont.intervalIntegrable 0 1),
    massAntideriv_zero, sub_zero]

private noncomputable def kinkMassPrim (lam v eps x : ℝ) : ℝ :=
  vacuumMass lam v * v ^ 2 / (2 * Real.sqrt (1 + eps ^ 2)) *
    massAntideriv eps (dimlessKink eps (vacuumMass lam v * x))

private lemma hasDerivAt_kinkMassPrim (lam v : ℝ) {eps : ℝ} (heps : 0 < eps) (x : ℝ) :
    HasDerivAt (kinkMassPrim lam v eps) (deriv (kinkProfile lam v eps) x ^ 2) x := by
  unfold kinkMassPrim
  set m := vacuumMass lam v
  set χ := dimlessKink eps (m * x)
  have hdχ : HasDerivAt (dimlessKink eps) (deriv (dimlessKink eps) (m * x)) (m * x) :=
    ((contDiff_dimlessKink eps).differentiable (by simp)).differentiableAt.hasDerivAt
  have hχ :
      HasDerivAt (fun y ↦ dimlessKink eps (m * y)) (deriv (dimlessKink eps) (m * x) * m) x := by
    change HasDerivAt (dimlessKink eps ∘ fun y ↦ m * y) _ x
    exact hdχ.comp x (by simpa using (hasDerivAt_id x).const_mul m)
  have hcomp : HasDerivAt (fun y ↦ massAntideriv eps (dimlessKink eps (m * y)))
      (((1 - χ ^ 2) * Real.sqrt (χ ^ 2 + eps ^ 2)) * (deriv (dimlessKink eps) (m * x) * m)) x := by
    change HasDerivAt (massAntideriv eps ∘ fun y ↦ dimlessKink eps (m * y)) _ x
    exact (hasDerivAt_massAntideriv heps χ).comp x hχ
  convert hcomp.const_mul (m * v ^ 2 / (2 * Real.sqrt (1 + eps ^ 2))) using 1
  have hbog := deriv_dimlessKink_eq_bogomolny heps (m * x)
  have h1 : Real.sqrt (1 + eps ^ 2) ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)] at hbog
  rw [deriv_kinkProfile]
  have hd : deriv (dimlessKink eps) (m * x) * ((1 - χ ^ 2) * Real.sqrt (χ ^ 2 + eps ^ 2)) =
      2 * Real.sqrt (1 + eps ^ 2) * deriv (dimlessKink eps) (m * x) ^ 2 := by
    dsimp only [χ]; linear_combination -deriv (dimlessKink eps) (m * x) * hbog
  have hlin : m * v ^ 2 / (2 * Real.sqrt (1 + eps ^ 2)) *
      ((1 - χ ^ 2) * Real.sqrt (χ ^ 2 + eps ^ 2) * (deriv (dimlessKink eps) (m * x) * m)) =
      m * v ^ 2 / (2 * Real.sqrt (1 + eps ^ 2)) *
        (m * (deriv (dimlessKink eps) (m * x) *
          ((1 - χ ^ 2) * Real.sqrt (χ ^ 2 + eps ^ 2)))) := by
    ring
  rw [hlin, hd]; dsimp only [m]; field_simp [h1]

private lemma tendsto_kinkMassPrim_atTop {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) :
    Tendsto (kinkMassPrim lam v eps) atTop
      (𝓝 (vacuumMass lam v * v ^ 2 / (2 * Real.sqrt (1 + eps ^ 2)) * massAntideriv eps 1)) := by
  have hcont : Continuous (massAntideriv eps) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_massAntideriv heps s).continuousAt
  exact (((hcont.tendsto 1).comp ((tendsto_dimlessKink_atTop heps).comp
    (tendsto_id.const_mul_atTop (vacuumMass_pos hlam hv)))).const_mul _)

private lemma tendsto_kinkMassPrim_atBot {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) :
    Tendsto (kinkMassPrim lam v eps) atBot
      (𝓝 (-(vacuumMass lam v * v ^ 2 / (2 * Real.sqrt (1 + eps ^ 2)) * massAntideriv eps 1))) := by
  have h : kinkMassPrim lam v eps = fun x ↦ -kinkMassPrim lam v eps (-x) := by
    ext x; simp only [kinkMassPrim, mul_neg, dimlessKink_neg, massAntideriv_neg, neg_neg]
  rw [h]; exact (tendsto_kinkMassPrim_atTop hlam hv heps).neg.comp tendsto_neg_atBot_atTop

/-- Integrability of `(Φ_K'(x))²` over `ℝ` (`0 < lam, v, eps`). -/
theorem integrable_deriv_kinkProfile_sq {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) : Integrable (fun x ↦ deriv (kinkProfile lam v eps) x ^ 2) := by
  have hIoi : IntegrableOn (fun x ↦ deriv (kinkProfile lam v eps) x ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_kinkMassPrim lam v heps x)
      (fun x _ ↦ sq_nonneg _) (tendsto_kinkMassPrim_atTop hlam hv heps)
  have heven : ∀ x, deriv (kinkProfile lam v eps) (-x) ^ 2 = deriv (kinkProfile lam v eps) x ^ 2 :=
    fun x ↦ by rw [deriv_kinkProfile_sq hlam hv eps (-x), deriv_kinkProfile_sq hlam hv eps x,
      kinkProfile_neg, potential_neg]
  have hIic : IntegrableOn (fun x ↦ deriv (kinkProfile lam v eps) x ^ 2) (Iic 0) := by
    have hneg : IntegrableOn (fun x ↦ deriv (kinkProfile lam v eps) (-x) ^ 2) (Iio 0) := by
      have := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
      simpa only [neg_preimage, neg_Ioi, neg_zero, Function.comp_def] using this
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact hneg.congr_fun (fun x _ ↦ heven x) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi

/-- Equivalence between the shifted-field classical kink energy integral and `∫ (Φ_K')² dx`
(`0 < lam, v`). -/
theorem integral_shiftedClassicalEnergy_eq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (eps : ℝ) :
    (∫ x : ℝ, (1 / 2 * deriv (shiftedKink lam v eps) x ^ 2 +
      vacuumMass lam v ^ 2 / 2 * shiftedKink lam v eps x ^ 2 +
      vacC3 lam v eps * shiftedKink lam v eps x ^ 3 +
      vacC4 lam eps * shiftedKink lam v eps x ^ 4 +
      vacC5 lam v eps * shiftedKink lam v eps x ^ 5 +
      vacC6 lam v eps * shiftedKink lam v eps x ^ 6)) =
      ∫ x : ℝ, deriv (kinkProfile lam v eps) x ^ 2 := by
  congr 1; ext x
  have hd : deriv (shiftedKink lam v eps) x = deriv (kinkProfile lam v eps) x := by
    rw [show shiftedKink lam v eps = fun z ↦ kinkProfile lam v eps z + v from
      funext (shiftedKink_def lam v eps), deriv_add_const]
  have hV := shiftedPotential_eq_poly hlam hv eps (shiftedKink lam v eps x)
  rw [shiftedPotential_def, show shiftedKink lam v eps x - v = kinkProfile lam v eps x by
    rw [shiftedKink_def]; ring] at hV
  have hfirst := deriv_kinkProfile_sq hlam hv eps x
  rw [hd]; linarith

/-- Reduction of `∫ (Φ_K'(x))² dx` to the dimensionless `s`-integral on `[0, 1]`
(`0 < lam, v, eps`). -/
theorem integral_deriv_kinkProfile_sq_eq_intervalIntegral {lam v eps : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (heps : 0 < eps) :
    (∫ x : ℝ, deriv (kinkProfile lam v eps) x ^ 2) =
      vacuumMass lam v ^ 3 / (2 * lam * Real.sqrt (1 + eps ^ 2)) *
        ∫ s in (0 : ℝ)..1, (1 - s ^ 2) * Real.sqrt (s ^ 2 + eps ^ 2) := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_kinkMassPrim lam v heps)
    (integrable_deriv_kinkProfile_sq hlam hv heps) (tendsto_kinkMassPrim_atBot hlam hv heps)
    (tendsto_kinkMassPrim_atTop hlam hv heps), intervalIntegral_massIntegrand heps,
    show vacuumMass lam v ^ 3 = vacuumMass lam v * vacuumMass lam v ^ 2 by ring,
    vacuumMass_sq hlam.le]
  have hlam_ne : lam ≠ 0 := hlam.ne'; have h1 : Real.sqrt (1 + eps ^ 2) ≠ 0 := by positivity
  field_simp [hlam_ne, h1]; ring

/-- Exact closed-form evaluation `∫ (Φ_K'(x))² dx = classicalMass lam v eps`
(`0 < lam, v, eps`). -/
theorem integral_deriv_kinkProfile_sq {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) :
    (∫ x : ℝ, deriv (kinkProfile lam v eps) x ^ 2) = classicalMass lam v eps := by
  rw [integral_deriv_kinkProfile_sq_eq_intervalIntegral hlam hv heps,
    intervalIntegral_massIntegrand heps, classicalMass_def]
  dsimp only [massAntideriv]
  have hlam_ne : lam ≠ 0 := hlam.ne'; have h1 : Real.sqrt (1 + eps ^ 2) ≠ 0 := by positivity
  field_simp [hlam_ne, h1]; ring

/-- Strict positivity `0 < classicalMass lam v eps` for `0 < lam, v, eps`. -/
theorem classicalMass_pos {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps) :
    0 < classicalMass lam v eps := by
  rw [← integral_deriv_kinkProfile_sq hlam hv heps,
    integral_deriv_kinkProfile_sq_eq_intervalIntegral hlam hv heps]
  have hm := vacuumMass_pos hlam hv
  have hint : 0 < ∫ s in (0 : ℝ)..1, (1 - s ^ 2) * Real.sqrt (s ^ 2 + eps ^ 2) := by
    have hcont : Continuous (fun s : ℝ ↦ (1 - s ^ 2) * Real.sqrt (s ^ 2 + eps ^ 2)) := by fun_prop
    refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn (fun s hs ↦ ?_)
      ⟨1 / 2, by norm_num, by positivity⟩
    exact mul_nonneg (by nlinarith [hs.1, hs.2]) (Real.sqrt_nonneg _)
  positivity

/-- Large-deformation `φ⁴` limit `lim_{ε → +∞} M_cl = m³ / (3 λ)` (`0 < lam, v`). -/
theorem tendsto_classicalMass_atTop {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (classicalMass lam v) atTop (𝓝 (vacuumMass lam v ^ 3 / (3 * lam))) := by
  have hInt : Tendsto
      (fun eps : ℝ ↦ ∫ s in (0 : ℝ)..1,
        (1 - s ^ 2) * (Real.sqrt (s ^ 2 + eps ^ 2) / Real.sqrt (1 + eps ^ 2)))
      atTop (𝓝 (∫ s in (0 : ℝ)..1, (1 - s ^ 2))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      ?_ intervalIntegrable_const ?_
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with eps _
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with eps _
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have hdiv_le : Real.sqrt (s ^ 2 + eps ^ 2) / Real.sqrt (1 + eps ^ 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
      nlinarith [sq_nonneg s]
    · refine Filter.Eventually.of_forall fun s _ ↦ ?_
      have hinv : Tendsto (fun eps : ℝ ↦ (eps ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
      have hrat : Tendsto (fun eps : ℝ ↦ (s ^ 2 * (eps ^ 2)⁻¹ + 1) / ((eps ^ 2)⁻¹ + 1))
          atTop (𝓝 1) := by
        simpa [Pi.div_def] using
          ((hinv.const_mul (s ^ 2)).add_const 1).div (hinv.add_const 1) (by norm_num)
      have hsqrt : Tendsto (fun eps : ℝ ↦ Real.sqrt (s ^ 2 + eps ^ 2) / Real.sqrt (1 + eps ^ 2))
          atTop (𝓝 1) := by
        have h1 : Tendsto
            (fun eps : ℝ ↦ Real.sqrt ((s ^ 2 * (eps ^ 2)⁻¹ + 1) / ((eps ^ 2)⁻¹ + 1)))
            atTop (𝓝 (Real.sqrt 1)) := hrat.sqrt
        rw [Real.sqrt_one] at h1
        refine h1.congr' ?_
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with eps heps
        rw [← Real.sqrt_div (by positivity)]
        congr 1; field_simp [heps.ne']
      simpa using hsqrt.const_mul (1 - s ^ 2)
  have heval : (∫ s in (0 : ℝ)..1, (1 - s ^ 2)) = 2 / 3 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 3) (1 - s ^ 2) s := by
      intro s _
      convert (hasDerivAt_pow 1 s).sub ((hasDerivAt_pow 3 s).div_const 3) using 1
      · ext y; simp only [Pi.sub_apply, pow_one]
      · norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun s : ℝ ↦ 1 - s ^ 2)).intervalIntegrable 0 1)]; norm_num
  rw [heval] at hInt
  have hmul := hInt.const_mul (vacuumMass lam v ^ 3 / (2 * lam))
  rw [show vacuumMass lam v ^ 3 / (2 * lam) * (2 / 3) = vacuumMass lam v ^ 3 / (3 * lam) by ring]
    at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with eps heps
  rw [← integral_deriv_kinkProfile_sq hlam hv heps,
    integral_deriv_kinkProfile_sq_eq_intervalIntegral hlam hv heps,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; ext s; ring

/-- Small-deformation two-subkink limit `lim_{ε → 0⁺} M_cl = m³ / (8 λ)` (`0 < lam, v`). -/
theorem tendsto_classicalMass_nhdsGT_zero {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (classicalMass lam v) (𝓝[>] 0) (𝓝 (vacuumMass lam v ^ 3 / (8 * lam))) := by
  have hInt : Tendsto
      (fun eps : ℝ ↦ ∫ s in (0 : ℝ)..1, (1 - s ^ 2) * Real.sqrt (s ^ 2 + eps ^ 2))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1, (1 - s ^ 2) * s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.sqrt 2) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with eps _
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with eps heps
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have heps2 : eps ^ 2 ≤ 1 := by nlinarith [heps.1, heps.2]
      have h1 : Real.sqrt (s ^ 2 + eps ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]
      nlinarith [sq_nonneg s, Real.sqrt_nonneg (s ^ 2 + eps ^ 2)]
    · refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      have hcont : Continuous (fun eps : ℝ ↦ (1 - s ^ 2) * Real.sqrt (s ^ 2 + eps ^ 2)) := by
        fun_prop
      simpa [Real.sqrt_sq hs.1.le] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have heval : (∫ s in (0 : ℝ)..1, (1 - s ^ 2) * s) = 1 / 4 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 4 / 4) ((1 - s ^ 2) * s) s := by
      intro s _
      convert ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 4 s).div_const 4) using 1
      norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun s : ℝ ↦ (1 - s ^ 2) * s)).intervalIntegrable 0 1)]; norm_num
  rw [heval] at hInt
  have hpre : Tendsto (fun eps : ℝ ↦ vacuumMass lam v ^ 3 / (2 * lam * Real.sqrt (1 + eps ^ 2)))
      (𝓝[>] 0) (𝓝 (vacuumMass lam v ^ 3 / (2 * lam * 1))) := by
    have hc : ContinuousAt (fun eps : ℝ ↦
        vacuumMass lam v ^ 3 / (2 * lam * Real.sqrt (1 + eps ^ 2))) 0 :=
      ContinuousAt.div continuousAt_const
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (by fun_prop)))
        (by positivity)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  have hmul := hpre.mul hInt
  rw [show vacuumMass lam v ^ 3 / (2 * lam * 1) * (1 / 4) =
    vacuumMass lam v ^ 3 / (8 * lam) by ring] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  rw [← integral_deriv_kinkProfile_sq hlam hv heps,
    integral_deriv_kinkProfile_sq_eq_intervalIntegral hlam hv heps]

/-! ### 3. Two-Subkink Geometry for `ε → 0⁺` -/

private lemma abs_dimlessKink_sub_subkinks_le_of_nonneg {eps X : ℝ} (heps : 0 < eps)
    (hX : 0 ≤ X) :
    |dimlessKink eps X -
      (elemDimlessKink (X - subkinkCenter eps) - elemDimlessKink (-X - subkinkCenter eps))| ≤
      eps := by
  set X0 := subkinkCenter eps
  have hexpX0 : Real.exp (-X0 / 2) = eps / 2 := by
    rw [show -X0 / 2 = -Real.log (2 / eps) by dsimp [X0]; rw [subkinkCenter_def]; ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hleft_nn : 0 ≤ elemDimlessKink (-X - X0) := by rw [elemDimlessKink_def]; positivity
  have hleft_le : elemDimlessKink (-X - X0) ≤ eps / 2 := by
    rw [elemDimlessKink_def]
    have h2 : Real.exp ((X + X0) / 2) ≤ Real.sqrt (1 + Real.exp (-(-X - X0))) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.exp_nat_mul, show (2 : ℕ) * ((X + X0) / 2) = -(-X - X0) by push_cast; ring]
      linarith
    have h3 := one_div_le_one_div_of_le (Real.exp_pos _) h2
    have h4 : 1 / Real.exp ((X + X0) / 2) = Real.exp (-X / 2) * (eps / 2) := by
      rw [one_div, ← Real.exp_neg, show -((X + X0) / 2) = -X / 2 + -X0 / 2 by ring, Real.exp_add,
        hexpX0]
    have h5 : Real.exp (-X / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-X / 2)]
  set t := eps / 2 * Real.exp (X / 2)
  set a := eps / 2 * Real.exp (-X / 2)
  have ht_pos : 0 < t := by positivity
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ eps / 2 := by
    have : Real.exp (-X / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [a]; nlinarith
  have hkink : dimlessKink eps X = (t - a) / Real.sqrt (1 + (t + a) ^ 2) := by
    rw [dimlessKink_def, Real.sinh_eq, Real.cosh_eq, show -(X / 2) = -X / 2 by ring]; dsimp [t, a]
    congr 1; · ring
    · congr 1; ring
  have helem : elemDimlessKink (X - X0) = t / Real.sqrt (1 + t ^ 2) := by
    rw [elemDimlessKink_def]
    have ht_eq : t = Real.exp ((X - X0) / 2) := by
      rw [show (X - X0) / 2 = -X0 / 2 + X / 2 by ring, Real.exp_add, hexpX0]
    have hexp' : Real.exp (-(X - X0)) = (t ^ 2)⁻¹ := by
      rw [ht_eq, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [hexp', show 1 + (t ^ 2)⁻¹ = (1 + t ^ 2) / t ^ 2 by field_simp [ht_pos.ne']; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq ht_pos.le, one_div_div]
  set A := Real.sqrt (1 + t ^ 2)
  set B := Real.sqrt (1 + (t + a) ^ 2)
  have hA1 : 1 ≤ A := Real.le_sqrt_of_sq_le (by nlinarith)
  have hB1 : 1 ≤ B := Real.le_sqrt_of_sq_le (by nlinarith)
  have htA : t ≤ A := Real.le_sqrt_of_sq_le (by linarith)
  have hAB : A ≤ B := Real.sqrt_le_sqrt (by nlinarith)
  have hBA_le : B - A ≤ a := by
    have hsq : B ^ 2 ≤ (A + a) ^ 2 := by
      rw [add_sq]; dsimp [A, B]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    linarith [(sq_le_sq₀ (by positivity) (by positivity)).mp hsq]
  have hdiff_eq : t / A - (t - a) / B = (t * (B - A) + a * A) / (A * B) := by
    field_simp [(zero_lt_one.trans_le hA1).ne', (zero_lt_one.trans_le hB1).ne']; ring
  have hdiff_nn : 0 ≤ t / A - (t - a) / B := by
    rw [hdiff_eq]; exact div_nonneg (by nlinarith) (by positivity)
  have hdiff_le : t / A - (t - a) / B ≤ eps := by
    rw [hdiff_eq, div_le_iff₀ (by positivity)]
    calc t * (B - A) + a * A ≤ 2 * a * A := by nlinarith
      _ ≤ eps * A := by nlinarith
      _ = (eps * A) * 1 := by ring
      _ ≤ (eps * A) * B := mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = eps * (A * B) := by ring
  rw [hkink, helem, abs_le]; constructor <;> linarith

/-- Global quantitative `O(ε)` bound for the two-subkink superposition across all `X ∈ ℝ`:
`|χ_ε(X) - (χ_{0+}(X - X_0) - χ_{0+}(-X - X_0))| ≤ ε` for every `0 < eps` and `X : ℝ`. -/
theorem abs_dimlessKink_sub_subkinks_le {eps : ℝ} (heps : 0 < eps) (X : ℝ) :
    |dimlessKink eps X -
      (elemDimlessKink (X - subkinkCenter eps) - elemDimlessKink (-X - subkinkCenter eps))| ≤
      eps := by
  rcases le_total 0 X with hX | hX
  · exact abs_dimlessKink_sub_subkinks_le_of_nonneg heps hX
  · have h := abs_dimlessKink_sub_subkinks_le_of_nonneg heps (neg_nonneg.mpr hX)
    rw [dimlessKink_neg, neg_neg] at h
    convert h using 1; rw [← abs_neg]; congr 1; ring

/-- Uniform convergence across all `X ∈ ℝ` of the matched two-subkink approximation
`χ_ε(X) - (χ_{0+}(X - X_0) - χ_{0+}(-X - X_0)) → 0` as `ε → 0⁺`. -/
theorem tendstoUniformly_dimlessKink_sub_subkinks :
    TendstoUniformly
      (fun eps X ↦ dimlessKink eps X -
        (elemDimlessKink (X - subkinkCenter eps) - elemDimlessKink (-X - subkinkCenter eps)))
      0 (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]; intro r hr
  filter_upwards [Ioo_mem_nhdsGT hr] with eps heps X
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  exact (abs_dimlessKink_sub_subkinks_le heps.1 X).trans_lt heps.2

/-- Moving right-interface uniform convergence `χ_ε(X_0 + Y) → χ_{0+}(Y)` on every compact set `K`
as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_dimlessKink_right_subkink {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps Y ↦ dimlessKink eps (subkinkCenter eps + Y))
      elemDimlessKink (𝓝[>] 0) K := by
  obtain ⟨M, hM⟩ := hK.bddBelow
  rw [Metric.tendstoUniformlyOn_iff]; intro r hr
  have hlim : Tendsto (fun eps : ℝ ↦ eps + Real.exp (-M / 2) * (eps ^ 2 / 4))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun eps : ℝ ↦ eps + Real.exp (-M / 2) * (eps ^ 2 / 4)) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hr)] with eps
    (heps : 0 < eps) hbound Y hY
  rw [Real.dist_eq, abs_sub_comm]
  have h1 := abs_dimlessKink_sub_subkinks_le heps (subkinkCenter eps + Y)
  rw [show subkinkCenter eps + Y - subkinkCenter eps = Y by ring] at h1
  have htail : |elemDimlessKink (-(subkinkCenter eps + Y) - subkinkCenter eps)| ≤
      Real.exp (-M / 2) * (eps ^ 2 / 4) := by
    rw [elemDimlessKink_def, abs_of_pos (by positivity)]
    set z := -(subkinkCenter eps + Y) - subkinkCenter eps
    have hsqrt : Real.exp (-z / 2) ≤ Real.sqrt (1 + Real.exp (-z)) :=
      Real.le_sqrt_of_sq_le (by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (-z / 2) = -z by push_cast; ring]; linarith)
    have hdiv : 1 / Real.sqrt (1 + Real.exp (-z)) ≤ Real.exp (z / 2) :=
      (one_div_le_one_div_of_le (Real.exp_pos _) hsqrt).trans_eq
        (by rw [one_div, ← Real.exp_neg]; congr 1; ring)
    have hz : z / 2 ≤ -M / 2 - subkinkCenter eps := by have := hM hY; dsimp [z]; linarith
    refine hdiv.trans ((Real.exp_le_exp.mpr hz).trans_eq ?_)
    rw [sub_eq_add_neg, Real.exp_add, subkinkCenter_def,
      show -(2 * Real.log (2 / eps)) = -((2 : ℕ) * Real.log (2 / eps)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
    field_simp [heps.ne']; ring
  have htri : |dimlessKink eps (subkinkCenter eps + Y) - elemDimlessKink Y| ≤
      |dimlessKink eps (subkinkCenter eps + Y) -
        (elemDimlessKink Y - elemDimlessKink (-(subkinkCenter eps + Y) - subkinkCenter eps))| +
      |elemDimlessKink (-(subkinkCenter eps + Y) - subkinkCenter eps)| := by
    have := abs_add_le
      (dimlessKink eps (subkinkCenter eps + Y) -
        (elemDimlessKink Y - elemDimlessKink (-(subkinkCenter eps + Y) - subkinkCenter eps)))
      (-elemDimlessKink (-(subkinkCenter eps + Y) - subkinkCenter eps))
    rw [abs_neg] at this; convert this using 2; ring
  exact (htri.trans (add_le_add h1 htail)).trans_lt hbound

/-- Moving left-interface uniform convergence `χ_ε(-X_0 + Y) → -χ_{0+}(-Y)` on every compact set
`K` as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_dimlessKink_left_subkink {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps Y ↦ dimlessKink eps (-subkinkCenter eps + Y))
      (fun Y ↦ -elemDimlessKink (-Y)) (𝓝[>] 0) K := by
  have hright := tendstoUniformlyOn_dimlessKink_right_subkink hK.neg
  rw [Metric.tendstoUniformlyOn_iff] at hright ⊢
  intro r hr
  filter_upwards [hright r hr] with eps heps Y hY
  have h := heps (-Y) (neg_mem_neg.mpr hY)
  have heq : dimlessKink eps (-subkinkCenter eps + Y) =
      -dimlessKink eps (subkinkCenter eps + -Y) := by
    rw [← dimlessKink_neg]; congr 1; ring
  rw [heq, Real.dist_eq]
  rw [Real.dist_eq] at h
  simpa only [neg_sub_neg, abs_sub_comm] using h

/-- Fixed-`X` pointwise vanishing `lim_{ε → 0⁺} χ_ε(X) = 0` for every finite `X : ℝ`. -/
theorem tendsto_dimlessKink_nhdsGT_zero (X : ℝ) :
    Tendsto (fun eps ↦ dimlessKink eps X) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun eps : ℝ ↦ dimlessKink eps X) := by
    rw [show (fun eps : ℝ ↦ dimlessKink eps X) =
        fun eps ↦ eps * Real.sinh (X / 2) / Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) from
      funext fun eps ↦ dimlessKink_def eps X]
    exact Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) (fun _ ↦ by positivity)
  have h0 : dimlessKink 0 X = 0 := by simp [dimlessKink_def]
  simpa only [h0] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)

/-- Logarithmic divergence `lim_{ε → 0⁺} X_0(ε) = +∞` of the subkink center coordinate. -/
theorem tendsto_subkinkCenter_nhdsGT_zero : Tendsto subkinkCenter (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun eps : ℝ ↦ 2 * eps⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have h2 := (Real.tendsto_log_atTop.comp h1).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  exact h2.congr (fun eps ↦ by rw [Function.comp_apply, subkinkCenter_def, div_eq_mul_inv])

/-- Logarithmic divergence `lim_{ε → 0⁺} ℓ_X(ε) = +∞` of the dimensionless subkink separation. -/
theorem tendsto_subkinkSep_nhdsGT_zero : Tendsto subkinkSep (𝓝[>] 0) atTop :=
  (tendsto_subkinkCenter_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr
    (fun eps ↦ (subkinkSep_def eps).symm)

/-- Nonuniformity of the fixed-`X` vanishing limit `χ_ε → 0` on `ℝ` as `ε → 0⁺`. -/
theorem not_tendstoUniformly_dimlessKink_zero : ¬ TendstoUniformly dimlessKink 0 (𝓝[>] 0) := by
  intro hunif
  rw [Metric.tendstoUniformly_iff] at hunif
  obtain ⟨eps, hdist, heps⟩ :=
    ((hunif (1 / 4) (by norm_num)).and self_mem_nhdsWithin).exists
  obtain ⟨X, hX⟩ :=
    ((tendsto_dimlessKink_atTop heps).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hlt := hdist X
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hlt
  have hgt : (1 / 2 : ℝ) < dimlessKink eps X := hX
  linarith [le_abs_self (dimlessKink eps X)]

end Papers.arxiv_2609_27178
