module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Panahi, Amirhossein Nazerian, Ali
   Pezeshki, "Dynamics to decision: A mathematical theory of Lyapunov spectra and decision
   boundaries in deep classifiers", arXiv:2609.39190 (v1), https://arxiv.org/abs/2609.39190v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39190.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Input-to-Probability and Input-to-Logit FTMLE in Binary Classification

Formalization of Sections 3.1, 4.1, and 4.2, together with Appendices B and D, of
Panahi, Nazerian, and Pezeshki, *Dynamics to decision: A mathematical theory of Lyapunov
spectra and decision boundaries in deep classifiers* (`arXiv:2609.39190v1`).

## Main declarations

* `EqualPriorGaussianModel.binaryCenter`, `EqualPriorGaussianModel.binaryDiff`,
  `EqualPriorGaussianModel.binaryUnitNormal`, `EqualPriorGaussianModel.binarySignedDist`,
  `EqualPriorGaussianModel.binaryMarginGain` — binary Gaussian perpendicular-bisector
  geometry (`eq:binary-geometry`).
* `EqualPriorGaussianModel.binaryBayesPosterior_eq_sigmoid` — exact sigmoid Bayes posterior
  `η(x) = σ(α r(x))` for equal-prior spherical binary Gaussians.
* `thm_binary_gaussian`, `thm_binary_gaussian_of_ae` — probability-endpoint expansion,
  FTMLE ridge on `B⋆`, and rank-one singular direction `± n` (`thm:binary-gaussian`).
* `prop_binary_probability_local`, `prop_binary_probability_global` — local tubular-neighborhood
  strict normal FTMLE maximality and global boundary maximizer characterization for smooth
  signed-distance posteriors (`prop:binary-probability`).
* `condMSERisk`, `thm_mse_logit`, `thm_mse_logit_of_ae` — MSE-optimal binary logit `tanh(α r / 2)`,
  boundary FTMLE ridge, and leading singular direction `± n` (`thm:mse-logit`).
* `cor_ce_logit_constant`, `cor_ce_logit_constant_of_ae` — cross-entropy optimal binary logit
  `α r(x)` and spatially constant logit FTMLE `(K + 1)⁻¹ log α` (`cor:ce-logit-constant`).

## Source correspondence

* Section 3.1 (`sec:binary-probability`, `eq:binary-geometry`, `thm:binary-gaussian`,
  `prop:binary-probability`)
* Section 4.1 (`sec:mse-logit`, `thm:mse-logit`)
* Section 4.2 (`sec:ce-logit`, `cor:ce-logit-constant`)
* Appendix B (`app:binary-probability`) and Appendix D (`app:logit-proofs`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_39190

/-! ### Sigmoid, hyperbolic, and rank-one functional helpers -/

section AnalyticHelpers

private lemma exp_half_factor (s : ℝ) :
    1 + Real.exp (-s) =
      Real.exp (-(s / 2)) * (Real.exp (s / 2) + Real.exp (-(s / 2))) := by
  have h1 : Real.exp (-s) = Real.exp (-(s / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h2 : (1 : ℝ) = Real.exp (s / 2) * Real.exp (-(s / 2)) := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1]
  conv_lhs => rw [h2]
  ring

/-- Derivative identity `σ(s)(1 - σ(s)) = (1/4) sech²(s/2)`. -/
theorem sigmoid_mul_one_sub_sigmoid_eq_cosh (s : ℝ) :
    Real.sigmoid s * (1 - Real.sigmoid s) = (1 / 4) * (Real.cosh (s / 2))⁻¹ ^ 2 := by
  rw [Real.sigmoid_mul_one_sub_sigmoid s, Real.cosh_eq, exp_half_factor]
  have h1 : Real.exp (-s) = Real.exp (-(s / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hepos : Real.exp (-(s / 2)) ≠ 0 := Real.exp_ne_zero _
  have hsum : Real.exp (s / 2) + Real.exp (-(s / 2)) ≠ 0 := by positivity
  rw [h1]
  field_simp [hepos, hsum]
  ring

/-- Identity `2 σ(s) - 1 = tanh(s / 2)`. -/
theorem two_mul_sigmoid_sub_one_eq_tanh (s : ℝ) :
    2 * Real.sigmoid s - 1 = Real.tanh (s / 2) := by
  rw [Real.sigmoid_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, exp_half_factor]
  have h2 : (1 : ℝ) = Real.exp (s / 2) * Real.exp (-(s / 2)) := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hepos : Real.exp (-(s / 2)) ≠ 0 := Real.exp_ne_zero _
  have hsum : Real.exp (s / 2) + Real.exp (-(s / 2)) ≠ 0 := by positivity
  calc
    2 * (Real.exp (-(s / 2)) * (Real.exp (s / 2) + Real.exp (-(s / 2))))⁻¹ - 1
        = (2 * (Real.exp (s / 2) * Real.exp (-(s / 2))) -
            Real.exp (-(s / 2)) * (Real.exp (s / 2) + Real.exp (-(s / 2)))) /
          (Real.exp (-(s / 2)) * (Real.exp (s / 2) + Real.exp (-(s / 2)))) := by
          rw [← h2]
          field_simp [hepos, hsum]
    _ = ((Real.exp (s / 2) - Real.exp (-(s / 2))) / 2) /
          ((Real.exp (s / 2) + Real.exp (-(s / 2))) / 2) := by
          field_simp [hepos, hsum]
          ring

/-- `cosh t = 1` if and only if `t = 0`. -/
theorem cosh_eq_one_iff (t : ℝ) : Real.cosh t = 1 ↔ t = 0 := by
  constructor
  · intro h
    have hsq := Real.cosh_sq_sub_sinh_sq t
    rw [h, one_pow, sub_eq_iff_eq_add] at hsq
    exact Real.sinh_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · rintro rfl
    exact Real.cosh_zero

/-- `1 < cosh t` whenever `t ≠ 0`. -/
theorem one_lt_cosh_of_ne_zero {t : ℝ} (ht : t ≠ 0) : 1 < Real.cosh t :=
  lt_of_le_of_ne (Real.one_le_cosh t) (fun h => ht ((cosh_eq_one_iff t).mp h.symm))

/-- `sech²(t) = (cosh t)⁻¹ ^ 2 < 1` whenever `t ≠ 0`. -/
theorem inv_cosh_sq_lt_one_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    (Real.cosh t)⁻¹ ^ 2 < 1 := by
  have hgt : 1 < Real.cosh t := one_lt_cosh_of_ne_zero ht
  have hpos : 0 < (Real.cosh t)⁻¹ := inv_pos.mpr (zero_lt_one.trans hgt)
  have hlt1 : (Real.cosh t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  nlinarith

/-- `(cosh t)⁻¹ ^ 2 ≤ 1` for all `t : ℝ`. -/
theorem inv_cosh_sq_le_one (t : ℝ) : (Real.cosh t)⁻¹ ^ 2 ≤ 1 := by
  by_cases ht : t = 0
  · subst ht; simp
  · exact (inv_cosh_sq_lt_one_of_ne_zero ht).le

/-- Every scalar-valued continuous linear functional `A : E →L[ℝ] ℝ` on a finite-dimensional
real inner product space is `innerSL ℝ (A.adjoint 1)`. -/
theorem clm_real_eq_innerSL_adjoint_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] ℝ) :
    A = innerSL ℝ (A.adjoint 1) := by
  ext v
  rw [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  simp

private lemma opNorm_innerSL {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : E) :
    ‖innerSL ℝ w‖ = ‖w‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v => ?_
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm w v
  · by_cases hw : w = 0
    · simp [hw]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have happly : ‖w‖ * ‖w‖ ≤ ‖innerSL ℝ w‖ * ‖w‖ := by
        calc ‖w‖ * ‖w‖ = ‖inner ℝ w w‖ := by
              rw [real_inner_self_eq_norm_sq, sq, Real.norm_of_nonneg (mul_nonneg (norm_nonneg w)
                (norm_nonneg w))]
          _ = ‖innerSL ℝ w w‖ := rfl
          _ ≤ ‖innerSL ℝ w‖ * ‖w‖ := (innerSL ℝ w).le_opNorm w
      exact (mul_le_mul_iff_left₀ hwpos).mp happly

private lemma opNorm_smul_innerSL {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) (w : E) :
    ‖c • innerSL ℝ w‖ = |c| * ‖w‖ := by
  rw [norm_smul, Real.norm_eq_abs, opNorm_innerSL]

/-- Raw expansion of `c • innerSL ℝ w` equals `|c| * ‖w‖`. -/
theorem rawExpansion_smul_innerSL {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (c : ℝ) (w : E) :
    rawExpansion (c • innerSL ℝ w) = |c| * ‖w‖ := by
  rw [rawExpansion_eq_opNorm, opNorm_smul_innerSL]

/-- For `0 ≤ c` and unit `w`, `c • innerSL ℝ w` has leading singular value `c`, vanishes on all
singular indices `j ≥ 1`, attains norm `c` at `± w`, and annihilates `w⊥`. -/
theorem rankOneFunctional_spectrum {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c : ℝ} (hc : 0 ≤ c) {w : E} (hw : ‖w‖ = 1) :
    rawExpansion (c • innerSL ℝ w) = c ∧
      (c • innerSL ℝ w : E →ₗ[ℝ] ℝ).singularValues 0 = c ∧
      (∀ j : ℕ, 1 ≤ j → (c • innerSL ℝ w : E →ₗ[ℝ] ℝ).singularValues j = 0) ∧
      ‖(c • innerSL ℝ w) w‖ = c ∧
      ‖(c • innerSL ℝ w) (-w)‖ = c ∧
      (∀ u : E, inner ℝ w u = 0 → (c • innerSL ℝ w) u = 0) := by
  have hexp : rawExpansion (c • innerSL ℝ w) = c := by
    rw [rawExpansion_smul_innerSL, hw, mul_one, abs_of_nonneg hc]
  refine ⟨hexp, hexp, fun j hj => ?_, ?_, ?_, fun u hu => ?_⟩
  · refine LinearMap.singularValues_of_finrank_le_right _ ?_
    simpa [Module.finrank_self] using hj
  · simp [smul_apply, innerSL_apply_apply, hw, Real.norm_eq_abs, abs_of_nonneg hc]
  · simp [smul_apply, innerSL_apply_apply, inner_neg_right, hw, Real.norm_eq_abs,
      abs_of_nonneg hc]
  · simp [smul_apply, innerSL_apply_apply, hu]

private lemma argmax_sech_sq_log_iff {X : Type*} {k : ℕ} (hk : 0 < k)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {expFn r : X → ℝ}
    (hexp : ∀ x, expFn x = c * (Real.cosh (α * r x / 2))⁻¹ ^ 2)
    {x₀ : X} (hr₀ : r x₀ = 0) (x : X) :
    (∀ y, (1 / (k : ℝ)) * Real.log (expFn y) ≤ (1 / (k : ℝ)) * Real.log (expFn x)) ↔ r x = 0 := by
  have hk' : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  have hpos : ∀ z, 0 < expFn z := fun z => by
    rw [hexp z]
    have hcosh := Real.cosh_pos (α * r z / 2)
    positivity
  have hle : ∀ y, (1 / (k : ℝ)) * Real.log (expFn y) ≤ (1 / (k : ℝ)) * Real.log (expFn x) ↔
      (Real.cosh (α * r y / 2))⁻¹ ^ 2 ≤ (Real.cosh (α * r x / 2))⁻¹ ^ 2 := by
    intro y
    rw [mul_le_mul_iff_right₀ hk', Real.log_le_log_iff (hpos y) (hpos x),
      hexp y, hexp x, mul_le_mul_iff_right₀ hc]
  constructor
  · intro hmax
    have h0 := (hle x₀).mp (hmax x₀)
    rw [hr₀, mul_zero, zero_div, Real.cosh_zero, inv_one, one_pow] at h0
    by_contra hrx
    have harg : α * r x / 2 ≠ 0 := by simp [hα.ne', hrx]
    linarith [inv_cosh_sq_lt_one_of_ne_zero harg]
  · intro hrx y
    rw [hle y, hrx, mul_zero, zero_div, Real.cosh_zero, inv_one, one_pow]
    exact inv_cosh_sq_le_one _

end AnalyticHelpers

/-! ### Binary Gaussian geometry (`eq:binary-geometry`, Section 3.1) -/

section BinaryGaussianGeometry

/-- Midpoint `c = (μ₀ + μ₁) / 2` between binary class means (`eq:binary-geometry`). -/
def EqualPriorGaussianModel.binaryCenter {d : ℕ} (m : EqualPriorGaussianModel 2 d) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (2 : ℝ)) • (m.means 0 + m.means 1)

/-- Mean difference `δ = μ₁ - μ₀` (`eq:binary-geometry`). -/
def EqualPriorGaussianModel.binaryDiff {d : ℕ} (m : EqualPriorGaussianModel 2 d) :
    EuclideanSpace ℝ (Fin d) :=
  m.means 1 - m.means 0

/-- Unit normal `n = δ / ‖δ‖₂` pointing toward class `1` (`eq:binary-geometry`). -/
def EqualPriorGaussianModel.binaryUnitNormal {d : ℕ} (m : EqualPriorGaussianModel 2 d) :
    EuclideanSpace ℝ (Fin d) :=
  ‖m.binaryDiff‖⁻¹ • m.binaryDiff

/-- Signed Euclidean distance `r(x) = ⟪n, x - c⟫` from the perpendicular bisector
(`eq:binary-geometry`). -/
def EqualPriorGaussianModel.binarySignedDist {d : ℕ} (m : EqualPriorGaussianModel 2 d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ m.binaryUnitNormal (x - m.binaryCenter)

/-- Binary margin gain `α = ‖δ‖₂ / σ²` (`eq:binary-geometry`). -/
def EqualPriorGaussianModel.binaryMarginGain {d : ℕ} (m : EqualPriorGaussianModel 2 d) : ℝ :=
  ‖m.binaryDiff‖ / m.sigma ^ 2

theorem EqualPriorGaussianModel.binaryDiff_ne_zero {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) : m.binaryDiff ≠ 0 := by
  intro h
  exact absurd (m.means_injective (sub_eq_zero.mp h)) (by decide)

theorem EqualPriorGaussianModel.norm_binaryDiff_pos {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) : 0 < ‖m.binaryDiff‖ :=
  norm_pos_iff.mpr m.binaryDiff_ne_zero

theorem EqualPriorGaussianModel.norm_binaryUnitNormal {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) : ‖m.binaryUnitNormal‖ = 1 := by
  unfold EqualPriorGaussianModel.binaryUnitNormal
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ m.norm_binaryDiff_pos.ne']

theorem EqualPriorGaussianModel.binaryMarginGain_pos {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) : 0 < m.binaryMarginGain :=
  div_pos m.norm_binaryDiff_pos (sq_pos_of_pos m.sigma_pos)

theorem EqualPriorGaussianModel.hasFDerivAt_binarySignedDist {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt m.binarySignedDist (innerSL ℝ m.binaryUnitNormal) x := by
  have hfun : m.binarySignedDist =
      fun y => innerSL ℝ m.binaryUnitNormal y - innerSL ℝ m.binaryUnitNormal m.binaryCenter := by
    ext y
    unfold EqualPriorGaussianModel.binarySignedDist
    rw [innerSL_apply_apply, innerSL_apply_apply, inner_sub_right]
  rw [hfun]
  exact (innerSL ℝ m.binaryUnitNormal).hasFDerivAt.sub_const _

theorem EqualPriorGaussianModel.differentiable_binarySignedDist {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) : Differentiable ℝ m.binarySignedDist :=
  fun x => (m.hasFDerivAt_binarySignedDist x).differentiableAt

theorem EqualPriorGaussianModel.fderiv_binarySignedDist {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ m.binarySignedDist x = innerSL ℝ m.binaryUnitNormal :=
  (m.hasFDerivAt_binarySignedDist x).fderiv

theorem EqualPriorGaussianModel.binarySignedDist_center {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) : m.binarySignedDist m.binaryCenter = 0 := by
  simp [EqualPriorGaussianModel.binarySignedDist]

theorem EqualPriorGaussianModel.binarySignedDist_add_smul {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    m.binarySignedDist (x + t • m.binaryUnitNormal) = m.binarySignedDist x + t := by
  unfold EqualPriorGaussianModel.binarySignedDist
  have hvec : x + t • m.binaryUnitNormal - m.binaryCenter =
      (x - m.binaryCenter) + t • m.binaryUnitNormal := by
    abel
  rw [hvec, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    m.norm_binaryUnitNormal]
  ring

private lemma isotropic_inv_quadratic_form {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin v) =
      (σ ^ 2)⁻¹ * ‖v‖ ^ 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hσ2,
      one_smul]
  have hlin : ((σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v =
      (σ ^ 2)⁻¹ • v := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [hinv, hlin, inner_smul_right, real_inner_self_eq_norm_sq]

private lemma norm_sq_sub_norm_sq_means {d : ℕ} (m : EqualPriorGaussianModel 2 d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - m.means 0‖ ^ 2 - ‖x - m.means 1‖ ^ 2 =
      2 * ‖m.binaryDiff‖ * m.binarySignedDist x := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hpol (a b : EuclideanSpace ℝ (Fin d)) :
      inner ℝ a a - inner ℝ b b = inner ℝ (a - b) (a + b) := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm b a]
    ring
  have hsub : (x - m.means 0) - (x - m.means 1) = m.binaryDiff := by
    unfold EqualPriorGaussianModel.binaryDiff
    abel
  have hadd : (x - m.means 0) + (x - m.means 1) = (2 : ℝ) • (x - m.binaryCenter) := by
    unfold EqualPriorGaussianModel.binaryCenter
    ext i
    simp
    ring
  have hdiff : m.binaryDiff = ‖m.binaryDiff‖ • m.binaryUnitNormal := by
    unfold EqualPriorGaussianModel.binaryUnitNormal
    rw [smul_smul, mul_inv_cancel₀ m.norm_binaryDiff_pos.ne', one_smul]
  calc
    inner ℝ (x - m.means 0) (x - m.means 0) - inner ℝ (x - m.means 1) (x - m.means 1)
        = inner ℝ m.binaryDiff ((2 : ℝ) • (x - m.binaryCenter)) := by rw [hpol, hsub, hadd]
    _ = 2 * inner ℝ (‖m.binaryDiff‖ • m.binaryUnitNormal) (x - m.binaryCenter) := by
          rw [inner_smul_right]
          conv_lhs => rw [hdiff]
    _ = 2 * ‖m.binaryDiff‖ * m.binarySignedDist x := by
          rw [inner_smul_left]
          simp [EqualPriorGaussianModel.binarySignedDist, mul_assoc]

private lemma classCondDensity_def' {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (i : Fin C) (x : EuclideanSpace ℝ (Fin d)) :
    m.classCondDensity i x =
      TauCeti.Probability.multivariateGaussianPDFReal
        (m.means i) ((m.sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := rfl

private lemma mixtureDensity_def' {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) :
    m.mixtureDensity x = (1 / (C : ℝ)) * ∑ i : Fin C, m.classCondDensity i x := rfl

private lemma bayesPosterior_def' {C d : ℕ} (m : EqualPriorGaussianModel C d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin C) :
    m.bayesPosterior x i = ((1 / (C : ℝ)) * m.classCondDensity i x) / m.mixtureDensity x := rfl

private lemma mem_binaryBayesBoundary_iff {E : Type*} (η : E → ℝ) (x : E) :
    x ∈ binaryBayesBoundary η ↔ η x = 1 / 2 := Iff.rfl

/-- In an equal-prior spherical binary Gaussian model, the class-`1` Bayes posterior is
`η(x) = σ(α r(x))` (`thm:binary-gaussian`, Appendix B). -/
theorem EqualPriorGaussianModel.binaryBayesPosterior_eq_sigmoid {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) (x : EuclideanSpace ℝ (Fin d)) :
    m.bayesPosterior x 1 = Real.sigmoid (m.binaryMarginGain * m.binarySignedDist x) := by
  rw [bayesPosterior_def', mixtureDensity_def', Fin.sum_univ_two]
  have hf0 : 0 < m.classCondDensity 0 x := m.classCondDensity_pos 0 x
  have hf1 : 0 < m.classCondDensity 1 x := m.classCondDensity_pos 1 x
  have hhalf : (1 / (2 : ℝ)) ≠ 0 := by norm_num
  have hbayes :
      ((1 / (2 : ℝ)) * m.classCondDensity 1 x) /
          ((1 / (2 : ℝ)) * (m.classCondDensity 0 x + m.classCondDensity 1 x)) =
        (1 + m.classCondDensity 0 x / m.classCondDensity 1 x)⁻¹ := by
    field_simp [hhalf, hf1.ne', (add_pos hf0 hf1).ne']
    ring
  have hratio :
      m.classCondDensity 0 x / m.classCondDensity 1 x =
        Real.exp (-(m.binaryMarginGain * m.binarySignedDist x)) := by
    rw [classCondDensity_def', classCondDensity_def',
      TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    set S : Matrix (Fin d) (Fin d) ℝ := (m.sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hdet : 0 < S.det := by
      dsimp [S]
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_pos (sq_pos_of_pos m.sigma_pos) _
    have hpre :
        (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) ≠ 0 := by
      positivity
    rw [mul_div_mul_left _ _ hpre, ← Real.exp_sub]
    congr 1
    rw [isotropic_inv_quadratic_form m.sigma_pos (x - m.means 0),
      isotropic_inv_quadratic_form m.sigma_pos (x - m.means 1)]
    have hnorm := norm_sq_sub_norm_sq_means m x
    unfold EqualPriorGaussianModel.binaryMarginGain
    have hσ2 : m.sigma ^ 2 ≠ 0 := (sq_pos_of_pos m.sigma_pos).ne'
    calc
      -((m.sigma ^ 2)⁻¹ * ‖x - m.means 0‖ ^ 2) / 2 -
          -((m.sigma ^ 2)⁻¹ * ‖x - m.means 1‖ ^ 2) / 2
          = -((m.sigma ^ 2)⁻¹ * (‖x - m.means 0‖ ^ 2 - ‖x - m.means 1‖ ^ 2)) / 2 := by ring
      _ = -((m.sigma ^ 2)⁻¹ * (2 * ‖m.binaryDiff‖ * m.binarySignedDist x)) / 2 := by rw [hnorm]
      _ = -(‖m.binaryDiff‖ / m.sigma ^ 2 * m.binarySignedDist x) := by field_simp [hσ2]
  rw [Nat.cast_ofNat, hbayes, hratio, Real.sigmoid_def]

theorem EqualPriorGaussianModel.binaryBayesPosterior_zero_eq_one_sub {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) (x : EuclideanSpace ℝ (Fin d)) :
    m.bayesPosterior x 0 = 1 - m.bayesPosterior x 1 := by
  have hsum := m.sum_bayesPosterior x
  rw [Fin.sum_univ_two] at hsum
  linarith

theorem EqualPriorGaussianModel.binaryBayesPosterior_lt_one {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) (x : EuclideanSpace ℝ (Fin d)) :
    m.bayesPosterior x 1 < 1 := by
  rw [m.binaryBayesPosterior_eq_sigmoid]
  exact Real.sigmoid_lt_one _

theorem EqualPriorGaussianModel.differentiable_binaryBayesPosterior {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) :
    Differentiable ℝ (fun x => m.bayesPosterior x 1) := by
  have hfun : (fun x => m.bayesPosterior x 1) =
      Real.sigmoid ∘ (fun x => m.binaryMarginGain * m.binarySignedDist x) := by
    ext x
    exact m.binaryBayesPosterior_eq_sigmoid x
  rw [hfun]
  exact (m.differentiable_binarySignedDist.const_mul m.binaryMarginGain).sigmoid

private lemma mixtureDensity_measurable {C d : ℕ} (m : EqualPriorGaussianModel C d) :
    Measurable m.mixtureDensity := by
  have hfun : m.mixtureDensity = fun x => (1 / (C : ℝ)) * ∑ i : Fin C,
      TauCeti.Probability.multivariateGaussianPDFReal
        (m.means i) ((m.sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
    ext x
    rw [mixtureDensity_def']
    simp_rw [classCondDensity_def']
  rw [hfun]
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum Finset.univ fun i _ =>
    TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _

/-- The binary Bayes decision boundary `{x | η(x) = 1/2}` is the hyperplane `{x | r(x) = 0}`
(`thm:binary-gaussian`). -/
theorem EqualPriorGaussianModel.binaryBayesBoundary_eq_zero_level {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) :
    binaryBayesBoundary (fun x => m.bayesPosterior x 1) = {x | m.binarySignedDist x = 0} := by
  ext x
  rw [mem_binaryBayesBoundary_iff, Set.mem_ofPred_eq, m.binaryBayesPosterior_eq_sigmoid]
  have hhalf : (1 / (2 : ℝ)) = Real.sigmoid 0 := by norm_num [Real.sigmoid_zero]
  rw [hhalf, Real.sigmoid_inj, mul_eq_zero, or_iff_right m.binaryMarginGain_pos.ne']

theorem EqualPriorGaussianModel.binaryBayesBoundary_nonempty {d : ℕ}
    (m : EqualPriorGaussianModel 2 d) :
    (binaryBayesBoundary (fun x => m.bayesPosterior x 1)).Nonempty :=
  ⟨m.binaryCenter, by rw [m.binaryBayesBoundary_eq_zero_level]; exact m.binarySignedDist_center⟩

end BinaryGaussianGeometry

/-! ### Theorem `thm:binary-gaussian` (Section 3.1 & Appendix B) -/

section BinaryProbabilityGaussian

/-- Fréchet derivative of a binary Gaussian population-optimal probability map
`Dp_{θ⋆}(x) = (α / 4) sech²(α r(x) / 2) nᵀ` (`thm:binary-gaussian`). -/
theorem thm_binary_gaussian_hasFDerivAt {d : ℕ} (m : EqualPriorGaussianModel 2 d)
    {pStar : EuclideanSpace ℝ (Fin d) → ℝ} (hp_eq : ∀ x, pStar x = m.bayesPosterior x 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt pStar
      (((m.binaryMarginGain / 4) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2) •
          innerSL ℝ m.binaryUnitNormal) x := by
  have hfun : pStar =
      Real.sigmoid ∘ (fun y => m.binaryMarginGain * m.binarySignedDist y) := by
    ext y
    rw [hp_eq y, m.binaryBayesPosterior_eq_sigmoid y, Function.comp_apply]
  rw [hfun]
  have hlin := (m.hasFDerivAt_binarySignedDist x).const_mul m.binaryMarginGain
  have hcomp :=
    (Real.hasDerivAt_sigmoid (m.binaryMarginGain * m.binarySignedDist x)).comp_hasFDerivAt x hlin
  refine hcomp.congr_fderiv ?_
  rw [sigmoid_mul_one_sub_sigmoid_eq_cosh, smul_smul]
  congr 1
  ring

/-- Binary input-to-probability Gaussian theorem (`thm:binary-gaussian`, Section 3.1 &
Appendix B): establishes the exact sigmoid posterior `η(x) = σ(α r(x))`, decision boundary
`B⋆ = {r = 0}`, Jacobian `Dp_{θ⋆}(x) = (α/4) sech²(α r(x)/2) nᵀ`, expansion profile `Λ_p(x)`,
FTMLE `λ_p(x) = (K + 2)⁻¹ log Λ_p(x)`, rank-one singular spectrum with right singular direction
`± n`, and global FTMLE maximizer set `argmax_{x ∈ ℝ^d} λ_p(x) = B⋆`. -/
abbrev BinaryGaussianProbConclusions {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    (pStar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, pStar x = Real.sigmoid (m.binaryMarginGain * m.binarySignedDist x)) ∧
    binaryBayesBoundary (fun x => m.bayesPosterior x 1) = {x | m.binarySignedDist x = 0} ∧
    (∀ x v, fderiv ℝ pStar x v =
      ((m.binaryMarginGain / 4) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2) *
          inner ℝ m.binaryUnitNormal v) ∧
    (∀ x, probExpansion pStar x =
      (m.binaryMarginGain / 4) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2) ∧
    (∀ x, probFTMLE K pStar x =
      (1 / ((K + 2 : ℕ) : ℝ)) * Real.log (probExpansion pStar x)) ∧
    (∀ x, (fderiv ℝ pStar x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).singularValues 0 =
      probExpansion pStar x) ∧
    (∀ x (j : ℕ), 1 ≤ j →
      (fderiv ℝ pStar x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).singularValues j = 0) ∧
    (∀ x, ‖fderiv ℝ pStar x m.binaryUnitNormal‖ = probExpansion pStar x) ∧
    (∀ x, ‖fderiv ℝ pStar x (-m.binaryUnitNormal)‖ = probExpansion pStar x) ∧
    (∀ x u, inner ℝ m.binaryUnitNormal u = 0 → fderiv ℝ pStar x u = 0) ∧
    (∀ x, (∀ y, probFTMLE K pStar y ≤ probFTMLE K pStar x) ↔
      x ∈ binaryBayesBoundary (fun z => m.bayesPosterior z 1))

theorem thm_binary_gaussian {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    {pStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hp_diff : Differentiable ℝ pStar)
    (hp_eq : ∀ x, pStar x = m.bayesPosterior x 1) :
    BinaryGaussianProbConclusions m K pStar := by
  have hfderiv : ∀ x, fderiv ℝ pStar x =
      ((m.binaryMarginGain / 4) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2) •
          innerSL ℝ m.binaryUnitNormal :=
    fun x => (thm_binary_gaussian_hasFDerivAt m hp_eq x).fderiv
  have hcoef_pos : ∀ x, 0 < (m.binaryMarginGain / 4) *
      (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2 := by
    intro x
    have hα := m.binaryMarginGain_pos
    have hcosh := Real.cosh_pos (m.binaryMarginGain * m.binarySignedDist x / 2)
    positivity
  have hspec := fun x => rankOneFunctional_spectrum (hcoef_pos x).le m.norm_binaryUnitNormal
  have hexp : ∀ x, probExpansion pStar x =
      (m.binaryMarginGain / 4) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2 := by
    intro x
    change rawExpansion (fderiv ℝ pStar x) = _
    rw [hfderiv x]
    exact (hspec x).1
  refine ⟨fun x => (hp_eq x).trans (m.binaryBayesPosterior_eq_sigmoid x),
    m.binaryBayesBoundary_eq_zero_level,
    fun x v => by rw [hfderiv x, smul_apply, innerSL_apply_apply, smul_eq_mul],
    hexp, fun _ => rfl,
    fun x => by rw [hexp x, hfderiv x]; exact (hspec x).2.1,
    fun x j hj => by rw [hfderiv x]; exact (hspec x).2.2.1 j hj,
    fun x => by rw [hexp x, hfderiv x]; exact (hspec x).2.2.2.1,
    fun x => by rw [hexp x, hfderiv x]; exact (hspec x).2.2.2.2.1,
    fun x u hu => by rw [hfderiv x]; exact (hspec x).2.2.2.2.2 u hu, ?_⟩
  intro x
  rw [m.binaryBayesBoundary_eq_zero_level, Set.mem_ofPred_eq]
  exact argmax_sech_sq_log_iff (by omega) (by linarith [m.binaryMarginGain_pos])
    m.binaryMarginGain_pos hexp m.binarySignedDist_center x

/-- Almost-everywhere recovery variant of `thm_binary_gaussian` (`lem:proper-loss` +
`thm:binary-gaussian`): upgrades `a.e.` agreement under the positive Gaussian mixture density
to pointwise agreement on `ℝ^d` via `pointwise_eq_of_ae_eq_of_pos_density`. -/
theorem thm_binary_gaussian_of_ae {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    {pStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_diff : Differentiable ℝ pStar)
    (hp_ae : pStar =ᵐ[volume.withDensity (fun x => ENNReal.ofReal (m.mixtureDensity x))]
      fun x => m.bayesPosterior x 1) :
    BinaryGaussianProbConclusions m K pStar := by
  have hp_eq : ∀ x, pStar x = m.bayesPosterior x 1 := fun x =>
    pointwise_eq_of_ae_eq_of_pos_density isOpen_univ
      hp_diff.continuous.continuousOn
      m.differentiable_binaryBayesPosterior.continuous.continuousOn
      (mixtureDensity_measurable m) (fun z _ => m.mixtureDensity_pos z) hp_ae x (Set.mem_univ x)
  exact thm_binary_gaussian m K hp_diff hp_eq

end BinaryProbabilityGaussian

/-! ### Proposition `prop:binary-probability` (Section 3.1 & Appendix B) -/

section BinaryProbabilitySignedDistance

/-- Local signed-distance posterior criterion (`prop:binary-probability`, Section 3.1 &
Appendix B): on an open tubular neighborhood `U` where `r ∈ C¹(U)` satisfies `‖∇r(x)‖ = 1`
and `p⋆ = η = σ(α r)` with `α > 0`, the expansion profile `Λ_p(x) = (α/4) sech²(α r(x)/2)`,
FTMLE `λ_p(x)`, and leading singular direction `± ∇r(x)` hold throughout `U`, and every
boundary point `x₀ ∈ U` with `r(x₀) = 0` admitting normal coordinates is a strict normal
FTMLE maximum. -/
theorem prop_binary_probability_local {d : ℕ} (K : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {r η pStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hr_diff : DifferentiableOn ℝ r U)
    (_hp_diff : DifferentiableOn ℝ pStar U)
    {α : ℝ} (hα : 0 < α)
    (hr_unit : ∀ x ∈ U, ‖(fderiv ℝ r x).adjoint 1‖ = 1)
    (hη_eq : ∀ x ∈ U, η x = Real.sigmoid (α * r x))
    (hp_eq : Set.EqOn pStar η U) :
    (∀ x ∈ U, fderiv ℝ pStar x =
      ((α / 4) * (Real.cosh (α * r x / 2))⁻¹ ^ 2) • innerSL ℝ ((fderiv ℝ r x).adjoint 1)) ∧
      (∀ x ∈ U, probExpansion pStar x = (α / 4) * (Real.cosh (α * r x / 2))⁻¹ ^ 2) ∧
      (∀ x ∈ U, probFTMLE K pStar x =
        (1 / ((K + 2 : ℕ) : ℝ)) * Real.log (probExpansion pStar x)) ∧
      (∀ x ∈ U, (fderiv ℝ pStar x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).singularValues 0 =
        probExpansion pStar x) ∧
      (∀ x ∈ U, ∀ j : ℕ, 1 ≤ j →
        (fderiv ℝ pStar x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).singularValues j = 0) ∧
      (∀ x ∈ U, ‖fderiv ℝ pStar x ((fderiv ℝ r x).adjoint 1)‖ = probExpansion pStar x) ∧
      (∀ x ∈ U, ‖fderiv ℝ pStar x (-((fderiv ℝ r x).adjoint 1))‖ = probExpansion pStar x) ∧
      (∀ x₀ ∈ U, r x₀ = 0 →
        (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ,
          x₀ + t • (fderiv ℝ r x₀).adjoint 1 ∈ U ∧
            r (x₀ + t • (fderiv ℝ r x₀).adjoint 1) = t) →
        IsStrictNormalFTMLEMax (probFTMLE K pStar) x₀ ((fderiv ℝ r x₀).adjoint 1)) := by
  have hfderiv : ∀ x ∈ U, fderiv ℝ pStar x =
      ((α / 4) * (Real.cosh (α * r x / 2))⁻¹ ^ 2) • innerSL ℝ ((fderiv ℝ r x).adjoint 1) := by
    intro x hx
    have heqOn : Set.EqOn pStar (fun y => Real.sigmoid (α * r y)) U :=
      fun y hy => (hp_eq hy).trans (hη_eq y hy)
    rw [fderiv_eq_of_eqOn_open hU heqOn hx]
    have hr_at : HasFDerivAt r (innerSL ℝ ((fderiv ℝ r x).adjoint 1)) x := by
      rw [← clm_real_eq_innerSL_adjoint_one (fderiv ℝ r x)]
      exact (hr_diff.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hcomp :=
      (Real.hasDerivAt_sigmoid (α * r x)).comp_hasFDerivAt x (hr_at.const_mul α)
    refine hcomp.fderiv.trans ?_
    rw [sigmoid_mul_one_sub_sigmoid_eq_cosh, smul_smul]
    congr 1
    ring
  have hcoef_pos : ∀ x, 0 < (α / 4) * (Real.cosh (α * r x / 2))⁻¹ ^ 2 := by
    intro x
    have hcosh := Real.cosh_pos (α * r x / 2)
    positivity
  have hspec := fun x (hx : x ∈ U) => rankOneFunctional_spectrum (hcoef_pos x).le (hr_unit x hx)
  have hexp : ∀ x ∈ U, probExpansion pStar x = (α / 4) * (Real.cosh (α * r x / 2))⁻¹ ^ 2 := by
    intro x hx
    change rawExpansion (fderiv ℝ pStar x) = _
    rw [hfderiv x hx]
    exact (hspec x hx).1
  refine ⟨hfderiv, hexp, fun _ _ => rfl,
    fun x hx => by rw [hexp x hx, hfderiv x hx]; exact (hspec x hx).2.1,
    fun x hx j hj => by rw [hfderiv x hx]; exact (hspec x hx).2.2.1 j hj,
    fun x hx => by rw [hexp x hx, hfderiv x hx]; exact (hspec x hx).2.2.2.1,
    fun x hx => by rw [hexp x hx, hfderiv x hx]; exact (hspec x hx).2.2.2.2.1, ?_⟩
  intro x₀ hx₀ hr0 ⟨δ, hδ, hcoord⟩
  refine ⟨δ, hδ, fun t ht ht0 => ?_⟩
  obtain ⟨hmem, hrt⟩ := hcoord t ht
  change ftmle (K + 2) (fderiv ℝ pStar (x₀ + t • (fderiv ℝ r x₀).adjoint 1)) <
    ftmle (K + 2) (fderiv ℝ pStar x₀)
  refine ftmle_lt_ftmle_of_rawExpansion_lt (by omega) ?_ ?_
  · change 0 < probExpansion pStar (x₀ + t • (fderiv ℝ r x₀).adjoint 1)
    rw [hexp _ hmem]
    exact hcoef_pos _
  · change probExpansion pStar (x₀ + t • (fderiv ℝ r x₀).adjoint 1) <
      probExpansion pStar x₀
    rw [hexp _ hmem, hexp x₀ hx₀, hrt, hr0, mul_zero, zero_div, Real.cosh_zero,
      inv_one, one_pow, mul_one]
    have harg : α * t / 2 ≠ 0 := by simp [hα.ne', ht0]
    have hα4 : (0 : ℝ) < α / 4 := by linarith
    nlinarith [inv_cosh_sq_lt_one_of_ne_zero harg]

/-- Global signed-distance posterior characterization (`prop:binary-probability`, Section 3.1 &
Appendix B): when `r ∈ C¹(Ω)` has unit gradient throughout an open domain `Ω`, `p⋆ = η = σ(α r)`
on `Ω` with `α > 0`, and `B⋆ ∩ Ω` is nonempty, `argmax_{x ∈ Ω} λ_p(x) = B⋆ ∩ Ω`. -/
theorem prop_binary_probability_global {d : ℕ} (K : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {r η pStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hr_diff : DifferentiableOn ℝ r Ω)
    (hp_diff : DifferentiableOn ℝ pStar Ω)
    {α : ℝ} (hα : 0 < α)
    (hr_unit : ∀ x ∈ Ω, ‖(fderiv ℝ r x).adjoint 1‖ = 1)
    (hη_eq : ∀ x ∈ Ω, η x = Real.sigmoid (α * r x))
    (hp_eq : Set.EqOn pStar η Ω)
    (hne : (binaryBayesBoundary η ∩ Ω).Nonempty) :
    ∀ x ∈ Ω,
      (∀ y ∈ Ω, probFTMLE K pStar y ≤ probFTMLE K pStar x) ↔
        x ∈ binaryBayesBoundary η ∩ Ω := by
  have hloc := prop_binary_probability_local K hΩ
    hr_diff hp_diff hα hr_unit hη_eq hp_eq
  have hexp : ∀ z : Ω, probExpansion pStar z.1 =
      (α / 4) * (Real.cosh (α * r z.1 / 2))⁻¹ ^ 2 :=
    fun z => hloc.2.1 z.1 z.2
  have hbnd : ∀ z ∈ Ω, z ∈ binaryBayesBoundary η ↔ r z = 0 := by
    intro z hz
    rw [mem_binaryBayesBoundary_iff, hη_eq z hz]
    have hhalf : (1 / (2 : ℝ)) = Real.sigmoid 0 := by norm_num [Real.sigmoid_zero]
    rw [hhalf, Real.sigmoid_inj, mul_eq_zero, or_iff_right hα.ne']
  obtain ⟨x₀, hx₀B, hx₀Ω⟩ := hne
  have hr₀ : r x₀ = 0 := (hbnd x₀ hx₀Ω).mp hx₀B
  intro x hx
  rw [Set.mem_inter_iff, and_iff_left hx, hbnd x hx]
  have hsub := argmax_sech_sq_log_iff (X := Ω) (k := K + 2) (by omega)
    (by linarith) hα hexp (x₀ := ⟨x₀, hx₀Ω⟩) hr₀ ⟨x, hx⟩
  constructor
  · intro hmax
    exact hsub.mp fun y => hmax y.1 y.2
  · intro hrx y hy
    exact hsub.mpr hrx ⟨y, hy⟩

end BinaryProbabilitySignedDistance

/-! ### Theorem `thm:mse-logit` (Section 4.1 & Appendix D) -/

section BinaryMSELogit

/-- Conditional raw-logit MSE risk `η (1 - ℓ)² + (1 - η) (-1 - ℓ)²` for signed labels
`Ŷ = 2Y - 1 ∈ {-1, +1}` (`sec:mse-logit`). -/
def condMSERisk (η ℓ : ℝ) : ℝ :=
  η * (1 - ℓ) ^ 2 + (1 - η) * (-1 - ℓ) ^ 2

/-- Bias-variance decomposition `condMSERisk η ℓ = 4 η (1 - η) + (ℓ - (2 η - 1))²`
(`app:logit-proofs`). -/
theorem condMSERisk_eq (η ℓ : ℝ) :
    condMSERisk η ℓ = 4 * η * (1 - η) + (ℓ - (2 * η - 1)) ^ 2 := by
  unfold condMSERisk
  ring

/-- Conditional MSE risk is uniquely minimized at `ℓ = 2 η - 1 = 𝔼[Ŷ | X = x]`. -/
theorem condMSERisk_ge_self (η ℓ : ℝ) :
    condMSERisk η (2 * η - 1) ≤ condMSERisk η ℓ := by
  rw [condMSERisk_eq, condMSERisk_eq]
  linarith [sq_nonneg (ℓ - (2 * η - 1))]

theorem condMSERisk_eq_self_iff (η ℓ : ℝ) :
    condMSERisk η ℓ = condMSERisk η (2 * η - 1) ↔ ℓ = 2 * η - 1 := by
  rw [condMSERisk_eq, condMSERisk_eq]
  constructor
  · intro h
    have hsq : (ℓ - (2 * η - 1)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    rfl

/-- Conclusions of `thm:mse-logit` for the MSE-optimal binary logit `ℓ^{MSE}(x)`. -/
abbrev BinaryGaussianMSEConclusions {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    (lMSE : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, lMSE x = Real.tanh (m.binaryMarginGain * m.binarySignedDist x / 2)) ∧
    {x | lMSE x = 0} = binaryBayesBoundary (fun x => m.bayesPosterior x 1) ∧
    (∀ x v, fderiv ℝ lMSE x v =
      ((m.binaryMarginGain / 2) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2) *
          inner ℝ m.binaryUnitNormal v) ∧
    (∀ x, logitExpansion lMSE x =
      (m.binaryMarginGain / 2) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2) ∧
    (∀ x, logitFTMLE K lMSE x =
      (1 / ((K + 1 : ℕ) : ℝ)) * Real.log (logitExpansion lMSE x)) ∧
    (∀ x, (fderiv ℝ lMSE x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).singularValues 0 =
      logitExpansion lMSE x) ∧
    (∀ x (j : ℕ), 1 ≤ j →
      (fderiv ℝ lMSE x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).singularValues j = 0) ∧
    (∀ x, ‖fderiv ℝ lMSE x m.binaryUnitNormal‖ = logitExpansion lMSE x) ∧
    (∀ x, ‖fderiv ℝ lMSE x (-m.binaryUnitNormal)‖ = logitExpansion lMSE x) ∧
    (∀ x, (∀ y, logitFTMLE K lMSE y ≤ logitFTMLE K lMSE x) ↔
      x ∈ binaryBayesBoundary (fun z => m.bayesPosterior z 1))

/-- MSE input-to-logit Gaussian classification theorem (`thm:mse-logit`, Section 4.1 &
Appendix D). -/
theorem thm_mse_logit {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    {lMSE : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hl_diff : Differentiable ℝ lMSE)
    (hl_eq : ∀ x, lMSE x = 2 * m.bayesPosterior x 1 - 1) :
    BinaryGaussianMSEConclusions m K lMSE := by
  have hp_fderiv := thm_binary_gaussian_hasFDerivAt m (fun _ => rfl)
  have hfderiv : ∀ x, fderiv ℝ lMSE x =
      ((m.binaryMarginGain / 2) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2) •
          innerSL ℝ m.binaryUnitNormal := by
    intro x
    have hfun : lMSE = fun y => 2 * m.bayesPosterior y 1 - 1 := funext hl_eq
    rw [hfun]
    refine (((hp_fderiv x).const_mul (2 : ℝ)).sub_const (1 : ℝ)).fderiv.trans ?_
    rw [smul_smul]
    congr 1
    ring
  have hcoef_pos : ∀ x, 0 < (m.binaryMarginGain / 2) *
      (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2 := by
    intro x
    have hα := m.binaryMarginGain_pos
    have hcosh := Real.cosh_pos (m.binaryMarginGain * m.binarySignedDist x / 2)
    positivity
  have hspec := fun x => rankOneFunctional_spectrum (hcoef_pos x).le m.norm_binaryUnitNormal
  have hexp : ∀ x, logitExpansion lMSE x =
      (m.binaryMarginGain / 2) *
        (Real.cosh (m.binaryMarginGain * m.binarySignedDist x / 2))⁻¹ ^ 2 := by
    intro x
    change rawExpansion (fderiv ℝ lMSE x) = _
    rw [hfderiv x]
    exact (hspec x).1
  refine ⟨fun x => by rw [hl_eq x, m.binaryBayesPosterior_eq_sigmoid x,
      two_mul_sigmoid_sub_one_eq_tanh],
    ?_, fun x v => by rw [hfderiv x, smul_apply, innerSL_apply_apply, smul_eq_mul],
    hexp, fun _ => rfl,
    fun x => by rw [hexp x, hfderiv x]; exact (hspec x).2.1,
    fun x j hj => by rw [hfderiv x]; exact (hspec x).2.2.1 j hj,
    fun x => by rw [hexp x, hfderiv x]; exact (hspec x).2.2.2.1,
    fun x => by rw [hexp x, hfderiv x]; exact (hspec x).2.2.2.2.1, ?_⟩
  · ext x
    rw [Set.mem_ofPred_eq, mem_binaryBayesBoundary_iff, hl_eq x]
    constructor <;> intro h <;> linarith
  · intro x
    rw [m.binaryBayesBoundary_eq_zero_level, Set.mem_ofPred_eq]
    exact argmax_sech_sq_log_iff (by omega) (by linarith [m.binaryMarginGain_pos])
      m.binaryMarginGain_pos hexp m.binarySignedDist_center x

/-- Almost-everywhere recovery variant of `thm_mse_logit`: upgrades `a.e.` agreement under the
positive Gaussian mixture density to pointwise agreement on `ℝ^d`. -/
theorem thm_mse_logit_of_ae {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    {lMSE : EuclideanSpace ℝ (Fin d) → ℝ}
    (hl_diff : Differentiable ℝ lMSE)
    (hl_ae : lMSE =ᵐ[volume.withDensity (fun x => ENNReal.ofReal (m.mixtureDensity x))]
      fun x => 2 * m.bayesPosterior x 1 - 1) :
    BinaryGaussianMSEConclusions m K lMSE := by
  have hcont_rhs : Continuous (fun x => 2 * m.bayesPosterior x 1 - 1) :=
    (continuous_const.mul m.differentiable_binaryBayesPosterior.continuous).sub continuous_const
  have hl_eq : ∀ x, lMSE x = 2 * m.bayesPosterior x 1 - 1 := fun x =>
    pointwise_eq_of_ae_eq_of_pos_density isOpen_univ
      hl_diff.continuous.continuousOn hcont_rhs.continuousOn
      (mixtureDensity_measurable m) (fun z _ => m.mixtureDensity_pos z) hl_ae x (Set.mem_univ x)
  exact thm_mse_logit m K hl_diff hl_eq

end BinaryMSELogit

/-! ### Corollary `cor:ce-logit-constant` (Section 4.2 & Appendix D) -/

section BinaryCELogit

/-- Conclusions of `cor:ce-logit-constant` for the cross-entropy binary logit `ℓ^{CE}(x)`. -/
abbrev BinaryGaussianCEConclusions {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    (lCE : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, lCE x = Real.log (m.bayesPosterior x 1 / (1 - m.bayesPosterior x 1))) ∧
    (∀ x, lCE x = m.binaryMarginGain * m.binarySignedDist x) ∧
    {x | lCE x = 0} = binaryBayesBoundary (fun x => m.bayesPosterior x 1) ∧
    (∀ x v, fderiv ℝ lCE x v = m.binaryMarginGain * inner ℝ m.binaryUnitNormal v) ∧
    (∀ x, logitExpansion lCE x = m.binaryMarginGain) ∧
    (∀ x, logitFTMLE K lCE x = Real.log m.binaryMarginGain / ((K + 1 : ℕ) : ℝ)) ∧
    (∀ x, (fderiv ℝ lCE x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).singularValues 0 =
      logitExpansion lCE x) ∧
    (∀ x (j : ℕ), 1 ≤ j →
      (fderiv ℝ lCE x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).singularValues j = 0) ∧
    (∀ x, ‖fderiv ℝ lCE x m.binaryUnitNormal‖ = logitExpansion lCE x) ∧
    (∀ x, ‖fderiv ℝ lCE x (-m.binaryUnitNormal)‖ = logitExpansion lCE x) ∧
    (∀ x y, logitFTMLE K lCE x = logitFTMLE K lCE y)

/-- Cross-entropy binary logit corollary (`cor:ce-logit-constant`, Section 4.2 & Appendix D). -/
theorem cor_ce_logit_constant {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    {lCE : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hl_diff : Differentiable ℝ lCE)
    (hl_eq : ∀ x, Real.sigmoid (lCE x) = m.bayesPosterior x 1) :
    BinaryGaussianCEConclusions m K lCE := by
  have hl_lin : ∀ x, lCE x = m.binaryMarginGain * m.binarySignedDist x := fun x =>
    Real.sigmoid_injective ((hl_eq x).trans (m.binaryBayesPosterior_eq_sigmoid x))
  have hfderiv : ∀ x, fderiv ℝ lCE x = m.binaryMarginGain • innerSL ℝ m.binaryUnitNormal := by
    intro x
    have hfun : lCE = fun y => m.binaryMarginGain * m.binarySignedDist y := funext hl_lin
    rw [hfun]
    exact ((m.hasFDerivAt_binarySignedDist x).const_mul m.binaryMarginGain).fderiv
  have hspec := rankOneFunctional_spectrum m.binaryMarginGain_pos.le m.norm_binaryUnitNormal
  have hexp : ∀ x, logitExpansion lCE x = m.binaryMarginGain := by
    intro x
    change rawExpansion (fderiv ℝ lCE x) = _
    rw [hfderiv x]
    exact hspec.1
  have hftmle : ∀ x, logitFTMLE K lCE x = Real.log m.binaryMarginGain / ((K + 1 : ℕ) : ℝ) := by
    intro x
    change (1 / ((K + 1 : ℕ) : ℝ)) * Real.log (logitExpansion lCE x) = _
    rw [hexp x, one_div_mul_eq_div]
  refine ⟨fun x => by rw [hl_lin x, m.binaryBayesPosterior_eq_sigmoid x,
      Real.log_sigmoid_div_one_sub],
    hl_lin, ?_,
    fun x v => by rw [hfderiv x, smul_apply, innerSL_apply_apply, smul_eq_mul],
    hexp, hftmle,
    fun x => by rw [hexp x, hfderiv x]; exact hspec.2.1,
    fun x j hj => by rw [hfderiv x]; exact hspec.2.2.1 j hj,
    fun x => by rw [hexp x, hfderiv x]; exact hspec.2.2.2.1,
    fun x => by rw [hexp x, hfderiv x]; exact hspec.2.2.2.2.1,
    fun x y => by rw [hftmle x, hftmle y]⟩
  ext x
  simp only [Set.mem_ofPred_eq, m.binaryBayesBoundary_eq_zero_level, hl_lin x, mul_eq_zero,
    or_iff_right m.binaryMarginGain_pos.ne']

/-- Almost-everywhere recovery variant of `cor_ce_logit_constant`: upgrades `a.e.` agreement
`σ(ℓ^{CE}(x)) = η(x)` under the positive Gaussian mixture density to pointwise agreement. -/
theorem cor_ce_logit_constant_of_ae {d : ℕ} (m : EqualPriorGaussianModel 2 d) (K : ℕ)
    {lCE : EuclideanSpace ℝ (Fin d) → ℝ}
    (hl_diff : Differentiable ℝ lCE)
    (hl_ae : (fun x => Real.sigmoid (lCE x)) =ᵐ[volume.withDensity
      (fun x => ENNReal.ofReal (m.mixtureDensity x))] fun x => m.bayesPosterior x 1) :
    BinaryGaussianCEConclusions m K lCE := by
  have hcont_lhs : Continuous (fun x => Real.sigmoid (lCE x)) := hl_diff.sigmoid.continuous
  have hl_eq : ∀ x, Real.sigmoid (lCE x) = m.bayesPosterior x 1 := fun x =>
    pointwise_eq_of_ae_eq_of_pos_density isOpen_univ
      hcont_lhs.continuousOn m.differentiable_binaryBayesPosterior.continuous.continuousOn
      (mixtureDensity_measurable m) (fun z _ => m.mixtureDensity_pos z) hl_ae x (Set.mem_univ x)
  exact cor_ce_logit_constant m K hl_diff hl_eq

end BinaryCELogit

end Papers.arxiv_2609_39190
