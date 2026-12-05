module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2609_27192.PlanarProjection

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Great-Circle Fourier Modes and Parity of Homogeneous Polynomials

This module formalizes great-circle parametrizations, circle Fourier coefficients, trigonometric
polynomials, and the mode-parity theorem for homogeneous polynomials restricted to great circles
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_27192.greatCircleVec`, `Papers.arxiv_2609_27192.greatCirclePoint`,
  `Papers.arxiv_2609_27192.circleFourierCoeff`, `Papers.arxiv_2609_27192.IsTrigPolyOfDeg`,
  `Papers.arxiv_2609_27192.IsRealTrigPolyOfDeg`,
  `Papers.arxiv_2609_27192.circleFourierCoeff_eq_fourierCoeff`: great-circle parametrizations,
  circle Fourier coefficients, trigonometric polynomials, and the bridge to
  `AddCircle (2 * Real.pi)`.
- `Papers.arxiv_2609_27192.eval_greatCircleVec_parity`,
  `Papers.arxiv_2609_27192.circleFourierCoeff_eval_greatCircleVec_eq_zero`: restriction of a
  homogeneous degree-$\ell$ polynomial in `MvPolynomial (Fin n) ℝ` to a great circle is a real
  trigonometric polynomial of degree $\ell$ supported solely on modes $j \equiv \ell \pmod 2$.

## Source correspondence

Formalizes `RotTransSC2_revised.tex` (`arXiv:2609.27192v1`):
- `\label{lpM2}`, `\label{lem:parity}` (lines 210–221, 288–320, 685–711).
-/

public section

open scoped Matrix RealInnerProductSpace InnerProductSpace Pointwise Topology ComplexConjugate
open MeasureTheory Metric Set

namespace Papers.arxiv_2609_27192

open LinearIsometryEquiv ConvexBody

/-! ### Great Circles, Circle Fourier Coefficients, and Parity Lemma -/

section GreatCircleFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parametrized ambient great-circle vector $\cos\theta \, e_1 + \sin\theta \, e_2$ in `E`. -/
noncomputable def greatCircleVec (e₁ e₂ : E) (θ : ℝ) : E :=
  Real.cos θ • e₁ + Real.sin θ • e₂

/-- Definitional unfolding of `greatCircleVec`. -/
theorem greatCircleVec_def (e₁ e₂ : E) (θ : ℝ) :
    greatCircleVec e₁ e₂ θ = Real.cos θ • e₁ + Real.sin θ • e₂ := (rfl)

/-- `greatCircleVec e₁ e₂ θ` has norm `1` whenever `e₁, e₂` are orthonormal unit vectors. -/
@[simp, grind =]
theorem norm_greatCircleVec {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) :
    ‖greatCircleVec e₁ e₂ θ‖ = 1 := by
  have h₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rwa [real_inner_comm]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [h₁]
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by simp [h₂]
  have hsq : ‖greatCircleVec e₁ e₂ θ‖ ^ 2 = 1 := by
    rw [greatCircleVec_def, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h11, h22, h₁₂, h₂₁]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (greatCircleVec e₁ e₂ θ)]

/-- Continuity of `θ ↦ greatCircleVec e₁ e₂ θ`. -/
@[continuity, fun_prop]
theorem continuous_greatCircleVec (e₁ e₂ : E) : Continuous (greatCircleVec e₁ e₂) :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

/-- $2\pi$-periodicity of `greatCircleVec e₁ e₂`. -/
theorem greatCircleVec_periodic (e₁ e₂ : E) :
    Function.Periodic (greatCircleVec e₁ e₂) (2 * Real.pi) := fun θ ↦ by
  simp [greatCircleVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Parametrized point on the unit sphere `Metric.sphere (0 : E) 1` traced by an orthonormal pair
`(e₁, e₂)`. -/
noncomputable def greatCirclePoint {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) : Metric.sphere (0 : E) 1 :=
  ⟨greatCircleVec e₁ e₂ θ, mem_sphere_zero_iff_norm.mpr (norm_greatCircleVec h₁ h₂ h₁₂ θ)⟩

/-- Definitional unfolding of `greatCirclePoint`. -/
theorem greatCirclePoint_def {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) :
    greatCirclePoint h₁ h₂ h₁₂ θ =
      ⟨greatCircleVec e₁ e₂ θ, mem_sphere_zero_iff_norm.mpr (norm_greatCircleVec h₁ h₂ h₁₂ θ)⟩ :=
  (rfl)

/-- Coercing `greatCirclePoint h₁ h₂ h₁₂ θ` to `E` gives `greatCircleVec e₁ e₂ θ`. -/
@[simp, grind =]
theorem coe_greatCirclePoint {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) :
    (greatCirclePoint h₁ h₂ h₁₂ θ : E) = greatCircleVec e₁ e₂ θ := (rfl)

/-- Continuity of `θ ↦ greatCirclePoint h₁ h₂ h₁₂ θ`. -/
@[continuity, fun_prop]
theorem continuous_greatCirclePoint {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) : Continuous (greatCirclePoint h₁ h₂ h₁₂) :=
  (continuous_greatCircleVec e₁ e₂).subtype_mk _

/-- $2\pi$-periodicity of `greatCirclePoint h₁ h₂ h₁₂`. -/
theorem greatCirclePoint_periodic {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) : Function.Periodic (greatCirclePoint h₁ h₂ h₁₂) (2 * Real.pi) :=
  fun θ ↦ Subtype.ext (greatCircleVec_periodic e₁ e₂ θ)

/-- The $m$-th Fourier coefficient
$\widehat{g}(m) = \frac{1}{2\pi}\int_0^{2\pi} g(\theta) e^{-i m \theta}\,d\theta$
of a function $g \colon \mathbb{R} \to \mathbb{C}$. -/
noncomputable def circleFourierCoeff (g : ℝ → ℂ) (m : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `circleFourierCoeff`. -/
theorem circleFourierCoeff_def (g : ℝ → ℂ) (m : ℤ) :
    circleFourierCoeff g m =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) :=
  (rfl)

/-- A function $g \colon \mathbb{R} \to \mathbb{C}$ is a complex trigonometric polynomial of degree
at most $\ell$ if $g(\theta) = \sum_{j = -\ell}^{\ell} a_j e^{i j \theta}$ for some
$a_j \in \mathbb{C}$. -/
def IsTrigPolyOfDeg (g : ℝ → ℂ) (ℓ : ℕ) : Prop :=
  ∃ a : ℤ → ℂ, ∀ θ : ℝ,
    g θ = ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      a j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `IsTrigPolyOfDeg`. -/
theorem isTrigPolyOfDeg_def (g : ℝ → ℂ) (ℓ : ℕ) :
    IsTrigPolyOfDeg g ℓ ↔ ∃ a : ℤ → ℂ, ∀ θ : ℝ,
      g θ = ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        a j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) :=
  Iff.rfl

/-- Characterization of `IsTrigPolyOfDeg`. -/
@[simp, grind =]
theorem isTrigPolyOfDeg_iff {g : ℝ → ℂ} {ℓ : ℕ} :
    IsTrigPolyOfDeg g ℓ ↔ ∃ a : ℤ → ℂ, ∀ θ : ℝ,
      g θ = ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        a j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) :=
  Iff.rfl

/-- A function $g \colon \mathbb{R} \to \mathbb{R}$ is a real trigonometric polynomial of degree
at most $\ell$ if $g(\theta) = \sum_{j = 0}^{\ell} (b_j \cos(j\theta) + c_j \sin(j\theta))$ for
some real coefficients $b_j, c_j \in \mathbb{R}$. -/
def IsRealTrigPolyOfDeg (g : ℝ → ℝ) (ℓ : ℕ) : Prop :=
  ∃ b c : ℕ → ℝ, ∀ θ : ℝ,
    g θ = ∑ j ∈ Finset.range (ℓ + 1), (b j * Real.cos (j * θ) + c j * Real.sin (j * θ))

/-- Definitional unfolding of `IsRealTrigPolyOfDeg`. -/
theorem isRealTrigPolyOfDeg_def (g : ℝ → ℝ) (ℓ : ℕ) :
    IsRealTrigPolyOfDeg g ℓ ↔ ∃ b c : ℕ → ℝ, ∀ θ : ℝ,
      g θ = ∑ j ∈ Finset.range (ℓ + 1), (b j * Real.cos (j * θ) + c j * Real.sin (j * θ)) :=
  Iff.rfl

/-- Characterization of `IsRealTrigPolyOfDeg`. -/
@[simp, grind =]
theorem isRealTrigPolyOfDeg_iff {g : ℝ → ℝ} {ℓ : ℕ} :
    IsRealTrigPolyOfDeg g ℓ ↔ ∃ b c : ℕ → ℝ, ∀ θ : ℝ,
      g θ = ∑ j ∈ Finset.range (ℓ + 1), (b j * Real.cos (j * θ) + c j * Real.sin (j * θ)) :=
  Iff.rfl

private lemma fourier_two_pi_coe_eq (m : ℤ) (θ : ℝ) :
    @fourier (2 * Real.pi) m (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

private lemma intervalIntegral_exp_I_mul_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right (fun h ↦ absurd h hk)]
    have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((Complex.I * (k : ℂ)) * (θ : ℂ)) =
        (Complex.exp ((Complex.I * (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) -
          Complex.exp ((Complex.I * (k : ℂ)) * ((0 : ℝ) : ℂ))) / (Complex.I * (k : ℂ)) :=
      integral_exp_mul_complex hc
    have hfn : (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
        fun θ : ℝ ↦ Complex.exp ((Complex.I * (k : ℂ)) * (θ : ℂ)) :=
      funext fun θ ↦ by rw [mul_assoc]
    have h2pi : Complex.exp ((Complex.I * (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (Complex.I * (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hfn, hint, h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- Bridge identifying `circleFourierCoeff g m` with `fourierCoeff` on `AddCircle (2 * Real.pi)`
for any $2\pi$-periodic function `g : ℝ → ℂ`. -/
theorem circleFourierCoeff_eq_fourierCoeff {g : ℝ → ℂ} (hg : Function.Periodic g (2 * Real.pi))
    (m : ℤ) :
    circleFourierCoeff g m =
      @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _
        (hg.lift : AddCircle (2 * Real.pi) → ℂ) m := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [circleFourierCoeff_def, fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
  have hsc : ((1 / (2 * Real.pi) : ℝ) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        @fourier (2 * Real.pi) (-m) (θ : AddCircle (2 * Real.pi)) •
          hg.lift (θ : AddCircle (2 * Real.pi))) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    rw [Complex.real_smul, one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [smul_eq_mul, fourier_two_pi_coe_eq, hg.lift_coe, mul_comm]
    congr 2
    push_cast
    ring
  exact hsc.symm

/-- Bridge to a continuous map on `AddCircle (2 * Real.pi)` for continuous $2\pi$-periodic
functions `g : ℝ → ℂ`. -/
noncomputable def periodicToAddCircleMap {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun := hg_per.lift
  continuous_toFun := continuous_coinduced_dom.mpr hg_cont

/-- Uniqueness of circle Fourier coefficients for continuous $2\pi$-periodic functions. -/
theorem eq_zero_of_forall_circleFourierCoeff_eq_zero {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) (h : ∀ m : ℤ, circleFourierCoeff g m = 0) :
    ∀ θ : ℝ, g θ = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * Real.pi), ℂ) := periodicToAddCircleMap hg_cont hg_per
  have hF0 : F = 0 := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F fun m ↦ by
    change fourierCoeff (hg_per.lift : AddCircle (2 * Real.pi) → ℂ) m = 0
    rw [← circleFourierCoeff_eq_fourierCoeff hg_per m]
    exact h m
  intro θ
  have hθ := DFunLike.congr_fun hF0 (θ : AddCircle (2 * Real.pi))
  simpa [F, periodicToAddCircleMap] using hθ

/-- Linearity of `circleFourierCoeff` under addition of continuous functions. -/
theorem circleFourierCoeff_add {g₁ g₂ : ℝ → ℂ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (m : ℤ) :
    circleFourierCoeff (fun θ ↦ g₁ θ + g₂ θ) m =
      circleFourierCoeff g₁ m + circleFourierCoeff g₂ m := by
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ g₁ θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
    (hg₁.mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ g₂ θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
    (hg₂.mul (by fun_prop)).intervalIntegrable _ _
  simp only [circleFourierCoeff_def, add_mul]
  rw [intervalIntegral.integral_add hint1 hint2, mul_add]

/-- Linearity of `circleFourierCoeff` under scalar multiplication. -/
theorem circleFourierCoeff_const_mul (c : ℂ) (g : ℝ → ℂ) (m : ℤ) :
    circleFourierCoeff (fun θ ↦ c * g θ) m = c * circleFourierCoeff g m := by
  simp only [circleFourierCoeff_def, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- Linearity of `circleFourierCoeff` under finite sums of continuous functions. -/
theorem circleFourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, Continuous (g i)) (m : ℤ) :
    circleFourierCoeff (fun θ ↦ ∑ i ∈ s, g i θ) m =
      ∑ i ∈ s, circleFourierCoeff (g i) m := by
  classical
  have hsum_cont_of : ∀ (t : Finset ι), (∀ i ∈ t, Continuous (g i)) →
      Continuous (fun θ ↦ ∑ i ∈ t, g i θ) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert b t hb ihs =>
      have ht_cont : Continuous (fun θ ↦ ∑ i ∈ t, g i θ) :=
        ihs fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have hb_cont : Continuous (g b) := ht b (Finset.mem_insert_self b t)
      have hsum_eq : (fun θ ↦ ∑ i ∈ insert b t, g i θ) = fun θ ↦ g b θ + ∑ i ∈ t, g i θ := by
        ext θ; rw [Finset.sum_insert hb]
      rw [hsum_eq]
      exact hb_cont.add ht_cont
  induction s using Finset.induction_on with
  | empty => simp [circleFourierCoeff_def]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_cont : Continuous (g a) := hg a (Finset.mem_insert_self a s)
    have hs_cont : ∀ i ∈ s, Continuous (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [circleFourierCoeff_add ha_cont (hsum_cont_of s hs_cont) m, ih hs_cont]

/-- Shifting the argument of a $2\pi$-periodic function by $\alpha$ multiplies its $m$-th Fourier
coefficient by $e^{i m \alpha}$. -/
theorem circleFourierCoeff_shift {g : ℝ → ℂ} (hg : Function.Periodic g (2 * Real.pi))
    (α : ℝ) (m : ℤ) :
    circleFourierCoeff (fun θ ↦ g (θ + α)) m =
      Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) * circleFourierCoeff g m := by
  rw [circleFourierCoeff_def, circleFourierCoeff_def]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ g θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [hg θ]
    congr 1
    have hadd : -Complex.I * (m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (m : ℂ) * (θ : ℂ) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq 0 α
  rw [zero_add] at hshift
  have hint_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + α) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + α) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
        = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
              (g (θ + α) * Complex.exp (-Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ))) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          have hexp : Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ)) =
              Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc g (θ + α) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
              = g (θ + α) * (Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
                  Complex.exp (-Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ))) := by rw [hexp]
            _ = Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
                  (g (θ + α) * Complex.exp (-Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ))) := by ring
      _ = Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              g (θ + α) * Complex.exp (-Complex.I * (m : ℂ) * ((θ + α : ℝ) : ℂ)) :=
          intervalIntegral.integral_const_mul _ _
      _ = Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
            ∫ θ in (0 + α)..(2 * Real.pi + α),
              g θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
          congr 1
          exact intervalIntegral.integral_comp_add_right
            (fun θ ↦ g θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) α
      _ = Complex.exp (Complex.I * (m : ℂ) * (α : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              g θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
          rw [zero_add, add_comm (2 * Real.pi) α, hshift]
  rw [hint_eq]
  ring

/-- Reversing the orientation `θ ↦ -θ` on a $2\pi$-periodic function negates the Fourier mode. -/
theorem circleFourierCoeff_neg_arg {g : ℝ → ℂ} (hg : Function.Periodic g (2 * Real.pi))
    (m : ℤ) :
    circleFourierCoeff (fun θ ↦ g (-θ)) m = circleFourierCoeff g (-m) := by
  rw [circleFourierCoeff_def, circleFourierCoeff_def]
  congr 1
  have hper : Function.Periodic
      (fun θ : ℝ ↦ g θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [hg θ]
    congr 1
    have hadd : Complex.I * (m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (m : ℂ) * (θ : ℂ) + (m : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  have hshift' : ∫ u in (-(2 * Real.pi))..0,
      g u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        g u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) := by
    rw [neg_add_cancel, zero_add] at hshift
    exact hshift
  have heq_neg : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g (-θ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
      ∫ u in (-(2 * Real.pi))..0, g u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun u ↦ g u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [neg_zero] at hcomp
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g (-θ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
        = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            g (-θ) * Complex.exp (Complex.I * (m : ℂ) * ((-θ : ℝ) : ℂ)) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          congr 2
          push_cast
          ring
      _ = ∫ u in (-(2 * Real.pi))..0, g u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) := hcomp
  rw [heq_neg, hshift']
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 2
  push_cast
  ring

/-- Circle Fourier coefficient of an exponential mode $e^{i k \theta}$. -/
theorem circleFourierCoeff_exp (k m : ℤ) :
    circleFourierCoeff (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) m =
      if m = k then 1 else 0 := by
  rw [circleFourierCoeff_def]
  have heq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq, intervalIntegral_exp_I_mul_int (k - m)]
  by_cases hmk : m = k
  · subst hmk
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ hpi]
  · have hkm : k - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmk)
    rw [ite_eq_right hkm, ite_eq_right hmk, mul_zero]

/-- Circle Fourier coefficient of $\theta \mapsto \cos(k\theta)$ for $k \in \mathbb{N}$. -/
theorem circleFourierCoeff_cos (k : ℕ) (m : ℤ) :
    circleFourierCoeff (fun θ : ℝ ↦ (Real.cos (k * θ) : ℂ)) m =
      if (m = (k : ℤ) ∨ m = -(k : ℤ)) then (if k = 0 then 1 else (1 / 2 : ℂ)) else 0 := by
  have hcos : (fun θ : ℝ ↦ (Real.cos (k * θ) : ℂ)) =
      fun θ : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    funext θ
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) =
        Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    have h3 : (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) +
        Complex.exp (-(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) / 2 =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ : ℂ)) +
          (1 / 2 : ℂ) * Complex.exp (Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [h1, h2]; ring
    simpa [Complex.ofReal_mul] using h3
  rw [hcos, circleFourierCoeff_add (by fun_prop) (by fun_prop), circleFourierCoeff_const_mul,
    circleFourierCoeff_const_mul, circleFourierCoeff_exp (k : ℤ) m,
    circleFourierCoeff_exp (-(k : ℤ)) m]
  by_cases hk : k = 0
  · subst hk
    by_cases hm : m = 0
    · subst hm; norm_num
    · simp [hm]
  · have hkne : (k : ℤ) ≠ -(k : ℤ) := by omega
    by_cases hmk : m = (k : ℤ)
    · subst hmk; simp [hk, hkne]
    · by_cases hmneg : m = -(k : ℤ)
      · subst hmneg; simp [hk, hkne.symm]
      · simp [hmk, hmneg]

/-- Circle Fourier coefficient of $\theta \mapsto \sin(k\theta)$ for $k \in \mathbb{N}$. -/
theorem circleFourierCoeff_sin (k : ℕ) (m : ℤ) :
    circleFourierCoeff (fun θ : ℝ ↦ (Real.sin (k * θ) : ℂ)) m =
      if m = (k : ℤ) then (if k = 0 then 0 else -Complex.I / 2)
      else if m = -(k : ℤ) then (if k = 0 then 0 else Complex.I / 2) else 0 := by
  have hsin : (fun θ : ℝ ↦ (Real.sin (k * θ) : ℂ)) =
      fun θ : ℝ ↦ (-Complex.I / 2 : ℂ) * Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ : ℂ)) +
        (Complex.I / 2 : ℂ) * Complex.exp (Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    funext θ
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) =
        Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    have h3 : (Complex.exp (-(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)) * Complex.I / 2 =
        (-Complex.I / 2 : ℂ) * Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ : ℂ)) +
          (Complex.I / 2 : ℂ) * Complex.exp (Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [h1, h2]; ring
    simpa [Complex.ofReal_mul] using h3
  rw [hsin, circleFourierCoeff_add (by fun_prop) (by fun_prop), circleFourierCoeff_const_mul,
    circleFourierCoeff_const_mul, circleFourierCoeff_exp (k : ℤ) m,
    circleFourierCoeff_exp (-(k : ℤ)) m]
  by_cases hk : k = 0
  · subst hk
    by_cases hm : m = 0
    · subst hm; simp; ring
    · simp [hm]
  · have hkne : (k : ℤ) ≠ -(k : ℤ) := by omega
    by_cases hmk : m = (k : ℤ)
    · subst hmk; simp [hk, hkne]
    · by_cases hmneg : m = -(k : ℤ)
      · subst hmneg; simp [hk, hkne.symm]
      · simp [hmk, hmneg]

/-- Circle Fourier coefficient of a real linear combination `b * cos θ + c * sin θ` vanishes for
every mode `m ∉ ({1, -1} : Set ℤ)`. -/
theorem circleFourierCoeff_first_harmonic (b c : ℝ) {m : ℤ} (hm1 : m ≠ 1) (hmneg1 : m ≠ -1) :
    circleFourierCoeff (fun θ : ℝ ↦ ((b * Real.cos θ + c * Real.sin θ : ℝ) : ℂ)) m = 0 := by
  have hfn : (fun θ : ℝ ↦ ((b * Real.cos θ + c * Real.sin θ : ℝ) : ℂ)) =
      fun θ : ℝ ↦ (b : ℂ) * (Real.cos ((1 : ℕ) * θ) : ℂ) +
        (c : ℂ) * (Real.sin ((1 : ℕ) * θ) : ℂ) := by
    funext θ; simp
  rw [hfn, circleFourierCoeff_add (by fun_prop) (by fun_prop), circleFourierCoeff_const_mul,
    circleFourierCoeff_const_mul, circleFourierCoeff_cos 1 m, circleFourierCoeff_sin 1 m]
  simp [hm1, hmneg1]

private lemma exp_trig_power_expansion (r s : ℕ) :
    ∃ c : ℤ → ℂ,
      (∀ m : ℤ, (r + s < m.natAbs ∨ ¬ (m ≡ ((r + s : ℕ) : ℤ) [ZMOD 2])) → c m = 0) ∧
      ∀ θ : ℝ, ((Real.cos θ : ℂ) ^ r * (Real.sin θ : ℂ) ^ s) =
        ∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
          c m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  let coeffPair : ℕ → ℕ → ℂ := fun j k ↦
    ((r.choose j : ℂ) * (1 / 2 : ℂ) ^ r) *
      ((s.choose k : ℂ) * (-Complex.I / 2 : ℂ) ^ k * (Complex.I / 2 : ℂ) ^ (s - k))
  let freqPair : ℕ → ℕ → ℤ := fun j k ↦ 2 * ((j + k : ℕ) : ℤ) - ((r + s : ℕ) : ℤ)
  let c : ℤ → ℂ := fun m ↦
    ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (s + 1),
      if freqPair j k = m then coeffPair j k else 0
  refine ⟨c, ?_, fun θ ↦ ?_⟩
  · intro m hm
    dsimp only [c]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hfreq
    · exfalso
      rcases hm with hlt | hmod
      · have hbd : (freqPair j k).natAbs ≤ r + s := by
          dsimp only [freqPair]
          omega
        omega
      · apply hmod
        rw [← hfreq]
        dsimp only [freqPair, Int.ModEq]
        omega
    · rfl
  · have hcos_id : (Real.cos θ : ℂ) =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
          (1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    have hsin_id : (Real.sin θ : ℂ) =
        (-Complex.I / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
          (Complex.I / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [Complex.ofReal_sin, Complex.sin]; ring_nf
    have hcos_bin : ((1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ r =
        ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : ℂ) * (1 / 2 : ℂ) ^ r) *
            Complex.exp (Complex.I * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp_mul : Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (((r - j : ℕ) : ℂ) * (-Complex.I * (θ : ℂ))) =
          Complex.exp (Complex.I * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        rw [Nat.cast_sub hjr]
        push_cast
        ring
      have hpow : (1 / 2 : ℂ) ^ j * (1 / 2 : ℂ) ^ (r - j) = (1 / 2 : ℂ) ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hjr]
      calc ((1 / 2 : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ)))) *
            ((1 / 2 : ℂ) ^ (r - j) * Complex.exp (((r - j : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)))) *
              (r.choose j : ℂ)
          = (r.choose j : ℂ) * ((1 / 2 : ℂ) ^ j * (1 / 2 : ℂ) ^ (r - j)) *
              (Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
                Complex.exp (((r - j : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)))) := by ring
        _ = ((r.choose j : ℂ) * (1 / 2 : ℂ) ^ r) *
              Complex.exp (Complex.I * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
            rw [hpow, hexp_mul]
    have hsin_bin : ((-Complex.I / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        (Complex.I / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ s =
        ∑ k ∈ Finset.range (s + 1),
          ((s.choose k : ℂ) * (-Complex.I / 2 : ℂ) ^ k * (Complex.I / 2 : ℂ) ^ (s - k)) *
            Complex.exp (Complex.I * ((2 * (k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp_mul : Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (((s - k : ℕ) : ℂ) * (-Complex.I * (θ : ℂ))) =
          Complex.exp (Complex.I * ((2 * (k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        rw [Nat.cast_sub hks]
        push_cast
        ring
      calc ((-Complex.I / 2 : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ)))) *
            ((Complex.I / 2 : ℂ) ^ (s - k) *
              Complex.exp (((s - k : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)))) *
              (s.choose k : ℂ)
          = ((s.choose k : ℂ) * (-Complex.I / 2 : ℂ) ^ k * (Complex.I / 2 : ℂ) ^ (s - k)) *
              (Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
                Complex.exp (((s - k : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)))) := by ring
        _ = ((s.choose k : ℂ) * (-Complex.I / 2 : ℂ) ^ k * (Complex.I / 2 : ℂ) ^ (s - k)) *
              Complex.exp (Complex.I * ((2 * (k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
            rw [hexp_mul]
    rw [hcos_id, hsin_id, hcos_bin, hsin_bin, Finset.sum_mul_sum]
    have hprod_eq :
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (s + 1),
          ((r.choose j : ℂ) * (1 / 2 : ℂ) ^ r *
            Complex.exp (Complex.I * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
          ((s.choose k : ℂ) * (-Complex.I / 2 : ℂ) ^ k * (Complex.I / 2 : ℂ) ^ (s - k) *
            Complex.exp (Complex.I * ((2 * (k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (s + 1),
          coeffPair j k * Complex.exp (Complex.I * (freqPair j k : ℂ) * (θ : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Complex.exp (Complex.I * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * ((2 * (k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (freqPair j k : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp only [freqPair]
        push_cast
        ring
      calc ((r.choose j : ℂ) * (1 / 2 : ℂ) ^ r *
              Complex.exp (Complex.I * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
            ((s.choose k : ℂ) * (-Complex.I / 2 : ℂ) ^ k * (Complex.I / 2 : ℂ) ^ (s - k) *
              Complex.exp (Complex.I * ((2 * (k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
          = coeffPair j k *
              (Complex.exp (Complex.I * ((2 * (j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
                Complex.exp (Complex.I * ((2 * (k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
              dsimp only [coeffPair]; ring
        _ = coeffPair j k * Complex.exp (Complex.I * (freqPair j k : ℂ) * (θ : ℂ)) := by rw [hexp]
    rw [hprod_eq]
    have hsplit : ∀ j ∈ Finset.range (r + 1), ∀ k ∈ Finset.range (s + 1),
        coeffPair j k * Complex.exp (Complex.I * (freqPair j k : ℂ) * (θ : ℂ)) =
        ∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
          (if freqPair j k = m then coeffPair j k else 0) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
      intro j hj k hk
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmem : freqPair j k ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ) := by
        rw [Finset.mem_Icc]
        dsimp only [freqPair]
        omega
      have hsum_ite : (∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
          if m = freqPair j k then coeffPair j k * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
          else 0) = coeffPair j k * Complex.exp (Complex.I * (freqPair j k : ℂ) * (θ : ℂ)) := by
        rw [Finset.sum_ite_eq', ite_eq_left hmem]
      rw [← hsum_ite]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hfm : freqPair j k = m
      · rw [ite_eq_left hfm, ite_eq_left hfm.symm]
      · rw [ite_eq_right hfm, ite_eq_right (Ne.symm hfm), zero_mul]
    calc ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (s + 1),
          coeffPair j k * Complex.exp (Complex.I * (freqPair j k : ℂ) * (θ : ℂ))
        = ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (s + 1),
            ∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
              (if freqPair j k = m then coeffPair j k else 0) *
                Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) :=
          Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ hsplit j hj k hk
      _ = ∑ j ∈ Finset.range (r + 1),
            ∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
              ∑ k ∈ Finset.range (s + 1),
                (if freqPair j k = m then coeffPair j k else 0) *
                  Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
            ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (s + 1),
              (if freqPair j k = m then coeffPair j k else 0) *
                Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) :=
          Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
            c m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [c, Finset.sum_mul]

private lemma exp_trig_power_real_expansion (r s : ℕ) :
    ∃ b c : ℕ → ℝ,
      (∀ j : ℕ, (r + s < j ∨ ¬ (j ≡ r + s [MOD 2])) → b j = 0 ∧ c j = 0) ∧
      ∀ θ : ℝ, Real.cos θ ^ r * Real.sin θ ^ s =
        ∑ j ∈ Finset.range (r + s + 1), (b j * Real.cos (j * θ) + c j * Real.sin (j * θ)) := by
  obtain ⟨a, ha_supp, ha_eq⟩ := exp_trig_power_expansion r s
  let b : ℕ → ℝ := fun j ↦
    if r + s < j ∨ ¬ (j ≡ r + s [MOD 2]) then 0
    else if j = 0 then (a 0).re else (a j + a (-(j : ℤ))).re
  let c : ℕ → ℝ := fun j ↦
    if r + s < j ∨ ¬ (j ≡ r + s [MOD 2]) then 0
    else if j = 0 then 0 else (a (-(j : ℤ)) - a j).im
  refine ⟨b, c, fun j hj ↦ ?_, fun θ ↦ ?_⟩
  · simp [b, c, hj]
  · have hreal : ((Real.cos θ ^ r * Real.sin θ ^ s : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
          a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
      simpa using ha_eq θ
    have hre := congrArg Complex.re hreal
    rw [Complex.ofReal_re] at hre
    rw [hre]
    have hterm (j : ℕ) (hj : j ≤ r + s) :
        (if j = 0 then (a 0 * Complex.exp (Complex.I * (0 : ℂ) * (θ : ℂ))).re
          else (a j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) +
            a (-(j : ℤ)) * Complex.exp (Complex.I * (-(j : ℤ) : ℂ) * (θ : ℂ))).re) =
        b j * Real.cos (j * θ) + c j * Real.sin (j * θ) := by
      by_cases hmod : j ≡ r + s [MOD 2]
      · have hcond : ¬ (r + s < j ∨ ¬ (j ≡ r + s [MOD 2])) :=
          not_or.mpr ⟨by omega, not_not.mpr hmod⟩
        by_cases hj0 : j = 0
        · subst hj0
          simp only [b, c, ite_eq_right hcond, Nat.cast_zero,
            zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, Complex.exp_zero]
          simp
        · simp only [b, c, ite_eq_right hcond, ite_eq_right hj0]
          have hcos_sin_pos : Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
              (Real.cos (j * θ) : ℂ) + (Real.sin (j * θ) : ℂ) * Complex.I := by
            rw [show Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
          have hcos_sin_neg : Complex.exp (Complex.I * (-(j : ℤ) : ℂ) * (θ : ℂ)) =
              (Real.cos (j * θ) : ℂ) - (Real.sin (j * θ) : ℂ) * Complex.I := by
            have hid : Complex.I * (-(j : ℤ) : ℂ) * (θ : ℂ) =
                (((-((j : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [hid, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Real.cos_neg, Real.sin_neg]
            push_cast
            ring
          rw [hcos_sin_pos, hcos_sin_neg]
          simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_zero, add_zero, Complex.sub_re]
          ring
      · have hnot_zmod_pos : ¬ ((j : ℤ) ≡ ((r + s : ℕ) : ℤ) [ZMOD 2]) := by
          intro hz
          exact hmod (Int.natCast_modEq_iff.mp hz)
        have hnot_zmod_neg : ¬ ((-(j : ℤ) : ℤ) ≡ ((r + s : ℕ) : ℤ) [ZMOD 2]) := by
          intro hz
          apply hmod
          rw [Int.ModEq] at hz
          change j % 2 = (r + s) % 2
          omega
        have ha_pos : a j = 0 := ha_supp j (Or.inr hnot_zmod_pos)
        have ha_neg : a (-(j : ℤ)) = 0 := ha_supp (-(j : ℤ)) (Or.inr hnot_zmod_neg)
        have hcond : r + s < j ∨ ¬ (j ≡ r + s [MOD 2]) := Or.inr hmod
        simp only [b, c, ite_eq_left hcond, zero_mul, add_zero]
        by_cases hj0 : j = 0
        · subst hj0
          have ha0 : a 0 = 0 := ha_pos
          simp [ha0]
        · simp [hj0, ha_pos, ha_neg]
    have hpair_sum :
        (∑ m ∈ Finset.Icc (-((r + s : ℕ) : ℤ)) ((r + s : ℕ) : ℤ),
          a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).re =
        ∑ j ∈ Finset.range (r + s + 1),
          (if j = 0 then (a 0 * Complex.exp (Complex.I * (0 : ℂ) * (θ : ℂ))).re
            else (a j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) +
              a (-(j : ℤ)) * Complex.exp (Complex.I * (-(j : ℤ) : ℂ) * (θ : ℂ))).re) := by
      have hdecomp : ∀ N : ℕ, ∀ f : ℤ → ℂ,
          (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m) =
            ∑ j ∈ Finset.range (N + 1), (if j = 0 then f 0 else f j + f (-(j : ℤ))) := by
        intro N f
        induction N with
        | zero => simp
        | succ N ih =>
          have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
              insert ((N + 1 : ℕ) : ℤ)
                (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hmem1 : ((N + 1 : ℕ) : ℤ) ∉
              insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]
            omega
          have hmem2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
            simp only [Finset.mem_Icc]
            omega
          rw [hset, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih,
            Finset.sum_range_succ (fun j ↦ if j = 0 then f 0 else f j + f (-(j : ℤ))) (N + 1)]
          have hne : N + 1 ≠ 0 := Nat.succ_ne_zero N
          rw [ite_eq_right hne]
          push_cast
          ring
      rw [hdecomp (r + s) (fun m ↦ a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))),
        Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0]
    rw [hpair_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma prod_linear_trig_parity {ι : Type*} (S : Finset ι) (u v : ι → ℝ) (deg : ι → ℕ) :
    ∃ b c : ℕ → ℝ,
      (∀ j : ℕ, (∑ i ∈ S, deg i < j ∨ ¬ (j ≡ ∑ i ∈ S, deg i [MOD 2])) →
        b j = 0 ∧ c j = 0) ∧
      ∀ θ : ℝ, ∏ i ∈ S, (u i * Real.cos θ + v i * Real.sin θ) ^ (deg i) =
        ∑ j ∈ Finset.range (∑ i ∈ S, deg i + 1),
          (b j * Real.cos (j * θ) + c j * Real.sin (j * θ)) := by
  classical
  have hcos_sin_prod : ∀ S' : Finset ι,
      ∃ coeffs : ℕ → ℝ, ∀ θ : ℝ,
        ∏ i ∈ S', (u i * Real.cos θ + v i * Real.sin θ) ^ (deg i) =
          ∑ r ∈ Finset.range (∑ i ∈ S', deg i + 1),
            coeffs r * Real.cos θ ^ r * Real.sin θ ^ (∑ i ∈ S', deg i - r) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ 1, fun θ ↦ by simp⟩
    | insert a S' ha ih =>
      obtain ⟨cS, hcS⟩ := ih
      have ha_bin (θ : ℝ) :
          (u a * Real.cos θ + v a * Real.sin θ) ^ (deg a) =
            ∑ k ∈ Finset.range (deg a + 1),
              ((deg a).choose k * u a ^ k * v a ^ (deg a - k)) *
                Real.cos θ ^ k * Real.sin θ ^ (deg a - k) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, mul_pow]
        ring
      let dS := ∑ i ∈ S', deg i
      let da := deg a
      let coeffs : ℕ → ℝ := fun t ↦
        ∑ k ∈ Finset.range (da + 1), ∑ r ∈ Finset.range (dS + 1),
          if k + r = t then ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) else 0
      refine ⟨coeffs, fun θ ↦ ?_⟩
      rw [Finset.prod_insert ha, ha_bin θ, hcS θ, Finset.sum_mul]
      have hterm_prod :
          ∑ k ∈ Finset.range (da + 1),
            ((da.choose k * u a ^ k * v a ^ (da - k)) * Real.cos θ ^ k * Real.sin θ ^ (da - k)) *
              ∑ r ∈ Finset.range (dS + 1), cS r * Real.cos θ ^ r * Real.sin θ ^ (dS - r) =
          ∑ k ∈ Finset.range (da + 1), ∑ r ∈ Finset.range (dS + 1),
            ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) *
              Real.cos θ ^ (k + r) * Real.sin θ ^ (da + dS - (k + r)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hkd : k ≤ da := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hrd : r ≤ dS := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub : (da - k) + (dS - r) = da + dS - (k + r) := by omega
        calc ((da.choose k * u a ^ k * v a ^ (da - k)) * Real.cos θ ^ k * Real.sin θ ^ (da - k)) *
              (cS r * Real.cos θ ^ r * Real.sin θ ^ (dS - r))
            = ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) *
                (Real.cos θ ^ k * Real.cos θ ^ r) *
                (Real.sin θ ^ (da - k) * Real.sin θ ^ (dS - r)) := by
              ring
          _ = ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) *
                Real.cos θ ^ (k + r) * Real.sin θ ^ (da + dS - (k + r)) := by
              rw [← pow_add, ← pow_add, hsub]
      rw [hterm_prod, Finset.sum_insert ha]
      have hreidx :
          ∑ k ∈ Finset.range (da + 1), ∑ r ∈ Finset.range (dS + 1),
            ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) *
              Real.cos θ ^ (k + r) * Real.sin θ ^ (da + dS - (k + r)) =
          ∑ t ∈ Finset.range (da + dS + 1),
            coeffs t * Real.cos θ ^ t * Real.sin θ ^ (da + dS - t) := by
        have hsplit : ∀ k ∈ Finset.range (da + 1), ∀ r ∈ Finset.range (dS + 1),
            ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) *
              Real.cos θ ^ (k + r) * Real.sin θ ^ (da + dS - (k + r)) =
            ∑ t ∈ Finset.range (da + dS + 1),
              (if k + r = t then (da.choose k * u a ^ k * v a ^ (da - k)) * cS r else 0) *
                Real.cos θ ^ t * Real.sin θ ^ (da + dS - t) := by
          intro k hk r hr
          have hkd : k ≤ da := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hrd : r ≤ dS := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hmem : k + r ∈ Finset.range (da + dS + 1) :=
            Finset.mem_range.mpr (by omega)
          have hite : (∑ t ∈ Finset.range (da + dS + 1),
              if t = k + r then
                ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) *
                  Real.cos θ ^ t * Real.sin θ ^ (da + dS - t)
              else 0) =
              ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) *
                Real.cos θ ^ (k + r) * Real.sin θ ^ (da + dS - (k + r)) := by
            rw [Finset.sum_ite_eq', ite_eq_left hmem]
          rw [← hite]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hkt : k + r = t
          · rw [ite_eq_left hkt, ite_eq_left hkt.symm]
          · rw [ite_eq_right hkt, ite_eq_right (Ne.symm hkt), zero_mul, zero_mul]
        calc ∑ k ∈ Finset.range (da + 1), ∑ r ∈ Finset.range (dS + 1),
              ((da.choose k * u a ^ k * v a ^ (da - k)) * cS r) *
                Real.cos θ ^ (k + r) * Real.sin θ ^ (da + dS - (k + r))
            = ∑ k ∈ Finset.range (da + 1), ∑ r ∈ Finset.range (dS + 1),
                ∑ t ∈ Finset.range (da + dS + 1),
                  (if k + r = t then (da.choose k * u a ^ k * v a ^ (da - k)) * cS r else 0) *
                    Real.cos θ ^ t * Real.sin θ ^ (da + dS - t) :=
              Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun r hr ↦ hsplit k hk r hr
          _ = ∑ k ∈ Finset.range (da + 1),
                ∑ t ∈ Finset.range (da + dS + 1),
                  ∑ r ∈ Finset.range (dS + 1),
                    (if k + r = t then (da.choose k * u a ^ k * v a ^ (da - k)) * cS r else 0) *
                      Real.cos θ ^ t * Real.sin θ ^ (da + dS - t) :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          _ = ∑ t ∈ Finset.range (da + dS + 1),
                ∑ k ∈ Finset.range (da + 1), ∑ r ∈ Finset.range (dS + 1),
                  (if k + r = t then (da.choose k * u a ^ k * v a ^ (da - k)) * cS r else 0) *
                    Real.cos θ ^ t * Real.sin θ ^ (da + dS - t) :=
              Finset.sum_comm
          _ = ∑ t ∈ Finset.range (da + dS + 1),
                coeffs t * Real.cos θ ^ t * Real.sin θ ^ (da + dS - t) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              simp only [coeffs, Finset.sum_mul]
      exact hreidx
  obtain ⟨coeffs, hcoeffs⟩ := hcos_sin_prod S
  set L := ∑ i ∈ S, deg i
  have hsingle : ∀ r ∈ Finset.range (L + 1),
      ∃ br cr : ℕ → ℝ,
        (∀ j : ℕ, (L < j ∨ ¬ (j ≡ L [MOD 2])) → br j = 0 ∧ cr j = 0) ∧
        ∀ θ : ℝ, coeffs r * Real.cos θ ^ r * Real.sin θ ^ (L - r) =
          ∑ j ∈ Finset.range (L + 1), (br j * Real.cos (j * θ) + cr j * Real.sin (j * θ)) := by
    intro r hr
    have hrL : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    obtain ⟨br0, cr0, h0_supp, h0_eq⟩ := exp_trig_power_real_expansion r (L - r)
    have hsum_deg : r + (L - r) = L := Nat.add_sub_of_le hrL
    rw [hsum_deg] at h0_supp h0_eq
    refine ⟨fun j ↦ coeffs r * br0 j, fun j ↦ coeffs r * cr0 j, fun j hj ↦ ?_, fun θ ↦ ?_⟩
    · have h0j := h0_supp j hj
      exact ⟨show coeffs r * br0 j = 0 by rw [h0j.1, mul_zero],
        show coeffs r * cr0 j = 0 by rw [h0j.2, mul_zero]⟩
    · rw [mul_assoc, h0_eq θ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  choose br cr hbr_supp hbr_eq using hsingle
  refine ⟨fun j ↦ ∑ r : Fin (L + 1), (br r.1 (Finset.mem_range.mpr r.2) j),
    fun j ↦ ∑ r : Fin (L + 1), (cr r.1 (Finset.mem_range.mpr r.2) j), fun j hj ↦ ?_, fun θ ↦ ?_⟩
  · refine ⟨Finset.sum_eq_zero fun r _ ↦ (hbr_supp r.1 (Finset.mem_range.mpr r.2) j hj).1,
      Finset.sum_eq_zero fun r _ ↦ (hbr_supp r.1 (Finset.mem_range.mpr r.2) j hj).2⟩
  · rw [hcoeffs θ]
    calc ∑ r ∈ Finset.range (L + 1), coeffs r * Real.cos θ ^ r * Real.sin θ ^ (L - r)
        = ∑ r ∈ Finset.range (L + 1),
            if hr : r ∈ Finset.range (L + 1) then
              ∑ j ∈ Finset.range (L + 1),
                (br r hr j * Real.cos (j * θ) + cr r hr j * Real.sin (j * θ))
            else 0 := Finset.sum_congr rfl fun r hr ↦ by
              rw [dite_eq_left hr, hbr_eq r hr θ]
      _ = ∑ r : Fin (L + 1), ∑ j ∈ Finset.range (L + 1),
            (br r.1 (Finset.mem_range.mpr r.2) j * Real.cos (j * θ) +
              cr r.1 (Finset.mem_range.mpr r.2) j * Real.sin (j * θ)) := by
          rw [← Fin.sum_univ_eq_sum_range (fun r ↦
            if hr : r ∈ Finset.range (L + 1) then
              ∑ j ∈ Finset.range (L + 1),
                (br r hr j * Real.cos (j * θ) + cr r hr j * Real.sin (j * θ))
            else 0)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [dite_eq_left (Finset.mem_range.mpr r.2)]
      _ = ∑ j ∈ Finset.range (L + 1),
            ((∑ r : Fin (L + 1), br r.1 (Finset.mem_range.mpr r.2) j) * Real.cos (j * θ) +
              (∑ r : Fin (L + 1), cr r.1 (Finset.mem_range.mpr r.2) j) * Real.sin (j * θ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.sum_add_distrib]

/-- **Parity of homogeneous polynomial restrictions to great circles**: for any homogeneous
degree-$\ell$ polynomial `p : MvPolynomial (Fin n) ℝ` and any two vectors
`e₁, e₂ : EuclideanSpace ℝ (Fin n)`, the restriction
`θ ↦ MvPolynomial.eval (greatCircleVec e₁ e₂ θ) p` is a real trigonometric polynomial of degree
at most $\ell$ whose coefficients vanish whenever $j \not\equiv \ell \pmod 2$. -/
theorem eval_greatCircleVec_parity {n ℓ : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous ℓ) (e₁ e₂ : EuclideanSpace ℝ (Fin n)) :
    ∃ b c : ℕ → ℝ,
      (∀ j : ℕ, (ℓ < j ∨ ¬ (j ≡ ℓ [MOD 2])) → b j = 0 ∧ c j = 0) ∧
      ∀ θ : ℝ, MvPolynomial.eval (greatCircleVec e₁ e₂ θ).ofLp p =
        ∑ j ∈ Finset.range (ℓ + 1), (b j * Real.cos (j * θ) + c j * Real.sin (j * θ)) := by
  classical
  have hpoly_deg : ∀ q : MvPolynomial (Fin n) ℝ, q.IsHomogeneous ℓ →
      ∃ b c : ℕ → ℝ,
        (∀ j : ℕ, (ℓ < j ∨ ¬ (j ≡ ℓ [MOD 2])) → b j = 0 ∧ c j = 0) ∧
        ∀ θ : ℝ, MvPolynomial.eval (greatCircleVec e₁ e₂ θ).ofLp q =
          ∑ j ∈ Finset.range (ℓ + 1), (b j * Real.cos (j * θ) + c j * Real.sin (j * θ)) := by
    intro q hq
    induction hq using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero =>
      refine ⟨0, 0, fun j _ ↦ ⟨rfl, rfl⟩, fun θ ↦ ?_⟩
      simp
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      obtain ⟨b₁, c₁, h₁_supp, h₁_eq⟩ := ih₁
      obtain ⟨b₂, c₂, h₂_supp, h₂_eq⟩ := ih₂
      refine ⟨fun j ↦ b₁ j + b₂ j, fun j ↦ c₁ j + c₂ j, fun j hj ↦ ?_, fun θ ↦ ?_⟩
      · exact ⟨show b₁ j + b₂ j = 0 by rw [(h₁_supp j hj).1, (h₂_supp j hj).1, add_zero],
          show c₁ j + c₂ j = 0 by rw [(h₁_supp j hj).2, (h₂_supp j hj).2, add_zero]⟩
      · simp only [_root_.map_add, h₁_eq θ, h₂_eq θ, add_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    | monomial d coeff hd =>
      have hdeg : d.degree = ℓ := by
        simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
      have hsum_deg : ∑ i : Fin n, d i = ℓ := by
        simpa [Finsupp.degree_eq_sum] using hdeg
      obtain ⟨b₀, c₀, h₀_supp, h₀_eq⟩ :=
        prod_linear_trig_parity Finset.univ (fun i ↦ e₁ i) (fun i ↦ e₂ i) d
      rw [hsum_deg] at h₀_supp h₀_eq
      refine ⟨fun j ↦ coeff * b₀ j, fun j ↦ coeff * c₀ j, fun j hj ↦ ?_, fun θ ↦ ?_⟩
      · exact ⟨show coeff * b₀ j = 0 by rw [(h₀_supp j hj).1, mul_zero],
          show coeff * c₀ j = 0 by rw [(h₀_supp j hj).2, mul_zero]⟩
      · have heval : MvPolynomial.eval (greatCircleVec e₁ e₂ θ).ofLp
            (MvPolynomial.monomial d coeff) =
            coeff * ∏ i : Fin n, (e₁ i * Real.cos θ + e₂ i * Real.sin θ) ^ (d i) := by
          rw [MvPolynomial.eval_monomial]
          congr 1
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _
            (fun _ _ ↦ pow_zero _)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          change ((Real.cos θ • e₁ + Real.sin θ • e₂ : EuclideanSpace ℝ (Fin n)) i) ^ d i = _
          simp [mul_comm]
        rw [heval, h₀_eq θ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact hpoly_deg p hp

/-- Fourier-coefficient form of mode parity: for a homogeneous polynomial `p` of degree `ℓ`,
`circleFourierCoeff (fun θ ↦ (MvPolynomial.eval (greatCircleVec e₁ e₂ θ).ofLp p : ℂ)) m = 0`
whenever `ℓ < m.natAbs` or `¬ (m ≡ (ℓ : ℤ) [ZMOD 2])`. -/
theorem circleFourierCoeff_eval_greatCircleVec_eq_zero {n ℓ : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous ℓ) (e₁ e₂ : EuclideanSpace ℝ (Fin n)) {m : ℤ}
    (hm : ℓ < m.natAbs ∨ ¬ (m ≡ (ℓ : ℤ) [ZMOD 2])) :
    circleFourierCoeff (fun θ ↦ (MvPolynomial.eval (greatCircleVec e₁ e₂ θ).ofLp p : ℂ))
      m = 0 := by
  obtain ⟨b, c, hsupp, heq⟩ := eval_greatCircleVec_parity p hp e₁ e₂
  have hfn : (fun θ : ℝ ↦ (MvPolynomial.eval (greatCircleVec e₁ e₂ θ).ofLp p : ℂ)) =
      fun θ : ℝ ↦ ∑ j ∈ Finset.range (ℓ + 1),
        ((b j : ℂ) * (Real.cos (j * θ) : ℂ) + (c j : ℂ) * (Real.sin (j * θ) : ℂ)) := by
    funext θ
    rw [heq θ]
    push_cast
    rfl
  rw [hfn, circleFourierCoeff_finset_sum _ _ (fun j _ ↦ by fun_prop) m]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [circleFourierCoeff_add (by fun_prop) (by fun_prop), circleFourierCoeff_const_mul,
    circleFourierCoeff_const_mul, circleFourierCoeff_cos j m, circleFourierCoeff_sin j m]
  by_cases hmod : j ≡ ℓ [MOD 2]
  · have hne_pos : m ≠ (j : ℤ) := by
      intro hm_eq
      subst hm_eq
      rcases hm with hlt | hnot
      · simp at hlt; omega
      · exact hnot (Int.natCast_modEq_iff.mpr hmod)
    have hne_neg : m ≠ -(j : ℤ) := by
      intro hm_eq
      subst hm_eq
      rcases hm with hlt | hnot
      · simp at hlt; omega
      · apply hnot
        rw [Int.ModEq]
        have hmod' : j % 2 = ℓ % 2 := hmod
        omega
    simp [hne_pos, hne_neg]
  · have hbc := hsupp j (Or.inr hmod)
    simp [hbc.1, hbc.2]

end GreatCircleFourier

end Papers.arxiv_2609_27192

end
