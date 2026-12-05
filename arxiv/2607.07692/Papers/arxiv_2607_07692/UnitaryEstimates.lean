module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_07692.LieExpressions
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative

/-!
# Unitary Evolution Estimates, Taylor Adjoint Remainder, and Exponential Derivative

This module establishes the analytical lemmas for error bounds of truncated
Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary problems (`arXiv:2607.07692v1`,
Sections 2.1 and 2.2).

## Main declarations

* `Papers.arxiv_2607_07692.star_real_smul`, `Papers.arxiv_2607_07692.smul_mem_skewAdjoint`:
  compatibility of `star` and `skewAdjoint` with real scalar multiplication.
* `Papers.arxiv_2607_07692.expAd`: operator adjoint exponential
  `exp (ad_X) Y = exp X * Y * exp (-X)`.
* `Papers.arxiv_2607_07692.mem_unitary_of_hasDerivAt_skewAdjoint`: solutions of linear IVPs
  `F'(t) = M(t) * F(t)`, `F(0) = 1` with continuous skew-adjoint `M` are unitary.
* `Papers.arxiv_2607_07692.unitary_ivp_diff_norm_le`: comparison estimate for two unitary IVP
  solutions (Lemma 1).
* `Papers.arxiv_2607_07692.taylorAdRemainder`,
  `Papers.arxiv_2607_07692.exp_smul_mul_exp_neg_smul_eq`,
  `Papers.arxiv_2607_07692.norm_taylorAdRemainder_le`: Taylor expansion with integral remainder
  `G_n(s, X, Y)` and its skew-adjoint norm bound (Lemma 2).
* `Papers.arxiv_2607_07692.dexpIntegral`, `Papers.arxiv_2607_07692.hasDerivAt_exp_comp`:
  Duhamel integral derivative formula for `t ↦ exp (Z t)`.

## Source correspondence

* `Papers.arxiv_2607_07692.unitary_ivp_diff_norm_le` formalizes Lemma 1 (`\label{lemma_estimate}`,
  `BBCHZ.tex:229-255`).
* `Papers.arxiv_2607_07692.taylorAdRemainder`,
  `Papers.arxiv_2607_07692.exp_smul_mul_exp_neg_smul_eq`,
  and `norm_taylorAdRemainder_le` formalize Lemma 2 (`\label{l:lemma2}`, `BBCHZ.tex:264-279`).
* `Papers.arxiv_2607_07692.hasDerivAt_exp_comp` formalizes the exponential differential
  equation `M_2(t) = \int_0^1 e^{x \ad_\Phi}(\dot{\Phi}) dx` (`BBCHZ.tex:304-308`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace MeasureTheory intervalIntegral
open scoped Nat Interval

section StarAndUnitary

/-- In a Hausdorff topological real star algebra with continuous star, real scalar multiplication
commutes with `star`. -/
theorem star_real_smul {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [TopologicalSpace 𝒜] [T2Space 𝒜]
    [ContinuousStar 𝒜] [Algebra ℝ 𝒜] [ContinuousSMul ℝ 𝒜] (r : ℝ) (x : 𝒜) :
    star (r • x) = r • star x := by
  simpa using map_real_smul (starAddEquiv : 𝒜 ≃+ 𝒜) continuous_star r x

/-- Real scalar multiples of skew-adjoint elements remain skew-adjoint. -/
theorem smul_mem_skewAdjoint {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [TopologicalSpace 𝒜] [T2Space 𝒜]
    [ContinuousStar 𝒜] [Algebra ℝ 𝒜] [ContinuousSMul ℝ 𝒜] {r : ℝ} {x : 𝒜}
    (hx : x ∈ skewAdjoint 𝒜) : r • x ∈ skewAdjoint 𝒜 := by
  rw [skewAdjoint.mem_iff, star_real_smul, skewAdjoint.mem_iff.mp hx, smul_neg]

/-- The exponential of a skew-adjoint element in a complete C⋆-ring is unitary. -/
theorem exp_mem_unitary_of_skewAdjoint {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {x : 𝒜} (hx : x ∈ skewAdjoint 𝒜) :
    exp x ∈ unitary 𝒜 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have : StarModule ℝ 𝒜 := ⟨star_real_smul⟩
  exact exp_mem_unitary_of_mem_skewAdjoint hx

/-- Conjugating any element by the exponential of a skew-adjoint element preserves its norm. -/
theorem norm_exp_mul_mul_exp_neg {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {x : 𝒜} (hx : x ∈ skewAdjoint 𝒜) (y : 𝒜) :
    ‖exp x * y * exp (-x)‖ = ‖y‖ := by
  have h1 : exp x ∈ unitary 𝒜 := exp_mem_unitary_of_skewAdjoint hx
  have h2 : exp (-x) ∈ unitary 𝒜 := exp_mem_unitary_of_skewAdjoint (neg_mem hx)
  rw [CStarRing.norm_mul_mem_unitary _ h2, CStarRing.norm_mem_unitary_mul _ h1]

/-- Operator exponential of the adjoint map `exp (ad_X) Y` in a real normed algebra. -/
noncomputable def expAd {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (X Y : 𝒜) : 𝒜 :=
  exp (TauCeti.Lie.continuousCommutator ℝ X) Y

/-- Definitional equation for `expAd`. -/
theorem expAd_def {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (X Y : 𝒜) :
    expAd X Y = exp (TauCeti.Lie.continuousCommutator ℝ X) Y := by
  rw [expAd]

@[simp]
theorem expAd_apply {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]
    (X Y : 𝒜) :
    expAd X Y = exp X * Y * exp (-X) := by
  rw [expAd_def, TauCeti.Lie.exp_continuousCommutator_apply]

end StarAndUnitary

section UnitaryIVPComparison

variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
  [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

/-- Any solution of the linear initial value problem `F'(t) = M(t) * F(t)`, `F(0) = 1` with
continuous skew-adjoint generator `M(t)` takes unitary values for all `t : ℝ`. -/
theorem mem_unitary_of_hasDerivAt_skewAdjoint {M F : ℝ → 𝒜}
    (hM : Continuous M) (hskew : ∀ s, M s ∈ skewAdjoint 𝒜)
    (hF : ∀ s, HasDerivAt F (M s * F s) s) (hF0 : F 0 = 1) (t : ℝ) :
    F t ∈ unitary 𝒜 := by
  have hsol : F t = TauCeti.dysonSeriesLeft M t := by
    simpa [hF0] using TauCeti.eq_dysonSeriesLeft_mul hM hF t
  have hop_eq : MulOpposite.op (TauCeti.dysonSeriesLeft M t) =
      TauCeti.dysonSeries (fun s => MulOpposite.op (M s)) t :=
    TauCeti.op_dysonSeriesLeft M t
  have hop_cont : Continuous fun s => MulOpposite.op (M s) :=
    MulOpposite.continuous_op.comp hM
  have hop_skew : ∀ s, star (MulOpposite.op (M s)) = -MulOpposite.op (M s) := by
    intro s
    rw [← MulOpposite.op_star, skewAdjoint.mem_iff.mp (hskew s), MulOpposite.op_neg]
  have hu := TauCeti.dysonSeries_mem_unitary hop_cont hop_skew t
  rw [← hop_eq, Unitary.mem_iff] at hu
  rw [hsol, Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · have h1 := congrArg MulOpposite.unop hu.2
    simpa [MulOpposite.unop_mul, MulOpposite.unop_star] using h1
  · have h2 := congrArg MulOpposite.unop hu.1
    simpa [MulOpposite.unop_mul, MulOpposite.unop_star] using h2

/-- **Lemma 1 (signed-time form, `BBCHZ.tex`, Lemma 1 / eq. `lemma_estimate`)**:
If `F₁` and `F₂` solve `Fᵢ'(t) = Mᵢ(t) * Fᵢ(t)` with `Fᵢ(0) = 1` and continuous skew-adjoint
generators `M₁, M₂`, then `‖F₁ t - F₂ t‖ ≤ |∫ s in (0 : ℝ)..t, ‖M₁ s - M₂ s‖|` for all `t`. -/
theorem unitary_ivp_diff_norm_le_abs {M₁ M₂ F₁ F₂ : ℝ → 𝒜}
    (hM₁ : Continuous M₁) (hM₂ : Continuous M₂)
    (hskew₁ : ∀ s, M₁ s ∈ skewAdjoint 𝒜) (hskew₂ : ∀ s, M₂ s ∈ skewAdjoint 𝒜)
    (hF₁ : ∀ s, HasDerivAt F₁ (M₁ s * F₁ s) s) (hF₁0 : F₁ 0 = 1)
    (hF₂ : ∀ s, HasDerivAt F₂ (M₂ s * F₂ s) s) (hF₂0 : F₂ 0 = 1) (t : ℝ) :
    ‖F₁ t - F₂ t‖ ≤ |∫ s in (0 : ℝ)..t, ‖M₁ s - M₂ s‖| := by
  let Psi : ℝ → 𝒜 := TauCeti.dysonSeriesLeft M₁
  let Phi : ℝ → 𝒜 := TauCeti.dysonSeries (-M₁)
  have hPhi_cont : Continuous Phi := TauCeti.continuous_dysonSeries hM₁.neg
  have hPsi_unit : ∀ s, Psi s ∈ unitary 𝒜 :=
    mem_unitary_of_hasDerivAt_skewAdjoint hM₁ hskew₁
      (TauCeti.hasDerivAt_dysonSeriesLeft hM₁) (TauCeti.dysonSeriesLeft_zero M₁)
  have hPhi_unit : ∀ s, Phi s ∈ unitary 𝒜 := by
    intro s
    refine TauCeti.dysonSeries_mem_unitary hM₁.neg (fun r => ?_) s
    simp only [Pi.neg_apply, star_neg, skewAdjoint.mem_iff.mp (hskew₁ r), neg_neg]
  have hF₂_unit : ∀ s, F₂ s ∈ unitary 𝒜 :=
    mem_unitary_of_hasDerivAt_skewAdjoint hM₂ hskew₂ hF₂ hF₂0
  have hF₂_cont : Continuous F₂ :=
    continuous_iff_continuousAt.2 fun s => (hF₂ s).continuousAt
  let G : ℝ → 𝒜 := fun s => Phi s * (F₁ s - F₂ s)
  let S : ℝ → 𝒜 := fun s => Phi s * (M₁ s - M₂ s) * F₂ s
  have hG_deriv : ∀ s, HasDerivAt G (S s) s := by
    intro s
    have hdPhi : HasDerivAt Phi (-(Phi s * M₁ s)) s := by
      simpa [Phi, mul_neg] using TauCeti.hasDerivAt_dysonSeries hM₁.neg s
    have hdDiff : HasDerivAt (fun r => F₁ r - F₂ r) (M₁ s * F₁ s - M₂ s * F₂ s) s :=
      (hF₁ s).sub (hF₂ s)
    refine (hdPhi.mul hdDiff).congr_deriv ?_
    simp only [S]
    noncomm_ring
  have hS_cont : Continuous S := (hPhi_cont.mul (hM₁.sub hM₂)).mul hF₂_cont
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hG_deriv s) (hS_cont.intervalIntegrable 0 t)
  have hG0 : G 0 = 0 := by simp [G, hF₁0, hF₂0]
  rw [hG0, sub_zero] at hFTC
  have hW : F₁ t - F₂ t = Psi t * ∫ s in (0 : ℝ)..t, S s := by
    rw [hFTC]
    simp only [G, ← mul_assoc, Psi, Phi, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hM₁ t,
      one_mul]
  rw [hW, CStarRing.norm_mem_unitary_mul _ (hPsi_unit t)]
  refine intervalIntegral.norm_integral_le_abs_of_norm_le
    (MeasureTheory.ae_of_all _ fun s => ?_)
    ((hM₁.sub hM₂).norm.intervalIntegrable 0 t)
  simp only [S, CStarRing.norm_mul_mem_unitary _ (hF₂_unit s),
    CStarRing.norm_mem_unitary_mul _ (hPhi_unit s), le_rfl]

/-- **Lemma 1 (`BBCHZ.tex`, Lemma 1 / eq. `lemma_estimate`)**:
For `t ≥ 0` and unitary IVP solutions `F₁, F₂` with continuous skew-adjoint generators `M₁, M₂`,
`‖F₁ t - F₂ t‖ ≤ ∫ s in (0 : ℝ)..t, ‖M₁ s - M₂ s‖`. -/
theorem unitary_ivp_diff_norm_le {M₁ M₂ F₁ F₂ : ℝ → 𝒜}
    (hM₁ : Continuous M₁) (hM₂ : Continuous M₂)
    (hskew₁ : ∀ s, M₁ s ∈ skewAdjoint 𝒜) (hskew₂ : ∀ s, M₂ s ∈ skewAdjoint 𝒜)
    (hF₁ : ∀ s, HasDerivAt F₁ (M₁ s * F₁ s) s) (hF₁0 : F₁ 0 = 1)
    (hF₂ : ∀ s, HasDerivAt F₂ (M₂ s * F₂ s) s) (hF₂0 : F₂ 0 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖F₁ t - F₂ t‖ ≤ ∫ s in (0 : ℝ)..t, ‖M₁ s - M₂ s‖ := by
  have h := unitary_ivp_diff_norm_le_abs hM₁ hM₂ hskew₁ hskew₂ hF₁ hF₁0 hF₂ hF₂0 t
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ‖M₁ s - M₂ s‖ :=
    intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
  rwa [abs_of_nonneg hint_nonneg] at h

end UnitaryIVPComparison

section TaylorAdjointRemainder

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

/-- Taylor integral remainder `G_n(s, X, Y)` from Lemma 2:
the integral over `[0, 1]` of `(σ^(n-1) / (n-1)!) • (exp ((s * (1 - σ)) • X) * ad_X^n Y *
exp (-(s * (1 - σ)) • X))`. -/
noncomputable def taylorAdRemainder (n : ℕ) (s : ℝ) (X Y : 𝒜) : 𝒜 :=
  ∫ σ in (0 : ℝ)..1,
    (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
      (exp ((s * (1 - σ)) • X) * adPow X n Y * exp (-(s * (1 - σ)) • X))

omit [CompleteSpace 𝒜] in
/-- Definitional equation for `taylorAdRemainder`. -/
theorem taylorAdRemainder_def (n : ℕ) (s : ℝ) (X Y : 𝒜) :
    taylorAdRemainder n s X Y =
      ∫ σ in (0 : ℝ)..1,
        (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
          (exp ((s * (1 - σ)) • X) * adPow X n Y * exp (-(s * (1 - σ)) • X)) := by
  rw [taylorAdRemainder]

/-- Equivalence between `taylorAdRemainder` and the operator exponential form
`∫ σ in (0 : ℝ)..1, (σ^(n-1) / (n-1)!) • expAd ((s * (1 - σ)) • X) (adPow X n Y)`. -/
theorem taylorAdRemainder_eq_expAd (n : ℕ) (s : ℝ) (X Y : 𝒜) :
    taylorAdRemainder n s X Y =
      ∫ σ in (0 : ℝ)..1,
        (σ ^ (n - 1) / ((n - 1)! : ℝ)) • expAd ((s * (1 - σ)) • X) (adPow X n Y) := by
  rw [taylorAdRemainder_def]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  rw [expAd_apply, neg_smul]

private theorem hasDerivAt_conj_one_sub (s : ℝ) (X Z : 𝒜) (σ : ℝ) :
    HasDerivAt
      (fun u : ℝ => exp ((s * (1 - u)) • X) * Z * exp (-(s * (1 - u)) • X))
      ((-s) • (exp ((s * (1 - σ)) • X) * (X * Z - Z * X) * exp (-(s * (1 - σ)) • X))) σ := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have harg : HasDerivAt (fun u : ℝ => s * (1 - u)) (-s) σ := by
    simpa [mul_neg, mul_one] using ((hasDerivAt_id σ).const_sub (1 : ℝ)).const_mul s
  have h1 : HasDerivAt (fun u : ℝ => exp ((s * (1 - u)) • X))
      (((-s) • X) * exp ((s * (1 - σ)) • X)) σ := by
    have hbase := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (s * (1 - σ))
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) σ hbase harg
    exact hcomp.congr_deriv (Algebra.smul_mul_assoc (-s) X _).symm
  have h2 : HasDerivAt (fun u : ℝ => exp (-(s * (1 - u)) • X))
      ((s • X) * exp (-(s * (1 - σ)) • X)) σ := by
    have hfn : (fun u : ℝ => exp (-(s * (1 - u)) • X)) =
        (fun u : ℝ => exp ((s * (1 - u)) • (-X))) := by
      ext u
      rw [neg_smul, smul_neg]
    rw [hfn]
    have hbase := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) (s * (1 - σ))
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) σ hbase harg
    refine hcomp.congr_deriv ?_
    rw [← Algebra.smul_mul_assoc, smul_neg, neg_smul, neg_neg, smul_neg, neg_smul]
  refine ((h1.mul_const Z).mul h2).congr_deriv ?_
  have hcommL : Commute X (exp ((s * (1 - σ)) • X)) :=
    ((Commute.refl X).smul_right (s * (1 - σ))).exp_right
  calc
    ((-s) • X) * exp ((s * (1 - σ)) • X) * Z * exp (-(s * (1 - σ)) • X) +
        exp ((s * (1 - σ)) • X) * Z * ((s • X) * exp (-(s * (1 - σ)) • X))
      = (-s) • (X * exp ((s * (1 - σ)) • X) * Z * exp (-(s * (1 - σ)) • X)) +
          s • (exp ((s * (1 - σ)) • X) * Z * X * exp (-(s * (1 - σ)) • X)) := by
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
    _ = (-s) • (exp ((s * (1 - σ)) • X) * X * Z * exp (-(s * (1 - σ)) • X)) +
          s • (exp ((s * (1 - σ)) • X) * Z * X * exp (-(s * (1 - σ)) • X)) := by
        rw [hcommL.eq]
    _ = (-s) • (exp ((s * (1 - σ)) • X) * (X * Z - Z * X) * exp (-(s * (1 - σ)) • X)) := by
        simp only [mul_sub, sub_mul, mul_assoc, neg_smul, smul_sub]
        abel

private theorem taylorAdRemainder_step {k : ℕ} (hk : 1 ≤ k) (s : ℝ) (X Y : 𝒜) :
    s ^ k • taylorAdRemainder k s X Y =
      (s ^ k / (k ! : ℝ)) • adPow X k Y + s ^ (k + 1) • taylorAdRemainder (k + 1) s X Y := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  let conj : ℝ → 𝒜 := fun σ =>
    exp ((s * (1 - σ)) • X) * adPow X k Y * exp (-(s * (1 - σ)) • X)
  let c : ℝ → ℝ := fun σ => σ ^ k / (k ! : ℝ)
  have hc_deriv : ∀ σ : ℝ, HasDerivAt c (σ ^ (k - 1) / ((k - 1)! : ℝ)) σ := by
    intro σ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hpow := hasDerivAt_pow (m + 1) σ
    have hdiv := hpow.div_const (((m + 1)! : ℕ) : ℝ)
    refine hdiv.congr_deriv ?_
    simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm0]
  have hconj_deriv : ∀ σ : ℝ, HasDerivAt conj
      ((-s) • (exp ((s * (1 - σ)) • X) * adPow X (k + 1) Y * exp (-(s * (1 - σ)) • X))) σ := by
    intro σ
    simpa [conj, adPow_succ] using hasDerivAt_conj_one_sub s X (adPow X k Y) σ
  have hprod_deriv : ∀ σ : ℝ, HasDerivAt (fun u => c u • conj u)
      ((σ ^ (k - 1) / ((k - 1)! : ℝ)) • conj σ -
        s • ((σ ^ k / (k ! : ℝ)) •
          (exp ((s * (1 - σ)) • X) * adPow X (k + 1) Y * exp (-(s * (1 - σ)) • X)))) σ := by
    intro σ
    refine ((hc_deriv σ).smul (hconj_deriv σ)).congr_deriv ?_
    dsimp only [c]
    rw [neg_smul, smul_neg, smul_comm (σ ^ k / (k ! : ℝ)) s]
    abel
  have hconj_cont : Continuous conj := by dsimp [conj]; fun_prop
  have hint1 : IntervalIntegrable (fun σ : ℝ => (σ ^ (k - 1) / ((k - 1)! : ℝ)) • conj σ)
      volume 0 1 :=
    (Continuous.smul (by fun_prop) hconj_cont).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun σ : ℝ =>
      s • ((σ ^ k / (k ! : ℝ)) •
        (exp ((s * (1 - σ)) • X) * adPow X (k + 1) Y * exp (-(s * (1 - σ)) • X)))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ => hprod_deriv σ) (hint1.sub hint2)
  have hc0 : c 0 = 0 := by simp [c, zero_pow (by omega : k ≠ 0)]
  have hc1 : c 1 = (k ! : ℝ)⁻¹ := by simp [c]
  have hconj1 : conj 1 = adPow X k Y := by simp [conj]
  rw [hc1, hconj1, hc0, zero_smul, sub_zero,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_smul] at hFTC
  have hremk : (∫ σ in (0 : ℝ)..1, (σ ^ (k - 1) / ((k - 1)! : ℝ)) • conj σ) =
      taylorAdRemainder k s X Y := by
    simp [taylorAdRemainder_def, conj]
  have hremk1 : (∫ σ in (0 : ℝ)..1, (σ ^ k / (k ! : ℝ)) •
      (exp ((s * (1 - σ)) • X) * adPow X (k + 1) Y * exp (-(s * (1 - σ)) • X))) =
      taylorAdRemainder (k + 1) s X Y := by
    simp [taylorAdRemainder_def]
  rw [hremk, hremk1] at hFTC
  have hstep : (k ! : ℝ)⁻¹ • adPow X k Y =
      taylorAdRemainder k s X Y - s • taylorAdRemainder (k + 1) s X Y := hFTC.symm
  calc
    s ^ k • taylorAdRemainder k s X Y
      = s ^ k • ((k ! : ℝ)⁻¹ • adPow X k Y + s • taylorAdRemainder (k + 1) s X Y) := by
          rw [hstep, sub_add_cancel]
    _ = (s ^ k / (k ! : ℝ)) • adPow X k Y + s ^ (k + 1) • taylorAdRemainder (k + 1) s X Y := by
          rw [smul_add, smul_smul, smul_smul, div_eq_mul_inv, pow_succ]

/-- **Lemma 2 (identity, `BBCHZ.tex`, Lemma 2 / eq. `eq:Gn`)**:
For any `n ≥ 1` and `s : ℝ`, `exp (s • X) * Y * exp (-s • X)` equals
`∑ k ∈ Finset.range n, (s ^ k / k!) • ad_X^k Y + s ^ n • G_n(s, X, Y)`. -/
theorem exp_smul_mul_exp_neg_smul_eq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (X Y : 𝒜) :
    exp (s • X) * Y * exp (-s • X) =
      ∑ k ∈ Finset.range n, (s ^ k / (k ! : ℝ)) • adPow X k Y +
        s ^ n • taylorAdRemainder n s X Y := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  induction n, hn using Nat.le_induction with
  | base =>
    let F : ℝ → 𝒜 := fun σ => exp ((s * (1 - σ)) • X) * Y * exp (-(s * (1 - σ)) • X)
    have hF_deriv : ∀ σ : ℝ, HasDerivAt F
        ((-s) • (exp ((s * (1 - σ)) • X) * adPow X 1 Y * exp (-(s * (1 - σ)) • X))) σ := by
      intro σ
      simpa [F, adPow_succ] using hasDerivAt_conj_one_sub s X Y σ
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hF_deriv σ)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hF1 : F 1 = Y := by simp [F]
    have hF0 : F 0 = exp (s • X) * Y * exp (-s • X) := by simp [F]
    rw [hF1, hF0, intervalIntegral.integral_smul] at hFTC
    have hG1 : (∫ σ in (0 : ℝ)..1,
        exp ((s * (1 - σ)) • X) * adPow X 1 Y * exp (-(s * (1 - σ)) • X)) =
        taylorAdRemainder 1 s X Y := by
      simp [taylorAdRemainder_def]
    rw [hG1, neg_smul] at hFTC
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, adPow_zero, pow_one]
    have h1 := congrArg Neg.neg hFTC
    simp only [neg_sub, neg_neg] at h1
    exact eq_add_of_sub_eq' h1.symm
  | succ k hk ih =>
    rw [Finset.sum_range_succ, add_assoc, ← taylorAdRemainder_step hk s X Y, ih]

/-- Operator-adjoint form of Lemma 2:
`expAd (s • X) Y = ∑ k ∈ Finset.range n, (s ^ k / k!) • ad_X^k Y + s ^ n • G_n(s, X, Y)`. -/
theorem expAd_smul_eq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (X Y : 𝒜) :
    expAd (s • X) Y =
      ∑ k ∈ Finset.range n, (s ^ k / (k ! : ℝ)) • adPow X k Y +
        s ^ n • taylorAdRemainder n s X Y := by
  rw [expAd_apply, ← neg_smul, exp_smul_mul_exp_neg_smul_eq hn s X Y]

/-- **Lemma 2 (integral norm bound, `BBCHZ.tex`, eq. `norm_G`, first inequality)**:
When `X` is skew-adjoint,
`‖G_n(s, X, Y)‖ ≤ ∫ σ in (0 : ℝ)..1, (σ^(n-1) / (n-1)!) * ‖ad_X^n Y‖`. -/
theorem norm_taylorAdRemainder_le_integral [StarRing 𝒜] [CStarRing 𝒜]
    (n : ℕ) (s : ℝ) {X : 𝒜} (hX : X ∈ skewAdjoint 𝒜) (Y : 𝒜) :
    ‖taylorAdRemainder n s X Y‖ ≤
      ∫ σ in (0 : ℝ)..1, (σ ^ (n - 1) / ((n - 1)! : ℝ)) * ‖adPow X n Y‖ := by
  rw [taylorAdRemainder_def]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  filter_upwards with σ hσ
  have hσ0 : 0 ≤ σ := hσ.1.le
  have hcoeff : 0 ≤ σ ^ (n - 1) / ((n - 1)! : ℝ) := by positivity
  rw [norm_smul, Real.norm_of_nonneg hcoeff, neg_smul,
    norm_exp_mul_mul_exp_neg (smul_mem_skewAdjoint hX) (adPow X n Y)]

/-- **Lemma 2 (factorial norm bound, `BBCHZ.tex`, eq. `norm_G`, second inequality)**:
When `X` is skew-adjoint and `n ≥ 1`, `‖G_n(s, X, Y)‖ ≤ (1 / n!) * ‖ad_X^n Y‖`. -/
theorem norm_taylorAdRemainder_le [StarRing 𝒜] [CStarRing 𝒜]
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) {X : 𝒜} (hX : X ∈ skewAdjoint 𝒜) (Y : 𝒜) :
    ‖taylorAdRemainder n s X Y‖ ≤ (1 / (n ! : ℝ)) * ‖adPow X n Y‖ := by
  refine (norm_taylorAdRemainder_le_integral n s hX Y).trans_eq ?_
  have hint : (∫ σ in (0 : ℝ)..1, (σ ^ (n - 1) / ((n - 1)! : ℝ)) * ‖adPow X n Y‖) =
      ((∫ σ in (0 : ℝ)..1, σ ^ (n - 1)) / ((n - 1)! : ℝ)) * ‖adPow X n Y‖ := by
    simp only [div_eq_mul_inv, mul_assoc, intervalIntegral.integral_mul_const]
  rw [hint, integral_pow]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac0 : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm0, hfac0]

/-- For fixed `n, X, Y`, the Taylor adjoint remainder `s ↦ taylorAdRemainder n s X Y` is
continuous on `ℝ`. -/
theorem continuous_taylorAdRemainder (n : ℕ) (X Y : 𝒜) :
    Continuous (fun s : ℝ => taylorAdRemainder n s X Y) := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  simp_rw [taylorAdRemainder_def]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (s : ℝ) (σ : ℝ) => (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
      (exp ((s * (1 - σ)) • X) * adPow X n Y * exp (-(s * (1 - σ)) • X))) ?_ 0 1
  rw [Function.uncurry_def]
  fun_prop

end TaylorAdjointRemainder

section ExponentialDerivative

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

/-- Duhamel integral factor `∫ x in (0 : ℝ)..1, exp (x • Z) * Z' * exp (-x • Z)` appearing in
`d/dt exp (Z t) = dexpIntegral (Z t) (Z' t) * exp (Z t)`. -/
noncomputable def dexpIntegral (Z Z' : 𝒜) : 𝒜 :=
  ∫ x in (0 : ℝ)..1, exp (x • Z) * Z' * exp (-x • Z)

omit [CompleteSpace 𝒜] in
/-- Definitional equation for `dexpIntegral`. -/
theorem dexpIntegral_def (Z Z' : 𝒜) :
    dexpIntegral Z Z' = ∫ x in (0 : ℝ)..1, exp (x • Z) * Z' * exp (-x • Z) := by
  rw [dexpIntegral]

/-- Operator-adjoint form of `dexpIntegral`. -/
theorem dexpIntegral_eq_expAd (Z Z' : 𝒜) :
    dexpIntegral Z Z' = ∫ x in (0 : ℝ)..1, expAd (x • Z) Z' := by
  rw [dexpIntegral_def]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [expAd_apply, neg_smul]

/-- If `Z` and `Z'` depend continuously on a parameter, then `s ↦ dexpIntegral (Z s) (Z' s)` is
continuous. -/
theorem continuous_dexpIntegral {X : Type*} [TopologicalSpace X] {Z Z' : X → 𝒜}
    (hZ : Continuous Z) (hZ' : Continuous Z') :
    Continuous (fun s => dexpIntegral (Z s) (Z' s)) := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  simp_rw [dexpIntegral_def]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s (x : ℝ) => exp (x • Z s) * Z' s * exp (-x • Z s)) ?_ 0 1
  rw [Function.uncurry_def]
  fun_prop

/-- Derivative of `t ↦ exp (Z t)` in a complete real Banach algebra:
`HasDerivAt (fun t => exp (Z t)) (dexpIntegral (Z t) Z' * exp (Z t)) t`. -/
theorem hasDerivAt_exp_comp {Z : ℝ → 𝒜} {Z' : 𝒜} {t : ℝ} (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun s => exp (Z s)) (dexpIntegral (Z t) Z' * exp (Z t)) t := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hexp : HasFDerivAt (exp : 𝒜 → 𝒜) (TauCeti.expFDeriv ℝ (Z t)) (Z t) :=
    TauCeti.hasFDerivAt_exp (Z t)
  refine (hexp.comp_hasDerivAt t hZ).congr_deriv ?_
  rw [TauCeti.Lie.expFDeriv_apply_eq_exp_mul_banachDexpFactor,
    TauCeti.Lie.banachDexpFactor_apply_eq_integral]
  have hint : IntervalIntegrable
      (fun x : ℝ => exp (-(x • Z t)) * Z' * exp (x • Z t)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ => exp ((1 - x) • Z t) * Z' * exp (-((1 - x) • Z t))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hmulL := (ContinuousLinearMap.mul ℝ 𝒜 (exp (Z t))).intervalIntegral_comp_comm hint
  have hmulR := ((ContinuousLinearMap.mul ℝ 𝒜).flip (exp (Z t))).intervalIntegral_comp_comm hint2
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hmulL hmulR
  have hcongr : (∫ x in (0 : ℝ)..1, exp (Z t) * (exp (-(x • Z t)) * Z' * exp (x • Z t))) =
      ∫ x in (0 : ℝ)..1, exp ((1 - x) • Z t) * Z' * exp (-((1 - x) • Z t)) * exp (Z t) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hcomm1 : Commute (Z t) (-(x • Z t)) := ((Commute.refl (Z t)).smul_right x).neg_right
    have hcomm2 : Commute (-((1 - x) • Z t)) (Z t) :=
      ((Commute.refl (Z t)).smul_left (1 - x)).neg_left
    have h1 : exp (Z t) * exp (-(x • Z t)) = exp ((1 - x) • Z t) := by
      rw [← exp_add_of_commute hcomm1]
      congr 1
      module
    have h2 : exp (-((1 - x) • Z t)) * exp (Z t) = exp (x • Z t) := by
      rw [← exp_add_of_commute hcomm2]
      congr 1
      module
    calc
      exp (Z t) * (exp (-(x • Z t)) * Z' * exp (x • Z t))
        = (exp (Z t) * exp (-(x • Z t))) * Z' * exp (x • Z t) := by simp only [mul_assoc]
      _ = exp ((1 - x) • Z t) * Z' * (exp (-((1 - x) • Z t)) * exp (Z t)) := by rw [h1, h2]
      _ = exp ((1 - x) • Z t) * Z' * exp (-((1 - x) • Z t)) * exp (Z t) := by
          simp only [mul_assoc]
  rw [← hmulL, hcongr, hmulR]
  have hsub := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := 1) (fun u : ℝ => exp (u • Z t) * Z' * exp (-(u • Z t))) (1 : ℝ)
  simp only [sub_self, sub_zero] at hsub
  rw [hsub, dexpIntegral_def]
  simp_rw [neg_smul]

private theorem star_exp_of_mem_skewAdjoint [StarRing 𝒜] [CStarRing 𝒜] {y : 𝒜}
    (hy : y ∈ skewAdjoint 𝒜) : star (exp y) = exp (-y) := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hu : exp y ∈ unitary 𝒜 := exp_mem_unitary_of_skewAdjoint hy
  have hinv : exp y * exp (-y) = 1 := by
    rw [← exp_add_of_commute (Commute.refl y).neg_right, add_neg_cancel, exp_zero]
  exact left_inv_eq_right_inv (Unitary.mem_iff.mp hu).1 hinv

/-- `dexpIntegral Z Z'` is skew-adjoint whenever both `Z` and `Z'` are skew-adjoint. -/
theorem dexpIntegral_mem_skewAdjoint [StarRing 𝒜] [CStarRing 𝒜] {Z Z' : 𝒜}
    (hZ : Z ∈ skewAdjoint 𝒜) (hZ' : Z' ∈ skewAdjoint 𝒜) :
    dexpIntegral Z Z' ∈ skewAdjoint 𝒜 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have : StarModule ℝ 𝒜 := ⟨star_real_smul⟩
  rw [dexpIntegral_def, skewAdjoint.mem_iff]
  have hint : IntervalIntegrable (fun x : ℝ => exp (x • Z) * Z' * exp (-x • Z)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hcomm := ((starL ℝ : 𝒜 ≃L⋆[ℝ] 𝒜).toContinuousLinearMap).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearEquiv.coe_coe, starL_apply] at hcomm
  rw [← hcomm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h1 : star (exp (x • Z)) = exp (-x • Z) := by
    simpa [neg_smul] using star_exp_of_mem_skewAdjoint (smul_mem_skewAdjoint hZ)
  have h2 : star (exp (-x • Z)) = exp (x • Z) := by
    simpa [neg_smul] using star_exp_of_mem_skewAdjoint (smul_mem_skewAdjoint (r := -x) hZ)
  simp only [star_mul, h1, h2, skewAdjoint.mem_iff.mp hZ']
  noncomm_ring

private theorem integral_range_adPow (n : ℕ) (Z Z' : 𝒜) :
    (∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range n, (x ^ k / (k ! : ℝ)) • adPow Z k Z') =
      ∑ k ∈ Finset.range n, (1 / ((k + 1)! : ℝ)) • adPow Z k Z' := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), ih,
      intervalIntegral.integral_smul_const]
    congr 2
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac0 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk0, hfac0]

/-- Taylor expansion of `dexpIntegral Z Z'` to order `m - 1` (`m ≥ 2`, `BBCHZ.tex:407, 649`):
`dexpIntegral Z Z' = ∑ k ∈ range (m - 1), (1 / (k + 1)!) • ad_Z^k Z' +
∫ x in 0..1, x^(m-1) • G_{m-1}(x, Z, Z')`. -/
theorem dexpIntegral_eq_sum_add_remainder {m : ℕ} (hm : 2 ≤ m) (Z Z' : 𝒜) :
    dexpIntegral Z Z' =
      ∑ k ∈ Finset.range (m - 1), (1 / ((k + 1)! : ℝ)) • adPow Z k Z' +
        ∫ x in (0 : ℝ)..1, x ^ (m - 1) • taylorAdRemainder (m - 1) x Z Z' := by
  have hm1 : 1 ≤ m - 1 := by omega
  rw [dexpIntegral_def]
  have hcongr : (∫ x in (0 : ℝ)..1, exp (x • Z) * Z' * exp (-x • Z)) =
      ∫ x in (0 : ℝ)..1,
        (∑ k ∈ Finset.range (m - 1), (x ^ k / (k ! : ℝ)) • adPow Z k Z' +
          x ^ (m - 1) • taylorAdRemainder (m - 1) x Z Z') :=
    intervalIntegral.integral_congr fun x _ => exp_smul_mul_exp_neg_smul_eq hm1 x Z Z'
  have hint_sum : IntervalIntegrable
      (fun x : ℝ => ∑ k ∈ Finset.range (m - 1), (x ^ k / (k ! : ℝ)) • adPow Z k Z')
      volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_rem : IntervalIntegrable
      (fun x : ℝ => x ^ (m - 1) • taylorAdRemainder (m - 1) x Z Z') volume 0 1 :=
    (continuous_pow (m - 1) |>.smul (continuous_taylorAdRemainder (m - 1) Z Z')).intervalIntegrable
      0 1
  rw [hcongr, intervalIntegral.integral_add hint_sum hint_rem, integral_range_adPow]

/-- Norm bound on the integral remainder in `dexpIntegral_eq_sum_add_remainder`
(`BBCHZ.tex`, eq. `norm_G2`, lines 427-431): for `m ≥ 2` and skew-adjoint `Z`,
`‖∫ x in 0..1, x^(m-1) • G_{m-1}(x, Z, Z')‖ ≤ (1 / m!) * ‖ad_Z^(m-1) Z'‖`. -/
theorem norm_integral_pow_smul_taylorAdRemainder_le [StarRing 𝒜] [CStarRing 𝒜]
    {m : ℕ} (hm : 2 ≤ m) {Z : 𝒜} (hZ : Z ∈ skewAdjoint 𝒜) (Z' : 𝒜) :
    ‖∫ x in (0 : ℝ)..1, x ^ (m - 1) • taylorAdRemainder (m - 1) x Z Z'‖ ≤
      (1 / (m ! : ℝ)) * ‖adPow Z (m - 1) Z'‖ := by
  have hm1 : 1 ≤ m - 1 := by omega
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun x : ℝ => (x ^ (m - 1) / ((m - 1)! : ℝ)) * ‖adPow Z (m - 1) Z'‖) ?_
    (Continuous.intervalIntegrable (by fun_prop) 0 1)).trans_eq ?_
  · filter_upwards with x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hpow : 0 ≤ x ^ (m - 1) := pow_nonneg hx0 _
    rw [norm_smul, Real.norm_of_nonneg hpow]
    have hG := norm_taylorAdRemainder_le hm1 x hZ Z'
    calc
      x ^ (m - 1) * ‖taylorAdRemainder (m - 1) x Z Z'‖
        ≤ x ^ (m - 1) * ((1 / ((m - 1)! : ℝ)) * ‖adPow Z (m - 1) Z'‖) :=
          mul_le_mul_of_nonneg_left hG hpow
      _ = (x ^ (m - 1) / ((m - 1)! : ℝ)) * ‖adPow Z (m - 1) Z'‖ := by ring
  · simp only [div_eq_mul_inv, mul_assoc, intervalIntegral.integral_mul_const, integral_pow]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_sub_one, one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hfac : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_fac : ((d ! : ℕ) : ℝ) = ((d : ℝ) * (((d - 1)! : ℕ) : ℝ)) ∨ d = 0 := by
      cases d with
      | zero => exact Or.inr rfl
      | succ r =>
        left
        simp [Nat.factorial_succ]
    rcases hd_fac with hdf | rfl
    · have hd0 : ((d : ℕ) : ℝ) ≠ 0 := by
        intro h
        have hd_eq : d = 0 := Nat.cast_eq_zero.mp h
        omega
      rw [hdf]
      field_simp [hd1, hd0, hfac]
    · norm_num at hm

end ExponentialDerivative

end Papers.arxiv_2607_07692
