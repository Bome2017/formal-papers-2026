module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2610_29510.AsymptoticEfficiency
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator
public import Papers.arxiv_2610_29510.WeightedIntegralExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Noise-Weighted Integral Operator and Noise Contrastive Estimation

This module formalizes the noise-weighted integral operator and noise contrastive estimation
(NCE) from Section 5.4 and Appendix C.4 of Nagai and Yano (2026), "A unified approach for
estimation of unnormalized models via Stein operators" (`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.nceL`, `Papers.arxiv_2610_29510.nceLStar`,
  `Papers.arxiv_2610_29510.nceH`, `Papers.arxiv_2610_29510.nceWeight`: NCE operators,
  generator, and posterior odds weight.
- `Papers.arxiv_2610_29510.nce_scoringRule_eq`, `Papers.arxiv_2610_29510.nce_steinOp_eq`,
  `Papers.arxiv_2610_29510.nce_scoringDivergence_eq`,
  `Papers.arxiv_2610_29510.nce_dirichletForm_eq`: explicit NCE formulas.
- `Papers.arxiv_2610_29510.nceJointDensity`, `Papers.arxiv_2610_29510.prodMarginalL`,
  `Papers.arxiv_2610_29510.prodMarginalLStar`, `Papers.arxiv_2610_29510.nceMarginalH`,
  `Papers.arxiv_2610_29510.nceMarginalScoringRule_eq`: binary label-marginalization
  representation.
- `Papers.arxiv_2610_29510.hasDKernel_nce`,
  `Papers.arxiv_2610_29510.isSteinPair_nce_of_indicator_mem`,
  `Papers.arxiv_2610_29510.fujiiNceH`, `Papers.arxiv_2610_29510.strictConcaveOn_fujiiNceH`,
  `Papers.arxiv_2610_29510.nce_isSteinScore`, and
  `Papers.arxiv_2610_29510.nce_isSteinScore_of_noise_eq_density`: kernel, Stein pair, Bregman
  generalization, closed-form Stein score, and efficiency under `n = p_{θ*}`.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`): Section 5.4 and Appendix C.4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2610_29510

private lemma partialDeriv_mul_log {X : Type*} {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (j : Fin d) {z : X} (hpz : p θ z ≠ 0)
    (hp_diff : DifferentiableAt ℝ (fun ϑ ↦ p ϑ z) θ) :
    p θ z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ =
      partialDeriv j (fun ϑ ↦ p ϑ z) θ := by
  rw [partialDeriv_def, ((hp_diff).hasFDerivAt.log hpz).fderiv, smul_apply, smul_eq_mul,
    ← partialDeriv_def]
  field_simp [hpz]

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

private lemma integrable_of_integral_eq_one {μ : Measure X} {q : X → ℝ}
    (hq : ∫ x, q x ∂μ = 1) : Integrable q μ := by
  by_contra hnot; rw [integral_undef hnot] at hq; norm_num at hq

private lemma integral_mul_pos_of_pos {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {g : X → ℝ} (hg_pos : ∀ x, 0 < g x)
    (hg_int : Integrable g μ) : 0 < ∫ x, g x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (hg_pos x).le) hg_int,
    show Function.support g = Set.univ from by ext x; simp [(hg_pos x).ne']]
  by_contra! hle
  have h1 := hp.integral_eq_one hθ
  rw [Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp hle), integral_zero_measure] at h1
  norm_num at h1

private lemma integral_mul_neg_of_neg {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {g : X → ℝ} (hg_neg : ∀ x, g x < 0)
    (hg_int : Integrable g μ) : ∫ x, g x ∂μ < 0 := by
  have hpos := integral_mul_pos_of_pos hp hθ (fun x ↦ neg_pos.mpr (hg_neg x)) hg_int.neg
  rw [integral_neg] at hpos; linarith

private lemma indicator_integral_pos {μ : Measure X} {S : Set X} (hS : MeasurableSet S)
    (hμS : 0 < μ S) {g : X → ℝ} (hg_pos : ∀ z, 0 < g z) (hg_int : Integrable g μ) :
    0 < ∫ z, S.indicator g z ∂μ := by
  rw [integral_indicator hS, integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z ↦
    (hg_pos z).le) hg_int.integrableOn, show Function.support g = Set.univ from by
      ext z; simp [(hg_pos z).ne'], Measure.restrict_apply_univ]; exact hμS

private lemma ae_zero_of_mul_nonpos {μ : Measure X} {r w : X → ℝ} (hw : ∀ z, 0 < w z)
    (hint : Integrable (fun z ↦ r z * w z) μ) (h0 : (∫ z, r z * w z ∂μ) = 0)
    (hle : ∀ᵐ z ∂μ, r z ≤ 0) : r =ᵐ[μ] 0 :=
  ((integral_eq_zero_iff_of_nonneg_ae (hle.mono fun z hz ↦ neg_nonneg.mpr
    (mul_nonpos_of_nonpos_of_nonneg hz (hw z).le)) hint.neg).mp
      (by simp [integral_neg, h0])).mono fun z hz ↦
        (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_right (hw z).ne'


/-! ### Coordinate Calculus Helpers -/

section CoordCalculus

private lemma hasGradientAt_comp_proj {m : ℕ} (k : Fin m) {φ : ℝ → ℝ} {φ' : ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hφ : HasDerivAt φ φ' (y k)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin m) ↦ φ (w k)) (EuclideanSpace.single k φ') y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let pk : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
      (EuclideanSpace.single k φ') = φ' • pk := by
    ext v; change ⟪EuclideanSpace.single k φ', v⟫_ℝ = φ' * v k
    simp [EuclideanSpace.inner_single_left]
  rw [hdual]; exact hφ.comp_hasFDerivAt y pk.hasFDerivAt

private lemma yGrad_comp_proj {X : Type*} {m : ℕ} (k : Fin m) (φ : ℝ → ℝ) {φ' : ℝ}
    (x : X) {y : EuclideanSpace ℝ (Fin m)} (hφ : HasDerivAt φ φ' (y k)) :
    yGrad (fun (_ : X) (w : EuclideanSpace ℝ (Fin m)) ↦ φ (w k)) x y =
      EuclideanSpace.single k φ' := by
  rw [yGrad_def, (hasGradientAt_comp_proj k hφ).gradient]

private lemma comp_proj0_eq (φ' : ℝ → ℝ) :
    (fun w : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (φ' (w 0))) =
      fun w ↦ (φ' ∘ EuclideanSpace.proj (0 : Fin 1)) w • EuclideanSpace.single (0 : Fin 1) 1 := by
  ext w i; obtain rfl : i = 0 := Fin.eq_zero i; simp [EuclideanSpace.single]

private lemma yHess_comp_proj {X : Type*} (φ φ' : ℝ → ℝ) {φ'' : ℝ}
    (x : X) {y : EuclideanSpace ℝ (Fin 1)} (hEv : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        yGrad (fun (_ : X) (u : EuclideanSpace ℝ (Fin 1)) ↦ φ (u 0)) x w) =ᶠ[𝓝 y]
      fun w ↦ EuclideanSpace.single (0 : Fin 1) (φ' (w 0))) (hφ' : HasDerivAt φ' φ'' (y 0)) :
    yHess (fun (_ : X) (w : EuclideanSpace ℝ (Fin 1)) ↦ φ (w 0)) x y =
      φ'' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  rw [yHess_def, hEv.fderiv_eq, comp_proj0_eq φ',
    ((hφ'.comp_hasFDerivAt y p0.hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 1) 1)).fderiv]
  ext v i; obtain rfl : i = 0 := Fin.eq_zero i; simp [p0, EuclideanSpace.single]

private lemma differentiableAt_yGrad_comp_proj0 {X : Type*} (φ φ' : ℝ → ℝ) {φ'' : ℝ}
    (x : X) {y : EuclideanSpace ℝ (Fin 1)} (hEv : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        yGrad (fun (_ : X) (u : EuclideanSpace ℝ (Fin 1)) ↦ φ (u 0)) x w) =ᶠ[𝓝 y]
      fun w ↦ EuclideanSpace.single (0 : Fin 1) (φ' (w 0))) (hφ' : HasDerivAt φ' φ'' (y 0)) :
    DifferentiableAt ℝ (yGrad (fun (_ : X) (w : EuclideanSpace ℝ (Fin 1)) ↦ φ (w 0)) x) y := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  rw [hEv.differentiableAt_iff, comp_proj0_eq φ']
  exact ((hφ'.comp_hasFDerivAt y p0.hasFDerivAt).smul_const
    (EuclideanSpace.single (0 : Fin 1) 1)).differentiableAt

private lemma strictConcaveOn_comp_proj0 {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) φ) :
    StrictConcaveOn ℝ {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0}
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) :=
  ⟨(convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap,
   fun _ hx _ hy hne ↦ hφ.2 hx hy fun h0 ↦
     hne (by ext i; obtain rfl : i = 0 := Fin.eq_zero i; exact h0)⟩

end CoordCalculus

/-! ### Noise-Weighted Integral Operator and Noise Contrastive Estimation (Section 5.4) -/

section NCEExample

/-- Positive half-line domain `{y : EuclideanSpace ℝ (Fin 1) | 0 < y 0}` for NCE and MLE. -/
def nceDomain : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 < y 0}

@[simp]
theorem mem_nceDomain (y : EuclideanSpace ℝ (Fin 1)) : y ∈ nceDomain ↔ 0 < y 0 := Iff.rfl

theorem isOpen_nceDomain : IsOpen nceDomain :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- Concave generator `h(x, y) = (1 + ν y_0) log(1 + ν y_0) - ν y_0 log(ν y_0)` for NCE
with noise-to-data ratio `ν > 0`. -/
def nceH {X : Type*} (ν : ℝ) (_ : X) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 + ν * y 0) * Real.log (1 + ν * y 0) - (ν * y 0) * Real.log (ν * y 0)

theorem nceH_def {X : Type*} (ν : ℝ) (x : X) (y : EuclideanSpace ℝ (Fin 1)) :
    nceH ν x y = (1 + ν * y 0) * Real.log (1 + ν * y 0) - (ν * y 0) * Real.log (ν * y 0) := rfl

/-- NCE posterior classification weight `w_θ(x) = ν n(x) / (p_θ(x) + ν n(x))`. -/
def nceWeight {X : Type*} {d : ℕ} (ν : ℝ) (n : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) : ℝ :=
  ν * n x / (p θ x + ν * n x)

theorem nceWeight_def {X : Type*} {d : ℕ} (ν : ℝ) (n : X → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    nceWeight ν n p θ x = ν * n x / (p θ x + ν * n x) := rfl

private lemma hasDerivAt_nceScalar {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + ν * s) * Real.log (1 + ν * s) - (ν * s) * Real.log (ν * s))
      (ν * Real.log (1 + ν * t) - ν * Real.log (ν * t)) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + ν * s) ν t :=
    by simpa using ((hasDerivAt_id t).const_mul ν).const_add 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ ν * s) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  refine ((hd1.mul (hd1.log (by positivity))).sub
    (hd2.mul (hd2.log (by positivity)))).congr_deriv ?_
  field_simp [(by positivity : 0 < 1 + ν * t).ne', (by positivity : 0 < ν * t).ne']; ring

private lemma hasDerivAt_nceScalar_deriv {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ν * Real.log (1 + ν * s) - ν * Real.log (ν * s))
      (-ν / (t * (1 + ν * t))) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + ν * s) ν t :=
    by simpa using ((hasDerivAt_id t).const_mul ν).const_add 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ ν * s) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  refine (((hd1.log (by positivity)).const_mul ν).sub
    ((hd2.log (by positivity)).const_mul ν)).congr_deriv ?_
  field_simp [ht.ne', (by positivity : 0 < 1 + ν * t).ne', (by positivity : 0 < ν * t).ne']; ring

theorem differentiableAt_nceH {X : Type*} {ν : ℝ} (hν : 0 < ν) (x : X)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ nceDomain) : DifferentiableAt ℝ (nceH ν x) y :=
  (hasGradientAt_comp_proj (0 : Fin 1) (hasDerivAt_nceScalar hν hy)).differentiableAt

theorem yGrad_nceH {X : Type*} {ν : ℝ} (hν : 0 < ν) (x : X)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ nceDomain) : yGrad (nceH ν) x y =
      EuclideanSpace.single (0 : Fin 1) (ν * Real.log (1 + ν * y 0) - ν * Real.log (ν * y 0)) :=
  yGrad_comp_proj (0 : Fin 1) _ x (hasDerivAt_nceScalar hν hy)

theorem yHess_nceH {X : Type*} {ν : ℝ} (hν : 0 < ν) (x : X)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ nceDomain) : yHess (nceH ν) x y =
      (-ν / (y 0 * (1 + ν * y 0))) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
  yHess_comp_proj (fun s : ℝ ↦ (1 + ν * s) * Real.log (1 + ν * s) - (ν * s) * Real.log (ν * s))
    (fun s : ℝ ↦ ν * Real.log (1 + ν * s) - ν * Real.log (ν * s)) x
    (eventually_of_mem (isOpen_nceDomain.mem_nhds hy) fun _ hw ↦ yGrad_nceH hν x hw)
    (hasDerivAt_nceScalar_deriv hν hy)

theorem differentiableAt_yGrad_nceH {X : Type*} {ν : ℝ} (hν : 0 < ν) (x : X)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ nceDomain) :
    DifferentiableAt ℝ (yGrad (nceH ν) x) y :=
  differentiableAt_yGrad_comp_proj0
    (fun s : ℝ ↦ (1 + ν * s) * Real.log (1 + ν * s) - (ν * s) * Real.log (ν * s))
    (fun s : ℝ ↦ ν * Real.log (1 + ν * s) - ν * Real.log (ν * s)) x
    (eventually_of_mem (isOpen_nceDomain.mem_nhds hy) fun _ hw ↦ yGrad_nceH hν x hw)
    (hasDerivAt_nceScalar_deriv hν hy)

theorem isNegDef_nceH {X : Type*} {ν : ℝ} (hν : 0 < ν) : IsNegDef (nceH (X := X) ν) nceDomain := by
  intro x y hy v hv
  rw [yHess_nceH hν x hy, smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, real_inner_self_eq_norm_sq]
  have hy0 : 0 < y 0 := hy
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hν) (by positivity))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- Fujii et al. (2026) Bregman-NCE generator
`h(x, y) = -(1 + ν y_0)(φ(1 / (1 + ν y_0)) + φ(ν y_0 / (1 + ν y_0)))`. -/
def fujiiNceH {X : Type*} (ν : ℝ) (φ : ℝ → ℝ) (_ : X) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 + ν * y 0) * (φ (1 / (1 + ν * y 0)) + φ (ν * y 0 / (1 + ν * y 0)))

theorem fujiiNceH_def {X : Type*} (ν : ℝ) (φ : ℝ → ℝ) (x : X) (y : EuclideanSpace ℝ (Fin 1)) :
    fujiiNceH ν φ x y =
      -(1 + ν * y 0) * (φ (1 / (1 + ν * y 0)) + φ (ν * y 0 / (1 + ν * y 0))) := rfl

/-- Strict concavity of the Fujii et al. (2026) Bregman-NCE generator on `nceDomain`
for any strictly convex `φ : (0, 1) → ℝ`. -/
theorem strictConcaveOn_fujiiNceH {X : Type*} {ν : ℝ} (hν : 0 < ν) {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) φ) (x : X) :
    StrictConcaveOn ℝ nceDomain (fujiiNceH ν φ x) := by
  refine strictConcaveOn_comp_proj0 (φ := fun s : ℝ ↦
    -(1 + ν * s) * (φ (1 / (1 + ν * s)) + φ (ν * s / (1 + ν * s))))
    ⟨convex_Ioi (0 : ℝ), fun t₁ ht₁ t₂ ht₂ hne a b ha hb hab ↦ ?_⟩
  let t : ℝ := a * t₁ + b * t₂
  have ht1 : 0 < t₁ := ht₁.out; have ht2 : 0 < t₂ := ht₂.out
  have h1t1 : 0 < 1 + ν * t₁ := by positivity
  have h1t2 : 0 < 1 + ν * t₂ := by positivity
  have h1t_eq : 1 + ν * t = a * (1 + ν * t₁) + b * (1 + ν * t₂) := by
    dsimp only [t]; calc 1 + ν * (a * t₁ + b * t₂) = (a + b) + ν * (a * t₁ + b * t₂) := by rw [hab]
      _ = a * (1 + ν * t₁) + b * (1 + ν * t₂) := by ring
  have h1t : 0 < 1 + ν * t := h1t_eq ▸ by positivity
  let l₁ : ℝ := a * (1 + ν * t₁) / (1 + ν * t)
  let l₂ : ℝ := b * (1 + ν * t₂) / (1 + ν * t)
  have hl12 : l₁ + l₂ = 1 := by dsimp only [l₁, l₂]; rw [← add_div, ← h1t_eq, div_self h1t.ne']
  have hne1 : 1 / (1 + ν * t₁) ≠ 1 / (1 + ν * t₂) := fun h ↦ hne (mul_left_cancel₀ hν.ne'
    (add_left_cancel (by simpa only [one_div, inv_inv] using congrArg Inv.inv h)))
  have h1 : φ (l₁ * (1 / (1 + ν * t₁)) + l₂ * (1 / (1 + ν * t₂))) <
      l₁ * φ (1 / (1 + ν * t₁)) + l₂ * φ (1 / (1 + ν * t₂)) := by
    simpa only [smul_eq_mul] using hφ.2 ⟨by positivity, (div_lt_one h1t1).mpr
      (by linarith [mul_pos hν ht1])⟩ ⟨by positivity, (div_lt_one h1t2).mpr
      (by linarith [mul_pos hν ht2])⟩ hne1 (div_pos (mul_pos ha h1t1) h1t)
      (div_pos (mul_pos hb h1t2) h1t) hl12
  have hx1 : ν * t₁ / (1 + ν * t₁) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one h1t1).mpr (by linarith [ht1])⟩
  have hx2 : ν * t₂ / (1 + ν * t₂) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one h1t2).mpr (by linarith [ht2])⟩
  have h2 : φ (l₁ * (ν * t₁ / (1 + ν * t₁)) + l₂ * (ν * t₂ / (1 + ν * t₂))) <
      l₁ * φ (ν * t₁ / (1 + ν * t₁)) + l₂ * φ (ν * t₂ / (1 + ν * t₂)) := by
    simpa only [smul_eq_mul] using hφ.2 hx1 hx2 (fun h ↦ hne1 (by
      have e1 : 1 - ν * t₁ / (1 + ν * t₁) = 1 / (1 + ν * t₁) := by field_simp [h1t1.ne']; ring
      have e2 : 1 - ν * t₂ / (1 + ν * t₂) = 1 / (1 + ν * t₂) := by field_simp [h1t2.ne']; ring
      exact e1 ▸ e2 ▸ congrArg (1 - ·) h))
      (div_pos (mul_pos ha h1t1) h1t) (div_pos (mul_pos hb h1t2) h1t) hl12
  rw [show l₁ * (1 / (1 + ν * t₁)) + l₂ * (1 / (1 + ν * t₂)) = 1 / (1 + ν * t) from by
    dsimp only [l₁, l₂]; field_simp [h1t1.ne', h1t2.ne', h1t.ne']; exact hab] at h1
  rw [show l₁ * (ν * t₁ / (1 + ν * t₁)) + l₂ * (ν * t₂ / (1 + ν * t₂)) = ν * t / (1 + ν * t)
    from by dsimp only [l₁, l₂, t]; field_simp [h1t1.ne', h1t2.ne', h1t.ne']] at h2
  have hmul := mul_lt_mul_of_neg_left (add_lt_add h1 h2) (neg_neg_of_pos h1t)
  rw [show -(1 + ν * t) * (l₁ * φ (1 / (1 + ν * t₁)) + l₂ * φ (1 / (1 + ν * t₂)) +
      (l₁ * φ (ν * t₁ / (1 + ν * t₁)) + l₂ * φ (ν * t₂ / (1 + ν * t₂)))) =
      a * (-(1 + ν * t₁) * (φ (1 / (1 + ν * t₁)) + φ (ν * t₁ / (1 + ν * t₁)))) +
      b * (-(1 + ν * t₂) * (φ (1 / (1 + ν * t₂)) + φ (ν * t₂ / (1 + ν * t₂)))) from by
    dsimp only [l₁, l₂]; field_simp [h1t.ne']; ring] at hmul
  simpa only [smul_eq_mul] using hmul

theorem strictConcaveOn_nceH {X : Type*} {ν : ℝ} (hν : 0 < ν) (x : X) :
    StrictConcaveOn ℝ nceDomain (nceH ν x) := by
  refine (strictConcaveOn_fujiiNceH hν (strictConvexOn_of_deriv2_pos (convex_Ioo 0 1)
    (continuousOn_id.mul (Real.continuousOn_log.mono fun _ hs ↦ ne_of_gt hs.1)) fun s hs ↦ by
      rw [interior_Ioo] at hs; have hs_pos : 0 < s := hs.1
      have h1 : deriv (fun u : ℝ ↦ u * Real.log u) =ᶠ[𝓝 s] fun u ↦ Real.log u + 1 :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hs_pos) fun u (hu : 0 < u) ↦
          (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).congr_deriv
            (by simp [hu.ne'])).deriv
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
        show (id * Real.log : ℝ → ℝ) = fun u ↦ u * Real.log u from rfl, h1.deriv_eq,
        (by simpa using (Real.hasDerivAt_log hs_pos.ne').add_const 1 :
          HasDerivAt (fun u : ℝ ↦ Real.log u + 1) s⁻¹ s).deriv]
      exact inv_pos.mpr hs_pos) x).congr fun y hy ↦ ?_
  have hy0 : 0 < y 0 := hy
  simp only [nceH_def, fujiiNceH_def, Pi.mul_apply, id_eq, one_div]; rw [Real.log_inv,
    Real.log_div (by positivity : 0 < ν * y 0).ne' (by positivity : 0 < 1 + ν * y 0).ne']
  field_simp [(by positivity : 0 < 1 + ν * y 0).ne']; ring

/-- Noise-weighted integral operator `L f(x) = n(x) ∫ z, f(z) dμ(z)` for NCE. -/
def nceL (μ : Measure X) (n : X → ℝ) (f : X → ℝ) (x : X) : EuclideanSpace ℝ (Fin 1) :=
  weightedIntegralL μ n (fun _ ↦ 1) f x

theorem nceL_def (μ : Measure X) (n : X → ℝ) (f : X → ℝ) (x : X) :
    nceL μ n f x = EuclideanSpace.single (0 : Fin 1) (n x * ∫ z, f z ∂μ) := by
  simp [nceL, weightedIntegralL_def]

/-- Formal adjoint `LStar V(x) = ∫ z, V_0(z) n(z) dμ(z)` for NCE. -/
def nceLStar (μ : Measure X) (n : X → ℝ) (V : X → EuclideanSpace ℝ (Fin 1)) (x : X) : ℝ :=
  weightedIntegralLStar μ n (fun _ ↦ 1) V x

theorem nceLStar_def (μ : Measure X) (n : X → ℝ) (V : X → EuclideanSpace ℝ (Fin 1)) (x : X) :
    nceLStar μ n V x = ∫ z, V z 0 * n z ∂μ := by
  simp [nceLStar, weightedIntegralLStar_def]

private lemma nce_u_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (n : X → ℝ) (x : X) :
    (p θ x)⁻¹ • nceL μ n (p θ) x = EuclideanSpace.single (0 : Fin 1) (n x / p θ x) := by
  ext i; obtain rfl : i = 0 := Fin.eq_zero i
  simp only [nceL, weightedIntegralL_apply, mul_one, hp.integral_eq_one hθ, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]; ring

private lemma nce_u_mem {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {n : X → ℝ} (hn : ∀ x, 0 < n x) (x : X) :
    (p θ x)⁻¹ • nceL μ n (p θ) x ∈ nceDomain := by
  rw [nce_u_eq hp hθ n x, mem_nceDomain]; simp [EuclideanSpace.single, div_pos (hn x) (hp.pos hθ x)]

private lemma nce_steinDiff_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (n f : X → ℝ) (z : X) :
    steinDiff (nceL μ n) p θ f z =
      EuclideanSpace.single (0 : Fin 1) ((n z / p θ z) * (densityExpect μ (p θ) f - f z)) := by
  change steinDiff (weightedIntegralL μ n (fun _ ↦ 1)) p θ f z = _
  rw [steinDiff_weightedIntegral μ n (fun _ ↦ 1) p θ f (hp.pos hθ z).ne']
  simp_rw [mul_one, mul_comm _ (p θ _)]; rw [hp.integral_eq_one hθ, mul_one, ← densityExpect_def]

/-- Explicit NCE scoring rule formula (Section 5.4):
`S(x, p_θ) = -log(1 - w_θ(x)) - ν E_n[log w_θ(W)]`. -/
theorem nce_scoringRule_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {ν : ℝ} (hν : 0 < ν)
    {n : X → ℝ} (hn : ∀ x, 0 < n x) (x : X) :
    unifiedScoringRule (nceL μ n) (nceLStar μ n) (nceH ν) x (p θ) =
      -Real.log (1 - nceWeight ν n p θ x) -
        ν * densityExpect μ n (fun z ↦ Real.log (nceWeight ν n p θ z)) := by
  have hw_ratio : ∀ z, nceWeight ν n p θ z = (ν * (n z / p θ z)) / (1 + ν * (n z / p θ z)) :=
    fun z ↦ by rw [nceWeight_def]; field_simp [(hp.pos hθ z).ne']
  have hgrad : ∀ z, yGrad (nceH ν) z ((p θ z)⁻¹ • nceL μ n (p θ) z) =
      EuclideanSpace.single (0 : Fin 1) (-ν * Real.log (nceWeight ν n p θ z)) := fun z ↦ by
    rw [yGrad_nceH hν z (nce_u_mem hp hθ hn z), nce_u_eq hp hθ n z]
    simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]; congr 1
    rw [hw_ratio z, Real.log_div (by positivity [hp.pos hθ z, hn z])
      (by positivity [hp.pos hθ z, hn z])]; ring
  rw [unifiedScoringRule_def, hgrad x, show nceLStar μ n
    (fun z ↦ yGrad (nceH ν) z ((p θ z)⁻¹ • nceL μ n (p θ) z)) x =
    -ν * densityExpect μ n (fun z ↦ Real.log (nceWeight ν n p θ z)) from by
    simp_rw [hgrad]; rw [nceLStar_def, (funext fun z ↦ by simp [EuclideanSpace.single]; ring :
      (fun z ↦ (EuclideanSpace.single (0 : Fin 1) (-ν * Real.log (nceWeight ν n p θ z))) 0 * n z) =
        fun z ↦ (-ν) * (n z * Real.log (nceWeight ν n p θ z))),
      integral_const_mul, densityExpect_def],
    nce_u_eq hp hθ n x, nceH_def, EuclideanSpace.inner_single_left]
  simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, conj_trivial]
  have hden1 : p θ x + ν * n x ≠ 0 := by positivity [hp.pos hθ x, hn x]
  have hden2 : ν * n x + p θ x ≠ 0 := by positivity [hp.pos hθ x, hn x]
  rw [show 1 - nceWeight ν n p θ x = (1 + ν * (n x / p θ x))⁻¹ from by
    rw [nceWeight_def]; field_simp [(hp.pos hθ x).ne', hden1, hden2]; ring,
    Real.log_inv, neg_neg, hw_ratio x, Real.log_div (mul_pos hν (div_pos (hn x) (hp.pos hθ x))).ne'
      (add_pos zero_lt_one (mul_pos hν (div_pos (hn x) (hp.pos hθ x)))).ne']; ring

/-- Explicit NCE Stein operator formula (Section 5.4):
`A_θ f(x) = -E_θ[w_θ(X)(E_θ[f(X)] - f(X))] + w_θ(x)(E_θ[f(X)] - f(x))`. -/
theorem nce_steinOp_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {ν : ℝ} (hν : 0 < ν)
    {n : X → ℝ} (hn : ∀ x, 0 < n x) (f : X → ℝ) (x : X) :
    steinOp (nceL μ n) (nceLStar μ n) (nceH ν) p θ f x = -densityExpect μ (p θ)
        (fun z ↦ nceWeight ν n p θ z * (densityExpect μ (p θ) f - f z)) +
        nceWeight ν n p θ x * (densityExpect μ (p θ) f - f x) := by
  have hV : ∀ z, yHess (nceH ν) z ((p θ z)⁻¹ • nceL μ n (p θ) z) (steinDiff (nceL μ n) p θ f z) =
      EuclideanSpace.single (0 : Fin 1)
        (-ν * (1 - nceWeight ν n p θ z) * (densityExpect μ (p θ) f - f z)) := fun z ↦ by
    rw [yHess_nceH hν z (nce_u_mem hp hθ hn z), smul_apply, ContinuousLinearMap.id_apply,
      nce_steinDiff_eq hp hθ n f z, nce_u_eq hp hθ n z]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    have hden : p θ z + ν * n z ≠ 0 := by positivity [hp.pos hθ z, hn z]
    simp only [EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      nceWeight_def]; field_simp [(hp.pos hθ z).ne', (hn z).ne', hden]; ring
  rw [steinOp_def, nceLStar_def, show (fun z ↦ (yHess (nceH ν) z ((p θ z)⁻¹ • nceL μ n (p θ) z)
      (steinDiff (nceL μ n) p θ f z)) 0 * n z) =
      fun z ↦ -(p θ z * (nceWeight ν n p θ z * (densityExpect μ (p θ) f - f z))) from
      funext fun z ↦ by
        rw [hV z]; simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, nceWeight_def]
        have hden : p θ z + ν * n z ≠ 0 := by positivity [hp.pos hθ z, hn z]
        field_simp [hden]; ring,
    integral_neg, ← densityExpect_def, hV x, nce_u_eq hp hθ n x, EuclideanSpace.inner_single_left]
  simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, conj_trivial, nceWeight_def]
  have hden : p θ x + ν * n x ≠ 0 := by positivity [hp.pos hθ x, hn x]
  field_simp [(hp.pos hθ x).ne', hden]; ring

/-- Explicit NCE statistical divergence formula (Section 5.4):
`D(p_{θ*} ‖ p_θ) = E_{θ*}[log((1 - w_{θ*}(X)) / (1 - w_θ(X)))] + ν E_n[log(w_{θ*}(W) / w_θ(W))]`. -/
theorem nce_scoringDivergence_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) (hθ : θ ∈ Θ)
    {ν : ℝ} (hν : 0 < ν) {n : X → ℝ} (hn : ∀ x, 0 < n x)
    (hint1 : Integrable (fun x ↦ p θStar x * Real.log (1 - nceWeight ν n p θStar x)) μ)
    (hint2 : Integrable (fun x ↦ p θStar x * Real.log (1 - nceWeight ν n p θ x)) μ)
    (hintn1 : Integrable (fun z ↦ n z * Real.log (nceWeight ν n p θStar z)) μ)
    (hintn2 : Integrable (fun z ↦ n z * Real.log (nceWeight ν n p θ z)) μ) :
    scoringDivergence μ (unifiedScoringRule (nceL μ n) (nceLStar μ n) (nceH ν)) (p θStar) (p θ) =
      densityExpect μ (p θStar) (fun x ↦ Real.log ((1 - nceWeight ν n p θStar x) /
        (1 - nceWeight ν n p θ x))) + ν * densityExpect μ n (fun z ↦ Real.log
          (nceWeight ν n p θStar z / nceWeight ν n p θ z)) := by
  have hE : ∀ ϑ ∈ Θ, Integrable (fun x ↦ p θStar x * Real.log (1 - nceWeight ν n p ϑ x)) μ →
      densityExpect μ (p θStar) (fun x ↦ unifiedScoringRule (nceL μ n) (nceLStar μ n) (nceH ν)
        x (p ϑ)) = -densityExpect μ (p θStar) (fun x ↦ Real.log (1 - nceWeight ν n p ϑ x)) -
        ν * densityExpect μ n (fun z ↦ Real.log (nceWeight ν n p ϑ z)) := fun ϑ hϑ hint ↦ by
    let c : ℝ := ν * densityExpect μ n (fun z ↦ Real.log (nceWeight ν n p ϑ z))
    have hint_neg : Integrable (fun x ↦ -(p θStar x * Real.log (1 - nceWeight ν n p ϑ x))) μ :=
      hint.neg
    rw [densityExpect_def, show (fun x ↦ p θStar x * unifiedScoringRule (nceL μ n) (nceLStar μ n)
        (nceH ν) x (p ϑ)) = fun x ↦ -(p θStar x * Real.log (1 - nceWeight ν n p ϑ x)) -
          c * p θStar x from funext fun x ↦ by
            simp only [nce_scoringRule_eq hp hϑ hν hn x, c]; ring,
      integral_sub hint_neg
        ((integrable_of_integral_eq_one (hp.integral_eq_one hθStar)).const_mul c),
      integral_neg, integral_const_mul, hp.integral_eq_one hθStar, mul_one, ← densityExpect_def]
  rw [scoringDivergence_def, hE θ hθ hint2, hE θStar hθStar hint1]
  have h1w : ∀ ϑ ∈ Θ, ∀ x, 0 < 1 - nceWeight ν n p ϑ x := fun ϑ hϑ x ↦ by
    rw [nceWeight_def, sub_pos, div_lt_one (by positivity [hp.pos hϑ x, hn x])]
    linarith [hp.pos hϑ x]
  have hw_pos : ∀ ϑ ∈ Θ, ∀ z, 0 < nceWeight ν n p ϑ z := fun ϑ hϑ z ↦ by
    rw [nceWeight_def]; exact div_pos (mul_pos hν (hn z)) (by positivity [hp.pos hϑ z, hn z])
  simp only [densityExpect_def, show (fun x ↦ p θStar x *
        Real.log ((1 - nceWeight ν n p θStar x) / (1 - nceWeight ν n p θ x))) =
      fun x ↦ p θStar x * Real.log (1 - nceWeight ν n p θStar x) -
        p θStar x * Real.log (1 - nceWeight ν n p θ x) from funext fun x ↦ by
          rw [Real.log_div (h1w θStar hθStar x).ne' (h1w θ hθ x).ne', mul_sub],
    show (fun z ↦ n z * Real.log (nceWeight ν n p θStar z / nceWeight ν n p θ z)) =
      fun z ↦ n z * Real.log (nceWeight ν n p θStar z) -
        n z * Real.log (nceWeight ν n p θ z) from funext fun z ↦ by
          rw [Real.log_div (hw_pos θStar hθStar z).ne' (hw_pos θ hθ z).ne', mul_sub],
    integral_sub hint1 hint2, integral_sub hintn1 hintn2]; ring

/-- Explicit NCE Dirichlet form formula (Section 5.4):
`E_θ(f, g) = E_θ[w_θ(X)(f(X) - E_θ[f(X)])(g(X) - E_θ[g(X)])]`. -/
theorem nce_dirichletForm_eq {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {ν : ℝ} (hν : 0 < ν)
    {n : X → ℝ} (hn : ∀ x, 0 < n x) (f g : X → ℝ) :
    dirichletForm μ (nceL μ n) (nceH ν) p θ f g = densityExpect μ (p θ) (fun x ↦
      nceWeight ν n p θ x * (f x - densityExpect μ (p θ) f) * (g x - densityExpect μ (p θ) g)) := by
  rw [dirichletForm_def, ← densityExpect_neg]
  refine congrArg (densityExpect μ (p θ)) (funext fun x ↦ ?_)
  rw [yHess_nceH hν x (nce_u_mem hp hθ hn x), smul_apply, ContinuousLinearMap.id_apply,
    nce_steinDiff_eq hp hθ n f x, nce_steinDiff_eq hp hθ n g x, nce_u_eq hp hθ n x,
    inner_smul_left, EuclideanSpace.inner_single_left]
  have hden : p θ x + ν * n x ≠ 0 := by positivity [hp.pos hθ x, hn x]
  simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, conj_trivial, nceWeight_def]
  field_simp [(hp.pos hθ x).ne', (hn x).ne', hden]; ring

/-- Joint density on `X' × Bool` in Remark `\label{rem:NCEMarginalization}`:
`p_θ(x, false) = (ν / (1 + ν)) n(x)` and `p_θ(x, true) = (1 / (1 + ν)) q_θ(x)`. -/
def nceJointDensity {X' : Type*} (ν : ℝ) (n : X' → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → X' → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (xz : X' × Bool) : ℝ :=
  if xz.2 then (1 / (1 + ν)) * q θ xz.1 else (ν / (1 + ν)) * n xz.1

/-- Product marginalization operator `\L f(x, z) = (∫ f(x', z) dμ'(x'), f(x, false) + f(x, true))`
on `X' × Bool` (`\eqref{eq:MarginalizationOperator}`, Remark `\label{rem:NCEMarginalization}`). -/
def prodMarginalL {X' : Type*} [MeasurableSpace X'] (μ' : Measure X')
    (f : X' × Bool → ℝ) (xz : X' × Bool) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![∫ x', f (x', xz.2) ∂μ', ∫ z' : Bool, f (xz.1, z') ∂Measure.count]

/-- Formal adjoint `\L^* V(x, z) = ∫ V_0(x', z) dμ'(x') + ∑_{z'} V_1(x, z')` on `X' × Bool`
(`\eqref{eq:MarginalizationOperatorAdjoint}`, Remark `\label{rem:NCEMarginalization}`). -/
def prodMarginalLStar {X' : Type*} [MeasurableSpace X'] (μ' : Measure X')
    (V : X' × Bool → EuclideanSpace ℝ (Fin 2)) (xz : X' × Bool) : ℝ :=
  (∫ x', V (x', xz.2) 0 ∂μ') + ∫ z' : Bool, V (xz.1, z') 1 ∂Measure.count

/-- Second-coordinate logarithmic generator `h((x, z), y) = log y_1` in Remark
`\label{rem:NCEMarginalization}`. -/
def nceMarginalH {X' : Type*} (_ : X' × Bool) (y : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.log (y 1)

private lemma integral_bool_count (g : Bool → ℝ) :
    (∫ z : Bool, g z ∂Measure.count) = g false + g true := by
  rw [integral_fintype Integrable.of_finite]; simp [add_comm]

/-- **Remark.** Under the product marginalization operator on
`X' × Bool` and `h((x, z), y) = log y_1`, the induced scoring rule equals the binary conditional
NCE log-loss `-(1 - z) log w_θ(x) - z log(1 - w_θ(x))`. -/
theorem nceMarginalScoringRule_eq {X' : Type*} [MeasurableSpace X'] (μ' : Measure X')
    {ν : ℝ} (hν : 0 < ν) {n : X' → ℝ} (hn : ∀ x, 0 < n x)
    {q : EuclideanSpace ℝ (Fin d) → X' → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hq : ∀ x, 0 < q θ x) (x : X') (z : Bool) :
    unifiedScoringRule (prodMarginalL μ') (prodMarginalLStar μ') nceMarginalH
        (x, z) (nceJointDensity ν n q θ) =
      -(if z then (0 : ℝ) else 1) * Real.log (nceWeight ν n q θ x) -
        (if z then (1 : ℝ) else 0) * Real.log (1 - nceWeight ν n q θ x) := by
  let pj : X' × Bool → ℝ := nceJointDensity ν n q θ
  let u : X' × Bool → EuclideanSpace ℝ (Fin 2) := fun w ↦ (pj w)⁻¹ • prodMarginalL μ' pj w
  have hu1_eq : ∀ w : X' × Bool, u w 1 =
      (pj w)⁻¹ * ((1 / (1 + ν)) * q θ w.1 + (ν / (1 + ν)) * n w.1) := fun ⟨x', z'⟩ ↦ by
    dsimp only [u, prodMarginalL]; rw [integral_bool_count]; simp [pj, nceJointDensity, add_comm]
  have hu1_pos : ∀ w : X' × Bool, 0 < u w 1 := fun ⟨x', z'⟩ ↦ by
    rw [hu1_eq]; exact mul_pos (inv_pos.mpr (by
      cases z' <;> simp only [pj, nceJointDensity, Bool.false_eq_true, ↓reduceIte] <;>
        positivity [hn x', hq x'])) (by positivity [hq x', hn x'])
  have hgrad : ∀ w : X' × Bool, yGrad nceMarginalH w (u w) =
      EuclideanSpace.single (1 : Fin 2) (u w 1)⁻¹ :=
    fun w ↦ yGrad_comp_proj (1 : Fin 2) Real.log w (Real.hasDerivAt_log (hu1_pos w).ne')
  have hden : 0 < q θ x + ν * n x := by positivity [hq x, hn x]
  have h1ν : 0 < 1 + ν := by positivity
  rw [unifiedScoringRule_def, show prodMarginalLStar μ' (fun w ↦ yGrad nceMarginalH w (u w))
    (x, z) = 1 from by
      simp_rw [hgrad]; rw [prodMarginalLStar, show (∫ x', (EuclideanSpace.single (1 : Fin 2)
        (u (x', z) 1)⁻¹) 0 ∂μ') = 0 from by simp [EuclideanSpace.single], zero_add,
        integral_bool_count]
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, hu1_eq, pj,
        nceJointDensity, Bool.false_eq_true]; field_simp [hden.ne', h1ν.ne']; ring,
    hgrad (x, z), EuclideanSpace.inner_single_left]
  simp only [conj_trivial]; rw [inv_mul_cancel₀ (hu1_pos (x, z)).ne', add_sub_cancel_right]
  change Real.log (u (x, z) 1) = _; rw [hu1_eq (x, z)]
  cases z
  · rw [show (pj (x, false))⁻¹ * ((1 / (1 + ν)) * q θ x + (ν / (1 + ν)) * n x) =
      (nceWeight ν n q θ x)⁻¹ from by
        simp only [pj, nceJointDensity, Bool.false_eq_true, ↓reduceIte, nceWeight_def]
        field_simp [hν.ne', (hn x).ne', h1ν.ne', hden.ne'], Real.log_inv]; simp
  · rw [show (pj (x, true))⁻¹ * ((1 / (1 + ν)) * q θ x + (ν / (1 + ν)) * n x) =
      (1 - nceWeight ν n q θ x)⁻¹ from by
        simp only [pj, nceJointDensity, ↓reduceIte, nceWeight_def]
        field_simp [(hq x).ne', h1ν.ne', hden.ne']; ring, Real.log_inv]; simp

/-- **Proposition.** When `n(x) > 0` for all `x`, the NCE operator
`nceL` satisfies `HasDKernel`. -/
theorem hasDKernel_nce {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {n : X → ℝ} (hn : ∀ x, 0 < n x) :
    HasDKernel μ Θ p (weightedIntegralDomL μ (fun _ ↦ 1)) (nceL μ n) :=
  hasDKernel_weightedIntegral hp hn (fun _ ↦ zero_lt_one) fun θ hθ ↦ by
    simpa only [mul_one] using integrable_of_integral_eq_one (hp.integral_eq_one hθ)

/-- **Proposition.** If `h_{yy}(x, y) < 0` on `Y` and
`1_{\{p_{\theta*} / p_\theta > 1\}} \in F_\theta` for all `θ*, θ ∈ Θ`, then `(A_\theta, F_\theta)`
is a Stein pair for NCE. -/
theorem isSteinPair_nce_of_indicator_mem {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {n : X → ℝ} (hn : ∀ x, 0 < n x)
    {Y : Set (EuclideanSpace ℝ (Fin 1))} {h : X → EuclideanSpace ℝ (Fin 1) → ℝ}
    (huY : ∀ θ ∈ Θ, ∀ x, (p θ x)⁻¹ • nceL μ n (p θ) x ∈ Y) (hNegDef : IsNegDef h Y)
    (F : EuclideanSpace ℝ (Fin d) → Set (X → ℝ))
    (hClass : ∀ θ ∈ Θ, IsSteinClass μ Θ p (weightedIntegralDomL μ (fun _ ↦ 1))
      (nceL μ n) (weightedIntegralDomLStar μ n) (nceLStar μ n) h θ (F θ))
    (hInd : ∀ θStar ∈ Θ, ∀ θ ∈ Θ,
      Set.indicator {x | (1 : ℝ) < p θStar x / p θ x} (fun _ ↦ (1 : ℝ)) ∈ F θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsSteinPair μ Θ (nceL μ n) (nceLStar μ n) h p θ (F θ) := by
  refine isSteinPair_weightedIntegral_of_indicator_mem hp hn (fun _ ↦ zero_lt_one)
    (fun ϑ hϑ ↦ by simpa only [mul_one] using integrable_of_integral_eq_one (hp.integral_eq_one hϑ))
    huY hNegDef F hClass (fun θStar hθStar ϑ hϑ ↦ ?_) hθ
  simp only [mul_one, hp.integral_eq_one hθStar, hp.integral_eq_one hϑ, div_one]
  exact hInd θStar hθStar ϑ hϑ

/-- Specialization of Proposition `\label{prp:SteinFormContractionNCE}` to `nceH`. -/
theorem isSteinPair_nceH_of_indicator_mem {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {ν : ℝ} (hν : 0 < ν) {n : X → ℝ} (hn : ∀ x, 0 < n x)
    (F : EuclideanSpace ℝ (Fin d) → Set (X → ℝ))
    (hClass : ∀ θ ∈ Θ, IsSteinClass μ Θ p (weightedIntegralDomL μ (fun _ ↦ 1))
      (nceL μ n) (weightedIntegralDomLStar μ n) (nceLStar μ n) (nceH ν) θ (F θ))
    (hInd : ∀ θStar ∈ Θ, ∀ θ ∈ Θ,
      Set.indicator {x | (1 : ℝ) < p θStar x / p θ x} (fun _ ↦ (1 : ℝ)) ∈ F θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    IsSteinPair μ Θ (nceL μ n) (nceLStar μ n) (nceH ν) p θ (F θ) :=
  isSteinPair_nce_of_indicator_mem hp hn (fun _ hϑ ↦ nce_u_mem hp hϑ hn)
    (isNegDef_nceH hν) F hClass hInd hθ

/-- Normalization constant `C_{θ, j} = E_θ[∂_{θ_j} log p_θ / w_θ] E_θ[w_θ⁻¹]⁻¹` for NCE
(`Proposition \label{prp:SteinScoreNCE}`). -/
def nceScoreConst (μ : Measure X) (ν : ℝ) (n : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  densityExpect μ (p θ)
    (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ / nceWeight ν n p θ x) *
  (densityExpect μ (p θ) (fun x ↦ (nceWeight ν n p θ x)⁻¹))⁻¹

/-- Closed-form NCE Stein score function `ψ_{θ, j}(x) = (∂_{θ_j} log p_θ(x) - C_{θ, j}) / w_θ(x)`
(`Proposition \label{prp:SteinScoreNCE}`). -/
def nceSteinScore (μ : Measure X) (ν : ℝ) (n : X → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) (x : X) : ℝ :=
  (partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ - nceScoreConst μ ν n p θ j) / nceWeight ν n p θ x

/-- **Proposition.** Closed-form Stein score functions for NCE. -/
theorem nce_isSteinScore {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {j : Fin d} {ν : ℝ} (hν : 0 < ν)
    {n : X → ℝ} (hn : ∀ x, 0 < n x) (hp_diff : ∀ z, DifferentiableAt ℝ (fun ϑ ↦ p ϑ z) θ)
    (hFisher_int : Integrable (fun z ↦ p θ z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) μ)
    (hFisher_mean : densityExpect μ (p θ) (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) = 0)
    (hNum_int : Integrable (fun x ↦
      p θ x * (partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ / nceWeight ν n p θ x)) μ)
    (hDenom_int : Integrable (fun x ↦ p θ x * (nceWeight ν n p θ x)⁻¹) μ)
    (hDom : nceSteinScore μ ν n p θ j ∈
      domSteinOp μ p (weightedIntegralDomL μ (fun _ ↦ 1)) (nceL μ n)
        (weightedIntegralDomLStar μ n) (nceLStar μ n) (nceH ν) θ) :
    IsSteinScore μ p (weightedIntegralDomL μ (fun _ ↦ 1)) (nceL μ n)
      (weightedIntegralDomLStar μ n) (nceLStar μ n) (nceH ν) θ j (nceSteinScore μ ν n p θ j) := by
  have hI1 : (∫ w, p θ w * (1 : ℝ) ∂μ) = 1 := by simp [hp.integral_eq_one hθ]
  have hyy_eq : ∀ z, weightedIntegralHyy μ (nceH ν) n (fun _ ↦ 1) p θ z =
      -ν / ((n z / p θ z) * (1 + ν * (n z / p θ z))) := fun z ↦ by
    change ⟪yHess (nceH ν) z ((p θ z)⁻¹ • nceL μ n (p θ) z) _, _⟫_ℝ = _
    rw [yHess_nceH hν z (nce_u_mem hp hθ hn z), nce_u_eq hp hθ n z,
      smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hfac_eq : ∀ z, (weightedIntegralHyy μ (nceH ν) n (fun _ ↦ 1) p θ z)⁻¹ *
      (p θ z / (n z * 1)) ^ 2 = -(nceWeight ν n p θ z)⁻¹ := fun z ↦ by
    have hden : p θ z + ν * n z ≠ 0 := by positivity [hp.pos hθ z, hn z]
    rw [hyy_eq z, nceWeight_def]; field_simp [(hp.pos hθ z).ne', (hn z).ne', hν.ne', hden]
  have hnum_pt : (fun z ↦ (partialDeriv j (fun ϑ ↦ p ϑ z) θ /
        weightedIntegralHyy μ (nceH ν) n (fun _ ↦ 1) p θ z) *
        (p θ z / (n z * ∫ w, p θ w * (1 : ℝ) ∂μ)) ^ 2 * (1 : ℝ)) =
      fun z ↦ -(p θ z * (partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ /
        nceWeight ν n p θ z)) := funext fun z ↦ by
    rw [hI1, ← partialDeriv_mul_log j (hp.pos hθ z).ne' (hp_diff z), div_eq_mul_inv, mul_one,
      mul_assoc, hfac_eq z]; ring
  have hden_pt : (fun z ↦ (p θ z * (1 : ℝ) / weightedIntegralHyy μ (nceH ν) n (fun _ ↦ 1) p θ z) *
        (p θ z / (n z * ∫ w, p θ w * (1 : ℝ) ∂μ)) ^ 2 * (1 : ℝ)) =
      fun z ↦ -(p θ z * (nceWeight ν n p θ z)⁻¹) := funext fun z ↦ by
    rw [hI1, mul_one, mul_one, div_eq_mul_inv, mul_assoc, hfac_eq z]; ring
  have hψTilde_eq : weightedIntegralPsiTilde μ (nceH ν) n (fun _ ↦ 1) p θ j =
      nceSteinScore μ ν n p θ j := funext fun x ↦ by
    rw [weightedIntegralPsiTilde_def, nceSteinScore, show weightedIntegralScoreConst μ (nceH ν) n
      (fun _ ↦ 1) p θ j = nceScoreConst μ ν n p θ j from by
        rw [weightedIntegralScoreConst_def, nceScoreConst, hnum_pt, hden_pt, integral_neg,
          integral_neg, ← densityExpect_def, ← densityExpect_def]; simp [div_eq_mul_inv],
      hI1, mul_one, div_eq_mul_inv, mul_assoc, hfac_eq x]; ring
  have hScore_eq : weightedIntegralSteinScore μ (nceH ν) n (fun _ ↦ 1) p θ j =
      nceSteinScore μ ν n p θ j := funext fun x ↦ by
    rw [weightedIntegralSteinScore_def, show densityExpect μ (p θ)
      (weightedIntegralPsiTilde μ (nceH ν) n (fun _ ↦ 1) p θ j) = 0 from by
        rw [hψTilde_eq, densityExpect_def, (funext fun x ↦ by simp only [nceSteinScore]; ring :
          (fun x ↦ p θ x * nceSteinScore μ ν n p θ j x) =
            fun x ↦ p θ x * (partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ / nceWeight ν n p θ x) -
              nceScoreConst μ ν n p θ j * (p θ x * (nceWeight ν n p θ x)⁻¹)),
          integral_sub hNum_int (hDenom_int.const_mul _), integral_const_mul, nceScoreConst,
          densityExpect_def, densityExpect_def, inv_mul_cancel_right₀
            (integral_mul_pos_of_pos hp hθ (fun x ↦ by
              rw [nceWeight_def]; positivity [hp.pos hθ x, hn x]) hDenom_int).ne', sub_self],
      ← hψTilde_eq, sub_zero]
  rw [← hScore_eq]
  exact weightedIntegral_isSteinScore hp hθ hn (fun _ ↦ zero_lt_one)
    (by simpa only [mul_one] using integrable_of_integral_eq_one (hp.integral_eq_one hθ))
    (fun z ↦ by
      rw [hyy_eq z]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hν) (by positivity [hn z, hp.pos hθ z]))
    hp_diff hFisher_int hFisher_mean (hnum_pt ▸ hNum_int.neg) (hden_pt ▸ hDenom_int.neg)
    (hScore_eq ▸ hDom)

/-- **Remark on Uehara et al. (2020) (Section 5.4).** When the noise density equals the true
model density `n = p_{θ*}`, `nceScoreConst` vanishes and the NCE Stein score reduces to
`ψ_{θ*, j} = (1 + 1 / ν) ∂_{θ_j} log p_{θ*}`. -/
theorem nceSteinScore_eq_of_noise_eq_density {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) {j : Fin d} {ν : ℝ} (hν : 0 < ν)
    (hFisher_mean : densityExpect μ (p θStar)
      (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar) = 0) (x : X) :
    nceSteinScore μ ν (p θStar) p θStar j x =
      (1 + 1 / ν) * partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStar := by
  have hw : ∀ z, nceWeight ν (p θStar) p θStar z = ν / (1 + ν) := fun z ↦ by
    rw [nceWeight_def]; field_simp [(hp.pos hθStar z).ne']
  rw [nceSteinScore, show nceScoreConst μ ν (p θStar) p θStar j = 0 from by
    rw [nceScoreConst, show densityExpect μ (p θStar) (fun z ↦
      partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar / nceWeight ν (p θStar) p θStar z) = 0 from
      by simp_rw [hw]; rw [densityExpect_def, (funext fun z ↦ by ring :
        (fun z ↦ p θStar z * (partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar / (ν / (1 + ν)))) =
          fun z ↦ (ν / (1 + ν))⁻¹ * (p θStar z * partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar)),
        integral_const_mul, ← densityExpect_def, hFisher_mean, mul_zero], zero_mul],
    sub_zero, hw x]; field_simp [hν.ne']; ring

private lemma nce_isSteinScore_noise_eq_aux {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) {ν : ℝ} (hν : 0 < ν) {fj : X → ℝ}
    (hfj_Lp : MemLp fj 2 (modelMeasure μ (p θStar)))
    (hfj_mean : densityExpect μ (p θStar) fj = 0) : (fun x ↦ (1 + 1 / ν) * fj x) ∈
      domSteinOp μ p (weightedIntegralDomL μ (fun _ ↦ 1)) (nceL μ (p θStar))
        (weightedIntegralDomLStar μ (p θStar)) (nceLStar μ (p θStar)) (nceH ν) θStar ∧
    (∀ x, steinOp (nceL μ (p θStar)) (nceLStar μ (p θStar)) (nceH ν) p θStar
      (fun z ↦ (1 + 1 / ν) * fj z) x = -fj x) ∧
    densityExpect μ (p θStar) (fun x ↦ (1 + 1 / ν) * fj x) = 0 := by
  have hfj_int : Integrable (fun z ↦ p θStar z * fj z) μ := integrable_mul_of_memLp_modelMeasure
    (hp.measurable hθStar) (hp.pos hθStar)
    (isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθStar) hfj_Lp
  have hEψ : densityExpect μ (p θStar) (fun x ↦ (1 + 1 / ν) * fj x) = 0 := by
    rw [densityExpect_def, (funext fun z ↦ by ring : (fun z ↦ p θStar z * ((1 + 1 / ν) * fj z)) =
      fun z ↦ (1 + 1 / ν) * (p θStar z * fj z)), integral_const_mul, ← densityExpect_def,
      hfj_mean, mul_zero]
  have hu : ∀ z, (p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z =
      EuclideanSpace.single (0 : Fin 1) 1 := fun z ↦ by
    rw [nce_u_eq hp hθStar (p θStar) z, div_self (hp.pos hθStar z).ne']
  have hD : ∀ z, steinDiff (nceL μ (p θStar)) p θStar (fun w ↦ (1 + 1 / ν) * fj w) z =
      EuclideanSpace.single (0 : Fin 1) (-((1 + 1 / ν) * fj z)) := fun z ↦ by
    rw [nce_steinDiff_eq hp hθStar (p θStar) (fun w ↦ (1 + 1 / ν) * fj w) z, hEψ, zero_sub,
      div_self (hp.pos hθStar z).ne', one_mul]
  have hV : ∀ z, yHess (nceH ν) z ((p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z)
      (steinDiff (nceL μ (p θStar)) p θStar (fun w ↦ (1 + 1 / ν) * fj w) z) =
      EuclideanSpace.single (0 : Fin 1) (fj z) := fun z ↦ by
    rw [yHess_nceH hν z (nce_u_mem hp hθStar (hp.pos hθStar) z), smul_apply,
      ContinuousLinearMap.id_apply, hD z, hu z]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    simp [EuclideanSpace.single]; field_simp [hν.ne']; ring
  have hV0 : (fun z ↦ (yHess (nceH ν) z ((p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z)
      (steinDiff (nceL μ (p θStar)) p θStar (fun w ↦ (1 + 1 / ν) * fj w) z)) 0 * p θStar z) =
      fun z ↦ p θStar z * fj z :=
    funext fun z ↦ by rw [hV z]; simp [EuclideanSpace.single, mul_comm]
  refine ⟨⟨hfj_Lp.const_mul _, ?_, ?_, ?_, ?_, ?_⟩, fun x ↦ ?_, hEψ⟩
  · change Integrable (fun z ↦ (((1 + 1 / ν) * fj z) * p θStar z) * 1) μ
    simpa only [mul_one, mul_comm ((1 + 1 / ν) * fj _)] using (show (fun z ↦
      p θStar z * ((1 + 1 / ν) * fj z)) = fun z ↦ (1 + 1 / ν) * (p θStar z * fj z) from
      funext fun z ↦ by ring) ▸ hfj_int.const_mul _
  · change Integrable (fun z ↦ (yHess (nceH ν) z ((p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z)
      (steinDiff (nceL μ (p θStar)) p θStar (fun w ↦ (1 + 1 / ν) * fj w) z)) 0 * p θStar z) μ
    rw [hV0]; exact hfj_int
  · rw [show nceLStar μ (p θStar) (fun z ↦ yHess (nceH ν) z
      ((p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z)
      (steinDiff (nceL μ (p θStar)) p θStar (fun w ↦ (1 + 1 / ν) * fj w) z)) = 0 from funext fun _ ↦
        by rw [nceLStar_def, hV0, ← densityExpect_def, hfj_mean]; rfl]; exact MemLp.zero
  · rw [show (fun z ↦ ⟪yHess (nceH ν) z ((p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z)
      (steinDiff (nceL μ (p θStar)) p θStar (fun w ↦ (1 + 1 / ν) * fj w) z),
      (p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z⟫_ℝ) = fj from funext fun z ↦ by
        rw [hV z, hu z, EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]]
    exact hfj_Lp
  · exact (show (fun z ↦ -(1 + 1 / ν) * (p θStar z * (fj z * fj z))) =
      fun z ↦ p θStar z * ⟪yHess (nceH ν) z ((p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z)
        (steinDiff (nceL μ (p θStar)) p θStar (fun w ↦ (1 + 1 / ν) * fj w) z),
        steinDiff (nceL μ (p θStar)) p θStar (fun w ↦ (1 + 1 / ν) * fj w) z⟫_ℝ from
      funext fun z ↦ by rw [hV z, hD z, EuclideanSpace.inner_single_left]; simp; ring) ▸
      (densityExpect_mul_of_memLp (hp.measurable hθStar) (hp.pos hθStar) hfj_Lp hfj_Lp).const_mul _
  · rw [nce_steinOp_eq hp hθStar hν (hp.pos hθStar) (fun w ↦ (1 + 1 / ν) * fj w) x, hEψ]
    simp_rw [zero_sub, show ∀ z, nceWeight ν (p θStar) p θStar z = ν / (1 + ν) from fun z ↦ by
      rw [nceWeight_def]; field_simp [(hp.pos hθStar z).ne']]
    rw [show densityExpect μ (p θStar) (fun z ↦ (ν / (1 + ν)) * -((1 + 1 / ν) * fj z)) = 0 from by
      rw [densityExpect_def, (funext fun z ↦ by ring : (fun z ↦ p θStar z * ((ν / (1 + ν)) *
        -((1 + 1 / ν) * fj z))) = fun z ↦ -(ν / (1 + ν)) * (p θStar z * ((1 + 1 / ν) * fj z))),
        integral_const_mul, ← densityExpect_def, hEψ, mul_zero], neg_zero, zero_add]
    field_simp [hν.ne']; ring

/-- When `n = p_{θ*}`, `(1 + 1 / ν) ∂_{θ_j} log p_{θ*}` is an NCE Stein score function. -/
theorem nce_isSteinScore_of_noise_eq_density {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} (hp : IsParametricDensityModel μ Θ p)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) {j : Fin d} {ν : ℝ} (hν : 0 < ν)
    (hFisher_Lp : MemLp (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar)
      2 (modelMeasure μ (p θStar))) (hFisher_mean : densityExpect μ (p θStar)
      (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar) = 0) :
    IsSteinScore μ p (weightedIntegralDomL μ (fun _ ↦ 1)) (nceL μ (p θStar))
      (weightedIntegralDomLStar μ (p θStar)) (nceLStar μ (p θStar)) (nceH ν) θStar j
      (fun x ↦ (1 + 1 / ν) * partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStar) :=
  let ⟨h1, h2, h3⟩ := nce_isSteinScore_noise_eq_aux hp hθStar hν hFisher_Lp hFisher_mean
  ⟨h1, Eventually.of_forall h2, h3⟩

/-- Asymptotic efficiency of NCE when `n = p_{θ*}` via Theorem `\label{thm:AsymptoticEfficiency}`
with `Λ = (1 + 1 / ν)⁻¹ • 1`. -/
theorem nce_asymptoticEfficiency_of_noise_eq_density {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ interior Θ) {ν : ℝ} (hν : 0 < ν)
    (hFisherDom : ∀ ϑ ∈ Θ, ∀ j : Fin d, (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) ∈
      domSteinOp μ p (weightedIntegralDomL μ (fun _ ↦ 1)) (nceL μ (p θStar))
        (weightedIntegralDomLStar μ (p θStar)) (nceLStar μ (p θStar)) (nceH ν) ϑ)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ p ϑ x) θStar)
    (hA_diff : ∀ j : Fin d, ∀ x, DifferentiableAt ℝ (fun ϑ ↦ steinOp (nceL μ (p θStar))
      (nceLStar μ (p θStar)) (nceH ν) p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x)
      θStar)
    (hG_int : ∀ j k : Fin d, Integrable (fun x ↦ p θStar x * partialDeriv k (fun ϑ ↦
      steinOp (nceL μ (p θStar)) (nceLStar μ (p θStar)) (nceH ν) p ϑ
        (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar) μ)
    (hR3 : HasDifferentiationUnderIntegralAt μ (nceL μ (p θStar)) (nceLStar μ (p θStar))
      (nceH ν) p θStar)
    (hR1 : IsUnit (GMatrix μ (nceL μ (p θStar)) (nceLStar μ (p θStar)) (nceH ν) p θStar))
    (hR2 : IsUnit (fisherInfoMatrix μ p θStar)) (hFisher_mean : ∀ j : Fin d, densityExpect μ
      (p θStar) (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar) = 0) :
    estimatorAVar μ (nceL μ (p θStar)) (nceLStar μ (p θStar)) (nceH ν) p θStar =
      mleAVar μ p θStar := by
  have hθStar_mem : θStar ∈ Θ := interior_subset hθStar
  have huY : ∀ ϑ ∈ Θ, ∀ z, (p ϑ z)⁻¹ • nceL μ (p θStar) (p ϑ) z ∈ nceDomain :=
    fun _ hϑ ↦ nce_u_mem hp hϑ (hp.pos hθStar_mem)
  refine (asymptoticEfficiency_iff hp hθStar isOpen_nceDomain
    (weightedIntegral_isLinearOp μ (p θStar) (fun _ ↦ 1))
    (weightedIntegralLStar_isLinearOp μ (p θStar) (fun _ ↦ 1))
    (weightedIntegral_isAEEqCongr μ (p θStar) (fun _ ↦ 1))
    (weightedIntegralLStar_isAEEqCongr μ (p θStar) (fun _ ↦ 1))
    (weightedIntegral_isAdjointPair μ (p θStar) (fun _ ↦ 1)) (fun q _ ↦ by
      change AEStronglyMeasurable (nceL μ (p θStar) q) μ; rw [show nceL μ (p θStar) q =
        fun x ↦ (∫ z, q z ∂μ) • (p θStar x • EuclideanSpace.single (0 : Fin 1) 1) from by
          ext x i; obtain rfl : i = 0 := Fin.eq_zero i
          simp [nceL_def, EuclideanSpace.single, mul_comm]]
      exact (((hp.measurable hθStar_mem).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).const_smul (∫ z, q z ∂μ)).aestronglyMeasurable)
    (fun ϑ hϑ ↦ by simpa only [mem_weightedIntegralDomL, mul_one] using
      integrable_of_integral_eq_one (hp.integral_eq_one hϑ))
    (huY θStar hθStar_mem) (fun z : X ↦ (strictConcaveOn_nceH hν z).concaveOn)
    (fun (z : X) (_ : EuclideanSpace ℝ (Fin 1)) hy ↦ differentiableAt_nceH hν z hy)
    (fun z : X ↦ differentiableAt_yGrad_nceH hν z (huY θStar hθStar_mem z))
    ((funext fun z ↦ by
      rw [yHess_nceH hν z (huY θStar hθStar_mem z), show (p θStar z)⁻¹ • nceL μ (p θStar)
        (p θStar) z = EuclideanSpace.single (0 : Fin 1) 1 from by
          rw [nce_u_eq hp hθStar_mem (p θStar) z, div_self (hp.pos hθStar_mem z).ne']]
      simp [EuclideanSpace.single] :
      (fun z ↦ yHess (nceH ν) z ((p θStar z)⁻¹ • nceL μ (p θStar) (p θStar) z)) =
        fun _ ↦ (-ν / (1 * (1 + ν * 1))) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ▸ aestronglyMeasurable_const)
    (hasSteinFormKernel_of_hasDKernel (domLStar := weightedIntegralDomLStar μ (p θStar))
      (LStar := nceLStar μ (p θStar)) hp huY (isNegDef_nceH hν)
      (hasDKernel_nce hp (hp.pos hθStar_mem))) hFisherDom hp_diff hA_diff hG_int hR3 hR1 hR2
    (fun k ↦ nce_isSteinScore_of_noise_eq_density hp hθStar_mem hν
      (hFisherDom θStar hθStar_mem k).1 (hFisher_mean k))).mpr ?_
  have hc_ne : (1 + ν⁻¹ : ℝ) ≠ 0 := by positivity
  refine ⟨(1 + 1 / ν)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ),
    ⟨⟨(1 + 1 / ν)⁻¹ • 1, (1 + 1 / ν) • 1, ?_, ?_⟩, rfl⟩,
    fun j ↦ Eventually.of_forall fun x ↦ ?_⟩
  · ext a b; simp [mul_inv_cancel_left₀ hc_ne]
  · ext a b; simp [inv_mul_cancel_left₀ hc_ne]
  · simp [Matrix.one_apply, inv_mul_cancel_left₀ hc_ne]

end NCEExample


end Papers.arxiv_2610_29510

end
