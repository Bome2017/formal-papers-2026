module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon, "Relative
   Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in Nonlinear Systems",
   arXiv:2607.16977, https://arxiv.org/abs/2607.16977. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fokker–Planck Relative Entropy Rate Inequality

This module formalizes the Fokker–Planck relative entropy derivative identity and growth-rate
upper bound (Lemma 1 of Section IV, `KLD_upper_bound.tex`) from Trevor N. Wolf and Jay W. McMahon,
*Relative Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in Nonlinear Systems*
(`arXiv:2607.16977`), under standard Lean axioms.

## Main declarations

* `vecDiv`, `spatialGrad`, `logScore`, `fokkerPlanckRHS`: Euclidean spatial operators and the
  Fokker–Planck PDE right-hand side.
* `integral_vecDiv_mul_eq_neg_integral_inner_spatialGrad`: whole-space Euclidean integration by
  parts.
* `densityMeasure`, `klDiv_densityMeasure_eq`, `toReal_klDiv_densityMeasure_eq`: Lebesgue density
  measure identification with `InformationTheory.klDiv`.
* `FokkerPlanckEntropySetup`, `hasDerivAt_integral_relEntropy_fokkerPlanck`,
  `hasDerivAt_klDiv_fokkerPlanck`, `deriv_klDiv_fokkerPlanck_le`: exact de Bruijn identity and
  Fokker–Planck relative entropy growth rate upper bound.

## Source correspondence

* Section IV (`KLD_upper_bound.tex`,
  `\label{eqn:proof_2_1}`–`\label{eqn:proof_2_final}`): `FokkerPlanckEntropySetup`,
  `hasDerivAt_klDiv_fokkerPlanck`, `deriv_klDiv_fokkerPlanck_le`.

## Formalization Notes

Minor typographical slips appear in intermediate proof displays of `KLD_upper_bound.tex` (lines 49
and 58): `\ln` is omitted before `\hat{\pi}_t` in the second term and the factor `\pi_t` is
omitted in front of `\|D^{1/2}(\nabla \ln \pi_t - \nabla \ln \hat{\pi}_t)\|_2^2`; the
formalized identity restores the true log-score and `\pi_t` weight.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2607_16977

section SpatialOperators

variable {ι : Type*}

/-- Euclidean divergence $\nabla \cdot V(x) = \sum_i \partial_{x_i} V_i(x)$ of a vector field
$V : \mathbb{R}^\iota \to \mathbb{R}^\iota$. -/
noncomputable def vecDiv [Fintype ι] [DecidableEq ι] (V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, fderiv ℝ (fun y ↦ (V y) i) x (EuclideanSpace.single i 1)

/-- Function-level definitional equation for `vecDiv`. -/
lemma vecDiv_def [Fintype ι] [DecidableEq ι] (V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    vecDiv V = fun x ↦ ∑ i : ι, fderiv ℝ (fun y ↦ (V y) i) x (EuclideanSpace.single i 1) := rfl

/-- Pointwise evaluation of `vecDiv`. -/
@[simp, grind =]
lemma vecDiv_apply [Fintype ι] [DecidableEq ι] (V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    vecDiv V x = ∑ i : ι, fderiv ℝ (fun y ↦ (V y) i) x (EuclideanSpace.single i 1) := rfl

/-- Euclidean spatial gradient $\nabla p(x)$ of a scalar function
$p : \mathbb{R}^\iota \to \mathbb{R}$ represented in `EuclideanSpace ℝ ι`. -/
noncomputable def spatialGrad [DecidableEq ι] (p : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ p x (EuclideanSpace.single i 1))

/-- Function-level definitional equation for `spatialGrad`. -/
lemma spatialGrad_def [DecidableEq ι] (p : EuclideanSpace ℝ ι → ℝ) :
    spatialGrad p = fun x ↦ WithLp.toLp 2 (fun i ↦ fderiv ℝ p x (EuclideanSpace.single i 1)) := rfl

/-- Pointwise evaluation of `spatialGrad` at coordinate `i`. -/
@[simp, grind =]
lemma spatialGrad_apply [DecidableEq ι] (p : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) :
    spatialGrad p x i = fderiv ℝ p x (EuclideanSpace.single i 1) := rfl

/-- `spatialGrad p x` coincides with Mathlib's `gradient p x` on `EuclideanSpace ℝ ι`. -/
theorem spatialGrad_eq_gradient [Fintype ι] [DecidableEq ι] (p : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    spatialGrad p x = gradient p x := by
  ext i
  rw [spatialGrad_apply, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- Logarithmic score $\nabla \ln p(x)$ of a scalar function
$p : \mathbb{R}^\iota \to \mathbb{R}$. -/
noncomputable def logScore [DecidableEq ι] (p : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  spatialGrad (fun y ↦ Real.log (p y)) x

/-- Function-level definitional equation for `logScore`. -/
lemma logScore_def [DecidableEq ι] (p : EuclideanSpace ℝ ι → ℝ) :
    logScore p = fun x ↦ spatialGrad (fun y ↦ Real.log (p y)) x := rfl

/-- Pointwise evaluation of `logScore`. -/
@[simp, grind =]
lemma logScore_apply [DecidableEq ι] (p : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    logScore p x = spatialGrad (fun y ↦ Real.log (p y)) x := rfl

/-- Fokker–Planck spatial operator $-\nabla \cdot (p b) + \frac{1}{2} \nabla \cdot (D \nabla p)$
for drift $b$ and diffusion covariance $D$. -/
noncomputable def fokkerPlanckRHS [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (p : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  -vecDiv (fun y ↦ p y • b y) x +
    (1 / 2 : ℝ) * vecDiv (fun y ↦ D.toEuclideanLin (spatialGrad p y)) x

/-- Function-level definitional equation for `fokkerPlanckRHS`. -/
lemma fokkerPlanckRHS_def [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (p : EuclideanSpace ℝ ι → ℝ) :
    fokkerPlanckRHS b D p = fun x ↦ -vecDiv (fun y ↦ p y • b y) x +
      (1 / 2 : ℝ) * vecDiv (fun y ↦ D.toEuclideanLin (spatialGrad p y)) x := rfl

/-- Pointwise evaluation of `fokkerPlanckRHS`. -/
@[simp, grind =]
lemma fokkerPlanckRHS_apply [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (p : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    fokkerPlanckRHS b D p x = -vecDiv (fun y ↦ p y • b y) x +
      (1 / 2 : ℝ) * vecDiv (fun y ↦ D.toEuclideanLin (spatialGrad p y)) x := rfl

/-- The gradient of a constant function vanishes identically. -/
@[simp]
lemma spatialGrad_const [DecidableEq ι] (c : ℝ) (x : EuclideanSpace ℝ ι) :
    spatialGrad (fun _ ↦ c) x = 0 := by ext i; simp

/-- Linearity of `spatialGrad` under addition. -/
lemma spatialGrad_add [Finite ι] [DecidableEq ι] {p q : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    spatialGrad (fun y ↦ p y + q y) x = spatialGrad p x + spatialGrad q x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  ext i
  rw [spatialGrad_apply, PiLp.add_apply, spatialGrad_apply, spatialGrad_apply,
    fderiv_fun_add hp hq]
  simp

/-- Linearity of `spatialGrad` under subtraction. -/
lemma spatialGrad_sub [Finite ι] [DecidableEq ι] {p q : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    spatialGrad (fun y ↦ p y - q y) x = spatialGrad p x - spatialGrad q x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  ext i
  rw [spatialGrad_apply, PiLp.sub_apply, spatialGrad_apply, spatialGrad_apply,
    fderiv_fun_sub hp hq]
  simp

/-- Log-score identity $\nabla \ln p(x) = p(x)^{-1} \nabla p(x)$ when $p(x) \ne 0$. -/
theorem logScore_eq_inv_smul_spatialGrad [Finite ι] [DecidableEq ι] {p : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hp : DifferentiableAt ℝ p x) (hp0 : p x ≠ 0) :
    logScore p x = (p x)⁻¹ • spatialGrad p x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hlog : HasFDerivAt (fun y ↦ Real.log (p y)) ((p x)⁻¹ • fderiv ℝ p x) x :=
    HasFDerivAt.log hp.hasFDerivAt hp0
  ext i
  rw [logScore_apply, spatialGrad_apply, HasFDerivAt.fderiv hlog]
  simp

/-- Score factorization $p(x) \nabla \ln p(x) = \nabla p(x)$ when $p(x) \ne 0$. -/
theorem smul_logScore_eq_spatialGrad [Finite ι] [DecidableEq ι] {p : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hp : DifferentiableAt ℝ p x) (hp0 : p x ≠ 0) :
    p x • logScore p x = spatialGrad p x := by
  rw [logScore_eq_inv_smul_spatialGrad hp hp0, smul_smul, mul_inv_cancel₀ hp0, one_smul]

/-- Quotient log-score identity $\nabla (p / \hat{p}) = (p / \hat{p}) (\nabla \ln p -
\nabla \ln \hat{p})$ for positive differentiable functions. -/
theorem spatialGrad_div_eq_smul_sub_logScore [Finite ι] [DecidableEq ι]
    {p q : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hp0 : p x ≠ 0) (hq0 : q x ≠ 0) :
    spatialGrad (fun y ↦ p y / q y) x =
      (p x / q x) • (logScore p x - logScore q x) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [logScore_eq_inv_smul_spatialGrad hp hp0, logScore_eq_inv_smul_spatialGrad hq hq0]
  have hinv : HasFDerivAt (fun y ↦ (q y)⁻¹) ((-(q x ^ 2)⁻¹) • fderiv ℝ q x) x :=
    (hasDerivAt_inv hq0).comp_hasFDerivAt x hq.hasFDerivAt
  have hdiv : HasFDerivAt (fun y ↦ p y / q y)
      (p x • ((-(q x ^ 2)⁻¹) • fderiv ℝ q x) + (q x)⁻¹ • fderiv ℝ p x) x :=
    (HasFDerivAt.fun_mul hp.hasFDerivAt hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (p y) (q y)).symm)
  ext i
  rw [spatialGrad_apply, HasFDerivAt.fderiv hdiv]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply,
    add_apply, smul_apply]
  field_simp [hp0, hq0]
  ring

/-- Expresses `fokkerPlanckRHS` as the divergence of the probability flux
$-p b + \frac{1}{2} D \nabla p$. -/
theorem fokkerPlanckRHS_eq_vecDiv_flux [Fintype ι] [DecidableEq ι]
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {D : Matrix ι ι ℝ}
    {p : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hb : DifferentiableAt ℝ b x) (hp : DifferentiableAt ℝ p x)
    (hgrad : DifferentiableAt ℝ (spatialGrad p) x) :
    fokkerPlanckRHS b D p x =
      vecDiv (fun y ↦ -(p y • b y) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad p y)) x := by
  let hDcont := D.toEuclideanLin.toContinuousLinearMap
  simp only [fokkerPlanckRHS_apply, vecDiv_apply, PiLp.add_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let πi : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  have hbi : DifferentiableAt ℝ (fun y ↦ (b y) i) x :=
    (πi.hasFDerivAt.comp x hb.hasFDerivAt).differentiableAt
  have hpbi : DifferentiableAt ℝ (fun y ↦ p y * (b y) i) x := hp.mul hbi
  have h1i : DifferentiableAt ℝ (fun y ↦ -(p y * (b y) i)) x := hpbi.neg
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := πi.comp hDcont
  have hL : (fun y ↦ (D.toEuclideanLin (spatialGrad p y)) i) = ⇑L ∘ spatialGrad p := by
    ext y
    change πi (D.toEuclideanLin (spatialGrad p y)) = πi (hDcont (spatialGrad p y))
    dsimp only [hDcont]
    rw [LinearMap.coe_toContinuousLinearMap']
  have h2i : DifferentiableAt ℝ (fun y ↦ (D.toEuclideanLin (spatialGrad p y)) i) x := by
    rw [hL]
    exact (L.hasFDerivAt.comp x hgrad.hasFDerivAt).differentiableAt
  have h2i_smul :
      DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) • (D.toEuclideanLin (spatialGrad p y)) i) x :=
    h2i.const_smul (1 / 2 : ℝ)
  have hsmul : (fun y ↦ -(p y * (b y) i) + (1 / 2 : ℝ) * (D.toEuclideanLin (spatialGrad p y)) i) =
      fun y ↦ -(p y * (b y) i) + (1 / 2 : ℝ) • (D.toEuclideanLin (spatialGrad p y)) i := rfl
  rw [hsmul, fderiv_fun_add h1i h2i_smul, fderiv_fun_const_smul h2i, fderiv_fun_neg]
  simp

end SpatialOperators

section EuclideanIBP

variable {ι : Type*}

private lemma hasDerivAt_euclideanSpace_slice [Finite ι] [DecidableEq ι] {m : ℕ}
    (e : Fin (m + 1) ≃ ι) (i' : Fin (m + 1)) (z : Fin m → ℝ)
    {F : EuclideanSpace ℝ ι → ℝ} (hF : Differentiable ℝ F) (t : ℝ) :
    HasDerivAt
      (fun s ↦ F (WithLp.toLp 2 (fun j ↦
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i').symm (s, z) (e.symm j))))
      (fderiv ℝ F (WithLp.toLp 2 (fun j ↦
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i').symm (t, z) (e.symm j)))
        (EuclideanSpace.single (e i') 1)) t := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let eFin := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i').symm
  let φ : ℝ × (Fin m → ℝ) → EuclideanSpace ℝ ι :=
    fun p ↦ WithLp.toLp 2 (fun j ↦ eFin p (e.symm j))
  have hfun : (fun s ↦ φ (s, z)) =
      fun s ↦ s • EuclideanSpace.single (e i') (1 : ℝ) + φ (0, z) := by
    ext s j
    simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, eFin, MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hj : e.symm j = i'
    · have hj' : j = e i' := by rw [← hj, e.apply_symm_apply]
      simp [hj']
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
      have hj' : j ≠ e i' := fun h ↦ hj (by simp [h])
      simp [hj', ← hk]
  have hφ_slice : HasDerivAt (fun s ↦ φ (s, z)) (EuclideanSpace.single (e i') 1) t := by
    rw [hfun]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (e i') (1 : ℝ))).add_const
      (φ (0, z))
  exact (hF (φ (t, z))).hasFDerivAt.comp_hasDerivAt t hφ_slice

private lemma integral_coordDeriv_mul_eq_neg_integral_mul_coordDeriv [Fintype ι] [DecidableEq ι]
    {i : ι} {U : EuclideanSpace ℝ ι → ℝ} {ψ : EuclideanSpace ℝ ι → ℝ}
    (hU : Differentiable ℝ U) (hψ : Differentiable ℝ ψ)
    (hU'ψ : Integrable (fun x ↦ fderiv ℝ U x (EuclideanSpace.single i 1) * ψ x) volume)
    (hUψ' : Integrable (fun x ↦ U x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) volume)
    (hUψ : Integrable (fun x ↦ U x * ψ x) volume) :
    ∫ x, fderiv ℝ U x (EuclideanSpace.single i 1) * ψ x =
      -∫ x, U x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
  let m := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let eFin : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let eCast : Fin (n + 1) ≃ ι := (finCongr hn.symm).trans eFin
  let i' : Fin (n + 1) := eCast.symm i
  have hei' : eCast i' = i := eCast.apply_symm_apply i
  let em2 := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) eCast
  let em3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i').symm
  have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp ι
  have hmp2 : MeasurePreserving em2 volume volume := by
    rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi]
    exact measurePreserving_piCongrLeft (fun _ : ι ↦ (volume : Measure ℝ)) eCast
  have hmp3 : MeasurePreserving em3 ((volume : Measure ℝ).prod volume) volume := by
    rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) i').symm
  let Φ : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    em3.trans (em2.trans (MeasurableEquiv.toLp 2 (ι → ℝ)))
  have hmpΦ : MeasurePreserving Φ ((volume : Measure ℝ).prod volume) volume :=
    (hmp1.comp hmp2).comp hmp3
  have hΦ_apply : ∀ p : ℝ × (Fin n → ℝ),
      Φ p = WithLp.toLp 2 (fun j ↦
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i').symm p
          (eCast.symm j)) := fun p ↦ by
    ext j
    simp [Φ, em3, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply, em2,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [← hmpΦ.integral_comp', ← hmpΦ.integral_comp']
  have hi1 : Integrable (fun p ↦ fderiv ℝ U (Φ p) (EuclideanSpace.single i 1) * ψ (Φ p))
      ((volume : Measure ℝ).prod volume) :=
    (hmpΦ.integrable_comp_emb Φ.measurableEmbedding).mpr hU'ψ
  have hi2 : Integrable (fun p ↦ U (Φ p) * fderiv ℝ ψ (Φ p) (EuclideanSpace.single i 1))
      ((volume : Measure ℝ).prod volume) :=
    (hmpΦ.integrable_comp_emb Φ.measurableEmbedding).mpr hUψ'
  have hi3 : Integrable (fun p ↦ U (Φ p) * ψ (Φ p)) ((volume : Measure ℝ).prod volume) :=
    (hmpΦ.integrable_comp_emb Φ.measurableEmbedding).mpr hUψ
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hi1.prod_left_ae, hi2.prod_left_ae, hi3.prod_left_ae] with z hz1 hz2 hz3
  have hderU : ∀ t : ℝ, HasDerivAt (fun s ↦ U (Φ (s, z)))
      (fderiv ℝ U (Φ (t, z)) (EuclideanSpace.single i 1)) t := fun t ↦ by
    have hs := hasDerivAt_euclideanSpace_slice eCast i' z hU t
    simp_rw [← hΦ_apply, hei'] at hs
    exact hs
  have hderψ : ∀ t : ℝ, HasDerivAt (fun s ↦ ψ (Φ (s, z)))
      (fderiv ℝ ψ (Φ (t, z)) (EuclideanSpace.single i 1)) t := fun t ↦ by
    have hs := hasDerivAt_euclideanSpace_slice eCast i' z hψ t
    simp_rw [← hΦ_apply, hei'] at hs
    exact hs
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ ↦ hderU t) (fun t _ ↦ hderψ t) hz2 hz1 hz3
  linarith

/-- Whole-space integration by parts on `EuclideanSpace ℝ ι`: for differentiable $V$ and $\psi$
such that each coordinate flux-test product $V_i \psi$, derivative product $(\partial_i V_i)\psi$,
and pairing $V_i (\partial_i \psi)$ is Lebesgue integrable,
$\int (\nabla \cdot V) \psi = -\int \langle V, \nabla \psi \rangle$. -/
theorem integral_vecDiv_mul_eq_neg_integral_inner_spatialGrad [Fintype ι] [DecidableEq ι]
    {V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → ℝ}
    (hV : Differentiable ℝ V) (hψ : Differentiable ℝ ψ)
    (hV'ψ : ∀ i : ι,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ (V y) i) x (EuclideanSpace.single i 1) * ψ x) volume)
    (hVψ' : ∀ i : ι,
      Integrable (fun x ↦ (V x) i * fderiv ℝ ψ x (EuclideanSpace.single i 1)) volume)
    (hVψ : ∀ i : ι, Integrable (fun x ↦ (V x) i * ψ x) volume) :
    ∫ x, vecDiv V x * ψ x = -∫ x, ⟪V x, spatialGrad ψ x⟫_ℝ := by
  have hsum1 : (fun x ↦ vecDiv V x * ψ x) =
      fun x ↦ ∑ i : ι, fderiv ℝ (fun y ↦ (V y) i) x (EuclideanSpace.single i 1) * ψ x := by
    ext x
    simp [vecDiv_apply, Finset.sum_mul]
  have hsum2 : (fun x ↦ ⟪V x, spatialGrad ψ x⟫_ℝ) =
      fun x ↦ ∑ i : ι, (V x) i * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    ext x
    simp [PiLp.inner_apply, spatialGrad_apply, mul_comm]
  rw [hsum1, hsum2, integral_finsetSum Finset.univ (fun i _ ↦ hV'ψ i),
    integral_finsetSum Finset.univ (fun i _ ↦ hVψ' i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let πi : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  have hVi : Differentiable ℝ (fun y ↦ (V y) i) :=
    fun x ↦ DifferentiableAt.fun_comp' x πi.differentiableAt (hV x)
  exact integral_coordDeriv_mul_eq_neg_integral_mul_coordDeriv
    hVi hψ (hV'ψ i) (hVψ' i) (hVψ i)

end EuclideanIBP

section FokkerPlanckEntropyRate

variable {ι : Type*}

/-- Pointwise time-derivative identity for the integrand $\pi_s(x) \ln(\pi_s(x) / \hat{\pi}_s(x))$
expressed in terms of $\partial_t \pi_t(x)$ and $\partial_t \hat{\pi}_t(x)$. -/
theorem hasDerivAt_pointwise_relEntropy {π πHat : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ ι} {dπ dπHat : ℝ}
    (hπ_pos : 0 < π t x) (hπHat_pos : 0 < πHat t x)
    (hπ_der : HasDerivAt (fun s ↦ π s x) dπ t)
    (hπHat_der : HasDerivAt (fun s ↦ πHat s x) dπHat t) :
    HasDerivAt (fun s ↦ π s x * Real.log (π s x / πHat s x))
      (dπ * (Real.log (π t x) + 1 - Real.log (πHat t x)) -
        dπHat * (π t x / πHat t x)) t := by
  have hlog_π : HasDerivAt (fun s ↦ Real.log (π s x)) (dπ / π t x) t :=
    hπ_der.log hπ_pos.ne'
  have hlog_πHat : HasDerivAt (fun s ↦ Real.log (πHat s x)) (dπHat / πHat t x) t :=
    hπHat_der.log hπHat_pos.ne'
  have hprod := hπ_der.mul (hlog_π.sub hlog_πHat)
  have heq : ∀ᶠ s in 𝓝 t,
      π s x * Real.log (π s x / πHat s x) =
        π s x * (Real.log (π s x) - Real.log (πHat s x)) := by
    have hp1 : ∀ᶠ s in 𝓝 t, 0 < π s x :=
      hπ_der.continuousAt.eventually (Ioi_mem_nhds hπ_pos)
    have hp2 : ∀ᶠ s in 𝓝 t, 0 < πHat s x :=
      hπHat_der.continuousAt.eventually (Ioi_mem_nhds hπHat_pos)
    filter_upwards [hp1, hp2] with s hs1 hs2
    rw [Real.log_div hs1.ne' hs2.ne']
  refine hprod.congr_of_eventuallyEq heq |>.congr_deriv ?_
  dsimp only [Pi.sub_apply]
  field_simp [hπ_pos.ne', hπHat_pos.ne']
  ring

/-- Log-derivative form of the pointwise time-derivative identity for $\pi_s(x) \ln(\pi_s(x) /
\hat{\pi}_s(x))$. -/
theorem hasDerivAt_pointwise_relEntropy_logDeriv {π πHat : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ ι} {dπ dπHat : ℝ}
    (hπ_pos : 0 < π t x) (hπHat_pos : 0 < πHat t x)
    (hπ_der : HasDerivAt (fun s ↦ π s x) dπ t)
    (hπHat_der : HasDerivAt (fun s ↦ πHat s x) dπHat t) :
    HasDerivAt (fun s ↦ π s x * Real.log (π s x / πHat s x))
      (π t x * (deriv (fun s ↦ Real.log (π s x)) t * (Real.log (π t x) + 1 - Real.log (πHat t x)) -
        deriv (fun s ↦ Real.log (πHat s x)) t)) t := by
  have h1 := hasDerivAt_pointwise_relEntropy hπ_pos hπHat_pos hπ_der hπHat_der
  have hl1 : deriv (fun s ↦ Real.log (π s x)) t = dπ / π t x :=
    (hπ_der.log hπ_pos.ne').deriv
  have hl2 : deriv (fun s ↦ Real.log (πHat s x)) t = dπHat / πHat t x :=
    (hπHat_der.log hπHat_pos.ne').deriv
  refine h1.congr_deriv ?_
  rw [hl1, hl2]
  field_simp [hπ_pos.ne', hπHat_pos.ne']

/-- Probability measure on `EuclideanSpace ℝ ι` induced by a Lebesgue density $p$. -/
noncomputable def densityMeasure [Fintype ι] (p : EuclideanSpace ℝ ι → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (p x)

/-- Definitional equation for `densityMeasure`. -/
lemma densityMeasure_def [Fintype ι] (p : EuclideanSpace ℝ ι → ℝ) :
    densityMeasure p = volume.withDensity fun x ↦ ENNReal.ofReal (p x) := rfl

/-- Evaluation of `densityMeasure` on a measurable set. -/
@[simp, grind =]
lemma densityMeasure_apply [Fintype ι] (p : EuclideanSpace ℝ ι → ℝ)
    (s : Set (EuclideanSpace ℝ ι)) :
    densityMeasure p s = (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) s := rfl

/-- A nonnegative measurable function integrating to $1$ defines a probability measure via
`densityMeasure`. -/
theorem isProbabilityMeasure_densityMeasure [Fintype ι] {p : EuclideanSpace ℝ ι → ℝ}
    (_hp_meas : AEMeasurable p volume) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_mass : ∫ x, p x = 1) : IsProbabilityMeasure (densityMeasure p) := by
  have hp_int : Integrable p volume := by
    by_contra hni
    rw [integral_undef hni] at hp_mass
    exact zero_ne_one hp_mass
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn), hp_mass, ENNReal.ofReal_one]

/-- Integration against `densityMeasure p` equals Lebesgue integration weighted by $p$ when $p$ is
measurable and nonnegative. -/
theorem integral_densityMeasure_eq [Fintype ι] {p : EuclideanSpace ℝ ι → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ x, g x ∂(densityMeasure p) = ∫ x, p x * g x := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul]

/-- Exact identification between `InformationTheory.klDiv (densityMeasure p) (densityMeasure q)`
and $\int p(x) \ln(p(x) / q(x)) \, dx$ for strictly positive probability densities. -/
theorem klDiv_densityMeasure_eq [Fintype ι] {p q : EuclideanSpace ℝ ι → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_mass : ∫ x, p x = 1) (hq_mass : ∫ x, q x = 1)
    (hkl_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) volume) :
    InformationTheory.klDiv (densityMeasure p) (densityMeasure q) =
      ENNReal.ofReal (∫ x, p x * Real.log (p x / q x)) := by
  have : IsProbabilityMeasure (densityMeasure p) :=
    isProbabilityMeasure_densityMeasure hp_meas.aemeasurable (fun x ↦ (hp_pos x).le) hp_mass
  have : IsProbabilityMeasure (densityMeasure q) :=
    isProbabilityMeasure_densityMeasure hq_meas.aemeasurable (fun x ↦ (hq_pos x).le) hq_mass
  have hratio_meas : Measurable (fun x ↦ ENNReal.ofReal (p x / q x)) :=
    (hp_meas.div hq_meas).ennreal_ofReal
  have hμν_eq : densityMeasure p =
      (densityMeasure q).withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) := by
    rw [densityMeasure_def, densityMeasure_def,
      ← withDensity_mul volume hq_meas.ennreal_ofReal hratio_meas]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hq_pos x).le, mul_div_cancel₀ _ (hq_pos x).ne']
  have hμν : densityMeasure p ≪ densityMeasure q := by
    rw [hμν_eq]
    exact withDensity_absolutelyContinuous _ _
  have hrn_ν : (densityMeasure p).rnDeriv (densityMeasure q) =ᵐ[densityMeasure q]
      fun x ↦ ENNReal.ofReal (p x / q x) := by
    conv_lhs => rw [hμν_eq]
    exact Measure.rnDeriv_withDensity _ hratio_meas
  have hllr : llr (densityMeasure p) (densityMeasure q) =ᵐ[densityMeasure p]
      fun x ↦ Real.log (p x / q x) := by
    filter_upwards [hμν hrn_ν] with x hx
    change Real.log ((densityMeasure p).rnDeriv (densityMeasure q) x).toReal = _
    rw [hx, ENNReal.toReal_ofReal (div_pos (hp_pos x) (hq_pos x)).le]
  have hlog_int_p : Integrable (fun x ↦ Real.log (p x / q x)) (densityMeasure p) := by
    rw [densityMeasure_def, integrable_withDensity_iff hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hkl_int.congr (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hp_pos x).le, mul_comm]
  have hllr_int : Integrable (llr (densityMeasure p) (densityMeasure q)) (densityMeasure p) :=
    (integrable_congr hllr).mpr hlog_int_p
  rw [InformationTheory.klDiv_of_ac_of_integrable hμν hllr_int]
  congr 1
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr, integral_densityMeasure_eq hp_meas (fun x ↦ (hp_pos x).le)]

/-- Corollary identifying `(klDiv (densityMeasure p) (densityMeasure q)).toReal` with the
entropy integral $\int p(x) \ln(p(x) / q(x)) \, dx$. -/
theorem toReal_klDiv_densityMeasure_eq [Fintype ι] {p q : EuclideanSpace ℝ ι → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_mass : ∫ x, p x = 1) (hq_mass : ∫ x, q x = 1)
    (hkl_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) volume) :
    (InformationTheory.klDiv (densityMeasure p) (densityMeasure q)).toReal =
      ∫ x, p x * Real.log (p x / q x) := by
  have hp_int : Integrable p volume := by
    by_contra hni; rw [integral_undef hni] at hp_mass; exact zero_ne_one hp_mass
  have hq_int : Integrable q volume := by
    by_contra hni; rw [integral_undef hni] at hq_mass; exact zero_ne_one hq_mass
  have hkl_fun_int : Integrable (fun x ↦ q x * InformationTheory.klFun (p x / q x)) volume := by
    refine (hkl_int.sub (hp_int.sub hq_int)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [InformationTheory.klFun_apply]
    field_simp [(hq_pos x).ne']
    ring
  have hnn : 0 ≤ ∫ x, p x * Real.log (p x / q x) := by
    have heq : ∀ x, p x * Real.log (p x / q x) =
        q x * InformationTheory.klFun (p x / q x) + (p x - q x) := fun x ↦ by
      rw [InformationTheory.klFun_apply]; field_simp [(hq_pos x).ne']; ring
    have hsub_int : Integrable (fun x ↦ p x - q x) volume := hp_int.sub hq_int
    have hsum : (∫ x, (q x * InformationTheory.klFun (p x / q x) + (p x - q x))) =
        (∫ x, q x * InformationTheory.klFun (p x / q x)) + ∫ x, (p x - q x) :=
      integral_add hkl_fun_int hsub_int
    simp_rw [heq]
    rw [hsum, integral_sub hp_int hq_int, hp_mass, hq_mass, sub_self, add_zero]
    exact integral_nonneg fun x ↦ mul_nonneg (hq_pos x).le
      (InformationTheory.klFun_nonneg (div_pos (hp_pos x) (hq_pos x)).le)
  rw [klDiv_densityMeasure_eq hp_meas hq_meas hp_pos hq_pos hp_mass hq_mass hkl_int,
    ENNReal.toReal_ofReal hnn]

/-- Pointwise Young inequality step for positive-definite diffusion $D$:
$\langle u, v \rangle - \frac{1}{2} \|D^{1/2} v\|^2 \le \frac{1}{2} \|D^{-1/2} u\|^2$. -/
theorem inner_sub_half_norm_sqrt_le_half_norm_inv_sqrt [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ - (1 / 2 : ℝ) * ‖(CFC.sqrt D).toEuclideanLin v‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖(CFC.sqrt D)⁻¹.toEuclideanLin u‖ ^ 2 := by
  have hR_unit : IsUnit (CFC.sqrt D) := hD.isStrictlyPositive.isUnit_cfcSqrt D
  have hR_herm : (CFC.sqrt D).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg D)).isHermitian
  have hmul : CFC.sqrt D * (CFC.sqrt D)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hR_unit)
  set a : EuclideanSpace ℝ ι := (CFC.sqrt D)⁻¹.toEuclideanLin u
  set b : EuclideanSpace ℝ ι := (CFC.sqrt D).toEuclideanLin v
  have hinner : ⟪a, b⟫_ℝ = ⟪u, v⟫_ℝ := by
    dsimp only [a, b]
    rw [real_inner_comm, ← Matrix.toEuclideanCLM_apply (CFC.sqrt D) v,
      ← Matrix.toEuclideanCLM_apply (CFC.sqrt D)⁻¹ u,
      ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      hR_herm.eq, ← mul_apply_eq_comp, ← map_mul, hmul, map_one,
      one_apply_eq_self, real_inner_comm]
  have hsq : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, hinner] at hsq
  linarith

/-- Positive definiteness of $D = G Q G^\top$ when $Q$ is positive definite and $G^\top$ is
injective. -/
theorem posDef_mul_mul_transpose_of_injective_transpose [Fintype ι] {κ : Type*} [Fintype κ]
    {G : Matrix ι κ ℝ} {Q : Matrix κ κ ℝ} (hQ : Q.PosDef)
    (hG : ∀ x : ι → ℝ, Gᵀ *ᵥ x = 0 → x = 0) : (G * Q * Gᵀ).PosDef := by
  have hsymm : (G * Q * Gᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    congr 2
    simpa [Matrix.IsHermitian] using hQ.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hGx : Gᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hG x h0)
  have hquad : star x ⬝ᵥ (G * Q * Gᵀ) *ᵥ x = star (Gᵀ *ᵥ x) ⬝ᵥ Q *ᵥ (Gᵀ *ᵥ x) := by
    calc star x ⬝ᵥ (G * Q * Gᵀ) *ᵥ x
        = x ⬝ᵥ G *ᵥ ((Q * Gᵀ) *ᵥ x) := by
            rw [star_trivial, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (x ᵥ* G) ⬝ᵥ (Q *ᵥ (Gᵀ *ᵥ x)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star (Gᵀ *ᵥ x) ⬝ᵥ Q *ᵥ (Gᵀ *ᵥ x) := by
            rw [star_trivial, Matrix.mulVec_transpose]
  rw [hquad]
  exact hQ.dotProduct_mulVec_pos hGx

/-- Positive definiteness of $D = G Q G^\top$ when $Q$ is positive definite and $G$ has full row
rank. -/
theorem posDef_mul_mul_transpose_of_rank_eq [Fintype ι] {κ : Type*} [Fintype κ]
    {G : Matrix ι κ ℝ} {Q : Matrix κ κ ℝ} (hQ : Q.PosDef)
    (hG : G.rank = Fintype.card ι) : (G * Q * Gᵀ).PosDef := by
  refine posDef_mul_mul_transpose_of_injective_transpose hQ fun x hx ↦ ?_
  have hrank : Module.finrank ℝ (LinearMap.range Gᵀ.mulVecLin) = Fintype.card ι := by
    change Gᵀ.rank = Fintype.card ι
    rw [Matrix.rank_transpose, hG]
  have hrn := LinearMap.finrank_range_add_finrank_ker Gᵀ.mulVecLin
  rw [hrank, Module.finrank_pi] at hrn
  have hker0 : Module.finrank ℝ (LinearMap.ker Gᵀ.mulVecLin) = 0 := by omega
  have hker : LinearMap.ker Gᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hmem : x ∈ LinearMap.ker Gᵀ.mulVecLin := LinearMap.mem_ker.mpr hx
  rw [hker] at hmem
  exact hmem

/-- Positive definiteness of $D = G Q G^\top$ when $Q$ is positive definite and the linear map
induced by $G$ is surjective. -/
theorem posDef_mul_mul_transpose_of_surjective [Finite ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix ι κ ℝ} {Q : Matrix κ κ ℝ} (hQ : Q.PosDef)
    (hG : Function.Surjective G.toEuclideanLin) : (G * Q * Gᵀ).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  refine posDef_mul_mul_transpose_of_rank_eq hQ ?_
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.range_eq_top.mpr hG,
    finrank_top, finrank_euclideanSpace]

/-- PDE, positivity, normalization, dominated-convergence, and integration-by-parts regularity
hypotheses for a pair of smooth densities solving the Fokker–Planck equation with common
positive-definite diffusion matrix $D$ near time $t$. -/
structure FokkerPlanckEntropySetup (ι : Type*) [Fintype ι] [DecidableEq ι]
    (π πHat : ℝ → EuclideanSpace ℝ ι → ℝ)
    (φ fHat : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (D : Matrix ι ι ℝ) (t : ℝ) : Type _ where
  /-- Positive definiteness of the common diffusion matrix `D`. -/
  D_posDef : D.PosDef
  /-- Neighborhood of `t` on which the densities remain positive, normalized, and differentiable. -/
  nhd : Set ℝ
  /-- Membership of `nhd` in the neighborhood filter `𝓝 t`. -/
  nhd_mem : nhd ∈ 𝓝 t
  /-- Strict pointwise positivity of the true density `π` on `nhd`. -/
  pi_pos : ∀ s ∈ nhd, ∀ x, 0 < π s x
  /-- Strict pointwise positivity of the reference density `πHat` on `nhd`. -/
  piHat_pos : ∀ s ∈ nhd, ∀ x, 0 < πHat s x
  /-- Unit total mass of `π s` for `s ∈ nhd`. -/
  pi_mass : ∀ s ∈ nhd, ∫ x, π s x = 1
  /-- Unit total mass of `πHat s` for `s ∈ nhd`. -/
  piHat_mass : ∀ s ∈ nhd, ∫ x, πHat s x = 1
  /-- Spatial continuity of `π s` for `s ∈ nhd`. -/
  pi_continuous : ∀ s ∈ nhd, Continuous (π s)
  /-- Spatial continuity of `πHat s` for `s ∈ nhd`. -/
  piHat_continuous : ∀ s ∈ nhd, Continuous (πHat s)
  /-- Pointwise time differentiability of `π` on `nhd`. -/
  pi_diff_time : ∀ x, ∀ s ∈ nhd, DifferentiableAt ℝ (fun u ↦ π u x) s
  /-- Pointwise time differentiability of `πHat` on `nhd`. -/
  piHat_diff_time : ∀ x, ∀ s ∈ nhd, DifferentiableAt ℝ (fun u ↦ πHat u x) s
  /-- Spatial differentiability of `π t`. -/
  pi_diff_space : Differentiable ℝ (π t)
  /-- Spatial differentiability of `πHat t`. -/
  piHat_diff_space : Differentiable ℝ (πHat t)
  /-- Spatial differentiability of the true drift `φ t`. -/
  phi_diff_space : Differentiable ℝ (φ t)
  /-- Spatial differentiability of the reference drift `fHat t`. -/
  fHat_diff_space : Differentiable ℝ (fHat t)
  /-- Spatial differentiability of `spatialGrad (π t)`. -/
  grad_pi_diff_space : Differentiable ℝ (spatialGrad (π t))
  /-- Spatial differentiability of `spatialGrad (πHat t)`. -/
  grad_piHat_diff_space : Differentiable ℝ (spatialGrad (πHat t))
  /-- Pointwise Fokker–Planck PDE identity for `π` at time `t`. -/
  fp_pi : ∀ x, deriv (fun u ↦ π u x) t = fokkerPlanckRHS (φ t) D (π t) x
  /-- Pointwise Fokker–Planck PDE identity for `πHat` at time `t`. -/
  fp_piHat : ∀ x, deriv (fun u ↦ πHat u x) t = fokkerPlanckRHS (fHat t) D (πHat t) x
  /-- Lebesgue integrability of the relative entropy integrand on `nhd`. -/
  kl_integrable : ∀ s ∈ nhd, Integrable (fun x ↦ π s x * Real.log (π s x / πHat s x)) volume
  /-- Strong measurability of the pointwise time derivative of the relative entropy integrand. -/
  dt_aestronglyMeasurable :
    AEStronglyMeasurable (fun x ↦
      deriv (fun u ↦ π u x) t * (Real.log (π t x) + 1 - Real.log (πHat t x)) -
        deriv (fun u ↦ πHat u x) t * (π t x / πHat t x)) volume
  /-- Dominating envelope for differentiating the relative entropy integral under the integral. -/
  bound : EuclideanSpace ℝ ι → ℝ
  /-- Lebesgue integrability of the dominating envelope `bound`. -/
  bound_integrable : Integrable bound volume
  /-- Uniform domination of the time derivative of the relative entropy integrand on `nhd`. -/
  dt_bound : ∀ x, ∀ s ∈ nhd,
    |deriv (fun u ↦ π u x) s * (Real.log (π s x) + 1 - Real.log (πHat s x)) -
      deriv (fun u ↦ πHat u x) s * (π s x / πHat s x)| ≤ bound x
  /-- Integrability of the `π`-flux times `log π + 1 - log πHat` for integration by parts. -/
  flux_pi_mul_log_integrable : ∀ i : ι,
    Integrable (fun x ↦
      ((-(π t x • φ t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) x)) i) *
        (Real.log (π t x) + 1 - Real.log (πHat t x))) volume
  /-- Integrability of the `i`-th partial of the `π`-flux times `log π + 1 - log πHat`. -/
  flux_pi_deriv_mul_log_integrable : ∀ i : ι,
    Integrable (fun x ↦
      fderiv ℝ (fun y ↦
        (-(π t y • φ t y) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) y)) i)
        x (EuclideanSpace.single i 1) *
        (Real.log (π t x) + 1 - Real.log (πHat t x))) volume
  /-- Integrability of the `π`-flux times the `i`-th partial of `log π + 1 - log πHat`. -/
  flux_pi_mul_log_deriv_integrable : ∀ i : ι,
    Integrable (fun x ↦
      ((-(π t x • φ t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) x)) i) *
        fderiv ℝ (fun y ↦ Real.log (π t y) + 1 - Real.log (πHat t y))
          x (EuclideanSpace.single i 1)) volume
  /-- Integrability of the `πHat`-flux times `π / πHat` for integration by parts. -/
  flux_piHat_mul_ratio_integrable : ∀ i : ι,
    Integrable (fun x ↦
      ((-(πHat t x • fHat t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) x)) i) *
        (π t x / πHat t x)) volume
  /-- Integrability of the `i`-th partial of the `πHat`-flux times `π / πHat`. -/
  flux_piHat_deriv_mul_ratio_integrable : ∀ i : ι,
    Integrable (fun x ↦
      fderiv ℝ (fun y ↦
        (-(πHat t y • fHat t y) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) y)) i)
        x (EuclideanSpace.single i 1) *
        (π t x / πHat t x)) volume
  /-- Integrability of the `πHat`-flux times the `i`-th partial of `π / πHat`. -/
  flux_piHat_mul_ratio_deriv_integrable : ∀ i : ι,
    Integrable (fun x ↦
      ((-(πHat t x • fHat t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) x)) i) *
        fderiv ℝ (fun y ↦ π t y / πHat t y) x (EuclideanSpace.single i 1)) volume
  /-- Integrability of the drift-score inner product term under `π t`. -/
  drift_inner_integrable :
    Integrable (fun x ↦
      π t x * ⟪φ t x - fHat t x, logScore (π t) x - logScore (πHat t) x⟫_ℝ) volume
  /-- Integrability of the diffusion-weighted relative Fisher information term under `π t`. -/
  fisher_integrable :
    Integrable (fun x ↦
      π t x * ‖(CFC.sqrt D).toEuclideanLin (logScore (π t) x - logScore (πHat t) x)‖ ^ 2) volume
  /-- Integrability of the diffusion-normalized squared drift discrepancy under `π t`. -/
  discrepancy_integrable :
    Integrable (fun x ↦
      π t x * ‖(CFC.sqrt D)⁻¹.toEuclideanLin (φ t x - fHat t x)‖ ^ 2) volume

/-- Exact de Bruijn / Fokker–Planck relative entropy derivative identity:
$\frac{d}{dt} R(\pi_t \| \hat{\pi}_t) = \mathbb{E}_{\pi_t}[\langle \phi_t - \hat{f}_t,
\nabla \ln \pi_t - \nabla \ln \hat{\pi}_t \rangle] - \frac{1}{2} \mathbb{E}_{\pi_t}[\|D^{1/2}
(\nabla \ln \pi_t - \nabla \ln \hat{\pi}_t)\|^2]$. -/
theorem hasDerivAt_integral_relEntropy_fokkerPlanck [Fintype ι] [DecidableEq ι]
    {π πHat : ℝ → EuclideanSpace ℝ ι → ℝ}
    {φ fHat : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {D : Matrix ι ι ℝ} {t : ℝ}
    (h : FokkerPlanckEntropySetup ι π πHat φ fHat D t) :
    HasDerivAt (fun s ↦ ∫ x, π s x * Real.log (π s x / πHat s x))
      ((∫ x, π t x * ⟪φ t x - fHat t x, logScore (π t) x - logScore (πHat t) x⟫_ℝ) -
        (1 / 2 : ℝ) *
          ∫ x, π t x *
            ‖(CFC.sqrt D).toEuclideanLin (logScore (π t) x - logScore (πHat t) x)‖ ^ 2) t := by
  have ht_nhd : t ∈ h.nhd := mem_of_mem_nhds h.nhd_mem
  let F : ℝ → EuclideanSpace ℝ ι → ℝ := fun s x ↦ π s x * Real.log (π s x / πHat s x)
  let F' : ℝ → EuclideanSpace ℝ ι → ℝ := fun s x ↦
    deriv (fun u ↦ π u x) s * (Real.log (π s x) + 1 - Real.log (πHat s x)) -
      deriv (fun u ↦ πHat u x) s * (π s x / πHat s x)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [h.nhd_mem] with s hs
    exact (h.kl_integrable s hs).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ h.nhd, HasDerivAt (F · x) (F' s x) s :=
    ae_of_all _ fun x s hs ↦ hasDerivAt_pointwise_relEntropy
      (h.pi_pos s hs x) (h.piHat_pos s hs x)
      (h.pi_diff_time x s hs).hasDerivAt (h.piHat_diff_time x s hs).hasDerivAt
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ h.nhd, ‖F' s x‖ ≤ h.bound x :=
    ae_of_all _ fun x s hs ↦ by simpa [Real.norm_eq_abs] using h.dt_bound x s hs
  have hder_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le h.nhd_mem hF_meas
    (h.kl_integrable t ht_nhd) h.dt_aestronglyMeasurable hbound h.bound_integrable hdiff)
  have hJ_pi_diff : Differentiable ℝ
      (fun y ↦ -(π t y • φ t y) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) y)) :=
    (h.pi_diff_space.smul h.phi_diff_space).neg.add
      ((D.toEuclideanLin.toContinuousLinearMap.differentiable.comp
        h.grad_pi_diff_space).const_smul (1 / 2 : ℝ))
  have hJ_piHat_diff : Differentiable ℝ
      (fun y ↦ -(πHat t y • fHat t y) +
        (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) y)) :=
    (h.piHat_diff_space.smul h.fHat_diff_space).neg.add
      ((D.toEuclideanLin.toContinuousLinearMap.differentiable.comp
        h.grad_piHat_diff_space).const_smul (1 / 2 : ℝ))
  have hψ1_diff : Differentiable ℝ (fun y ↦ Real.log (π t y) + 1 - Real.log (πHat t y)) :=
    fun y ↦ ((h.pi_diff_space y).log (h.pi_pos t ht_nhd y).ne').add_const 1 |>.sub
      ((h.piHat_diff_space y).log (h.piHat_pos t ht_nhd y).ne')
  have hψ2_diff : Differentiable ℝ (fun y ↦ π t y / πHat t y) := fun y ↦ by
    simpa only [div_eq_mul_inv] using
      (h.pi_diff_space y).fun_mul ((h.piHat_diff_space y).fun_inv (h.piHat_pos t ht_nhd y).ne')
  have hibp1 := integral_vecDiv_mul_eq_neg_integral_inner_spatialGrad hJ_pi_diff hψ1_diff
    h.flux_pi_deriv_mul_log_integrable h.flux_pi_mul_log_deriv_integrable
    h.flux_pi_mul_log_integrable
  have hibp2 := integral_vecDiv_mul_eq_neg_integral_inner_spatialGrad hJ_piHat_diff hψ2_diff
    h.flux_piHat_deriv_mul_ratio_integrable h.flux_piHat_mul_ratio_deriv_integrable
    h.flux_piHat_mul_ratio_integrable
  have hfp1_eq : ∀ x, deriv (fun u ↦ π u x) t * (Real.log (π t x) + 1 - Real.log (πHat t x)) =
      vecDiv (fun y ↦ -(π t y • φ t y) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) y)) x *
        (Real.log (π t x) + 1 - Real.log (πHat t x)) := fun x ↦ by
    rw [h.fp_pi x, fokkerPlanckRHS_eq_vecDiv_flux (h.phi_diff_space x) (h.pi_diff_space x)
      (h.grad_pi_diff_space x)]
  have hfp2_eq : ∀ x, deriv (fun u ↦ πHat u x) t * (π t x / πHat t x) =
      vecDiv (fun y ↦ -(πHat t y • fHat t y) +
        (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) y)) x *
        (π t x / πHat t x) := fun x ↦ by
    rw [h.fp_piHat x, fokkerPlanckRHS_eq_vecDiv_flux (h.fHat_diff_space x) (h.piHat_diff_space x)
      (h.grad_piHat_diff_space x)]
  have hterm1_int : Integrable
      (fun x ↦ deriv (fun u ↦ π u x) t * (Real.log (π t x) + 1 - Real.log (πHat t x)))
      volume := by
    simp_rw [hfp1_eq]
    have hsum : (fun x ↦ vecDiv
        (fun y ↦ -(π t y • φ t y) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) y)) x *
          (Real.log (π t x) + 1 - Real.log (πHat t x))) =
        fun x ↦ ∑ i : ι,
          fderiv ℝ (fun y ↦
            (-(π t y • φ t y) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) y)) i)
            x (EuclideanSpace.single i 1) *
            (Real.log (π t x) + 1 - Real.log (πHat t x)) := by
      ext x; simp [vecDiv_apply, Finset.sum_mul]
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun i _ ↦ h.flux_pi_deriv_mul_log_integrable i
  have hterm2_int : Integrable
      (fun x ↦ deriv (fun u ↦ πHat u x) t * (π t x / πHat t x)) volume := by
    simp_rw [hfp2_eq]
    have hsum : (fun x ↦ vecDiv
        (fun y ↦ -(πHat t y • fHat t y) +
          (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) y)) x *
          (π t x / πHat t x)) =
        fun x ↦ ∑ i : ι,
          fderiv ℝ (fun y ↦
            (-(πHat t y • fHat t y) +
              (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) y)) i)
            x (EuclideanSpace.single i 1) *
            (π t x / πHat t x) := by
      ext x; simp [vecDiv_apply, Finset.sum_mul]
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun i _ ↦ h.flux_piHat_deriv_mul_ratio_integrable i
  have hgrad_ψ1 : ∀ x,
      spatialGrad (fun y ↦ Real.log (π t y) + 1 - Real.log (πHat t y)) x =
        logScore (π t) x - logScore (πHat t) x := fun x ↦ by
    have hl1 : DifferentiableAt ℝ (fun y ↦ Real.log (π t y)) x :=
      (h.pi_diff_space x).log (h.pi_pos t ht_nhd x).ne'
    have hl2 : DifferentiableAt ℝ (fun y ↦ Real.log (πHat t y)) x :=
      (h.piHat_diff_space x).log (h.piHat_pos t ht_nhd x).ne'
    rw [spatialGrad_sub (hl1.add_const 1) hl2]
    have hadd1 : spatialGrad (fun y ↦ Real.log (π t y) + 1) x = logScore (π t) x := by
      rw [spatialGrad_add hl1 (differentiableAt_const 1), spatialGrad_const, add_zero,
        logScore_apply]
    rw [hadd1]
    rfl
  have hgrad_ψ2 : ∀ x,
      spatialGrad (fun y ↦ π t y / πHat t y) x =
        (π t x / πHat t x) • (logScore (π t) x - logScore (πHat t) x) := fun x ↦
    spatialGrad_div_eq_smul_sub_logScore (h.pi_diff_space x) (h.piHat_diff_space x)
      (h.pi_pos t ht_nhd x).ne' (h.piHat_pos t ht_nhd x).ne'
  have hR_herm : (CFC.sqrt D).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg D)).isHermitian
  have hDD : CFC.sqrt D * CFC.sqrt D = D :=
    CFC.sqrt_mul_sqrt_self D h.D_posDef.posSemidef.nonneg
  have hD_quad : ∀ v : EuclideanSpace ℝ ι,
      ⟪D.toEuclideanLin v, v⟫_ℝ = ‖(CFC.sqrt D).toEuclideanLin v‖ ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.toEuclideanCLM_apply (CFC.sqrt D) v,
      ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      hR_herm.eq, ← mul_apply_eq_comp, ← map_mul, hDD,
      Matrix.toEuclideanCLM_apply, real_inner_comm]
  have hpt_comb : ∀ x,
      -⟪-(π t x • φ t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) x),
          spatialGrad (fun y ↦ Real.log (π t y) + 1 - Real.log (πHat t y)) x⟫_ℝ +
        ⟪-(πHat t x • fHat t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) x),
          spatialGrad (fun y ↦ π t y / πHat t y) x⟫_ℝ =
        π t x * ⟪φ t x - fHat t x, logScore (π t) x - logScore (πHat t) x⟫_ℝ -
          (1 / 2 : ℝ) * (π t x *
            ‖(CFC.sqrt D).toEuclideanLin (logScore (π t) x - logScore (πHat t) x)‖ ^ 2) := by
    intro x
    set Δ := logScore (π t) x - logScore (πHat t) x
    rw [hgrad_ψ1 x, hgrad_ψ2 x,
      ← smul_logScore_eq_spatialGrad (h.pi_diff_space x) (h.pi_pos t ht_nhd x).ne',
      ← smul_logScore_eq_spatialGrad (h.piHat_diff_space x) (h.piHat_pos t ht_nhd x).ne']
    have hlin1 : (1 / 2 : ℝ) • D.toEuclideanLin (π t x • logScore (π t) x) =
        π t x • ((1 / 2 : ℝ) • D.toEuclideanLin (logScore (π t) x)) := by
      rw [map_smul, smul_comm]
    have hlin2 : (1 / 2 : ℝ) • D.toEuclideanLin (πHat t x • logScore (πHat t) x) =
        πHat t x • ((1 / 2 : ℝ) • D.toEuclideanLin (logScore (πHat t) x)) := by
      rw [map_smul, smul_comm]
    rw [hlin1, hlin2]
    have hne : πHat t x ≠ 0 := (h.piHat_pos t ht_nhd x).ne'
    simp only [inner_add_left, inner_neg_left, inner_smul_left, inner_smul_right, conj_trivial]
    have hD_sub : D.toEuclideanLin (logScore (π t) x) - D.toEuclideanLin (logScore (πHat t) x) =
        D.toEuclideanLin Δ := (map_sub D.toEuclideanLin _ _).symm
    have hD_norm : ⟪D.toEuclideanLin (logScore (π t) x), Δ⟫_ℝ -
        ⟪D.toEuclideanLin (logScore (πHat t) x), Δ⟫_ℝ = ‖(CFC.sqrt D).toEuclideanLin Δ‖ ^ 2 := by
      rw [← inner_sub_left, hD_sub, hD_quad Δ]
    have h_inner_sub : ⟪φ t x, Δ⟫_ℝ - ⟪fHat t x, Δ⟫_ℝ = ⟪φ t x - fHat t x, Δ⟫_ℝ :=
      (inner_sub_left (φ t x) (fHat t x) Δ).symm
    have hcomb :
        -(-(π t x * ⟪φ t x, Δ⟫_ℝ) +
            π t x * ((1 / 2 : ℝ) * ⟪D.toEuclideanLin (logScore (π t) x), Δ⟫_ℝ)) +
          (π t x / πHat t x) * (-(πHat t x * ⟪fHat t x, Δ⟫_ℝ) +
            πHat t x * ((1 / 2 : ℝ) * ⟪D.toEuclideanLin (logScore (πHat t) x), Δ⟫_ℝ)) =
          π t x * (⟪φ t x, Δ⟫_ℝ - ⟪fHat t x, Δ⟫_ℝ) -
            (1 / 2 : ℝ) * (π t x * (⟪D.toEuclideanLin (logScore (π t) x), Δ⟫_ℝ -
              ⟪D.toEuclideanLin (logScore (πHat t) x), Δ⟫_ℝ)) := by
      field_simp [hne]; ring
    change -(-(π t x * ⟪φ t x, Δ⟫_ℝ) +
        π t x * ((1 / 2 : ℝ) * ⟪D.toEuclideanLin (logScore (π t) x), Δ⟫_ℝ)) +
      (π t x / πHat t x) * (-(πHat t x * ⟪fHat t x, Δ⟫_ℝ) +
        πHat t x * ((1 / 2 : ℝ) * ⟪D.toEuclideanLin (logScore (πHat t) x), Δ⟫_ℝ)) = _
    rw [hcomb, h_inner_sub, hD_norm]
  refine hder_int.2.congr_deriv ?_
  calc
    ∫ x, F' t x ∂volume
        = (∫ x, deriv (fun u ↦ π u x) t * (Real.log (π t x) + 1 - Real.log (πHat t x))) -
            ∫ x, deriv (fun u ↦ πHat u x) t * (π t x / πHat t x) :=
          integral_sub hterm1_int hterm2_int
    _ = (∫ x, vecDiv
          (fun y ↦ -(π t y • φ t y) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) y)) x *
          (Real.log (π t x) + 1 - Real.log (πHat t x))) -
          (∫ x, vecDiv
            (fun y ↦ -(πHat t y • fHat t y) +
              (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) y)) x *
            (π t x / πHat t x)) := by
          simp_rw [hfp1_eq, hfp2_eq]
    _ = (-∫ x, ⟪-(π t x • φ t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) x),
          spatialGrad (fun y ↦ Real.log (π t y) + 1 - Real.log (πHat t y)) x⟫_ℝ) +
          ∫ x, ⟪-(πHat t x • fHat t x) +
            (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) x),
            spatialGrad (fun y ↦ π t y / πHat t y) x⟫_ℝ := by
          rw [hibp1, hibp2]; ring
    _ = ∫ x, (-⟪-(π t x • φ t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) x),
          spatialGrad (fun y ↦ Real.log (π t y) + 1 - Real.log (πHat t y)) x⟫_ℝ +
          ⟪-(πHat t x • fHat t x) +
            (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) x),
            spatialGrad (fun y ↦ π t y / πHat t y) x⟫_ℝ) := by
          rw [← integral_neg]
          refine (integral_add ?_ ?_).symm
          · have hsum : (fun x ↦ -⟪-(π t x • φ t x) +
                (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) x),
                spatialGrad (fun y ↦ Real.log (π t y) + 1 - Real.log (πHat t y)) x⟫_ℝ) =
                fun x ↦ -∑ i : ι,
                  ((-(π t x • φ t x) + (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (π t) x)) i) *
                    fderiv ℝ (fun y ↦ Real.log (π t y) + 1 - Real.log (πHat t y))
                      x (EuclideanSpace.single i 1) := by
              ext x; simp [PiLp.inner_apply, spatialGrad_apply, mul_comm]
            rw [hsum]
            exact (integrable_finsetSum Finset.univ
              fun i _ ↦ h.flux_pi_mul_log_deriv_integrable i).neg
          · have hsum : (fun x ↦ ⟪-(πHat t x • fHat t x) +
                (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) x),
                spatialGrad (fun y ↦ π t y / πHat t y) x⟫_ℝ) =
                fun x ↦ ∑ i : ι,
                  ((-(πHat t x • fHat t x) +
                    (1 / 2 : ℝ) • D.toEuclideanLin (spatialGrad (πHat t) x)) i) *
                    fderiv ℝ (fun y ↦ π t y / πHat t y) x (EuclideanSpace.single i 1) := by
              ext x; simp [PiLp.inner_apply, spatialGrad_apply, mul_comm]
            rw [hsum]
            exact integrable_finsetSum Finset.univ
              fun i _ ↦ h.flux_piHat_mul_ratio_deriv_integrable i
    _ = (∫ x, π t x * ⟪φ t x - fHat t x, logScore (π t) x - logScore (πHat t) x⟫_ℝ) -
          (1 / 2 : ℝ) *
            ∫ x, π t x *
              ‖(CFC.sqrt D).toEuclideanLin (logScore (π t) x - logScore (πHat t) x)‖ ^ 2 := by
          simp_rw [hpt_comb]
          rw [integral_sub h.drift_inner_integrable (h.fisher_integrable.const_mul (1 / 2 : ℝ)),
            integral_const_mul]

/-- Exact de Bruijn / Fokker–Planck relative entropy derivative identity stated directly for
`InformationTheory.klDiv (densityMeasure (π ·)) (densityMeasure (πHat ·))`. -/
theorem hasDerivAt_klDiv_fokkerPlanck [Fintype ι] [DecidableEq ι]
    {π πHat : ℝ → EuclideanSpace ℝ ι → ℝ}
    {φ fHat : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {D : Matrix ι ι ℝ} {t : ℝ}
    (h : FokkerPlanckEntropySetup ι π πHat φ fHat D t) :
    HasDerivAt
      (fun s ↦ (InformationTheory.klDiv (densityMeasure (π s)) (densityMeasure (πHat s))).toReal)
      ((∫ x, π t x * ⟪φ t x - fHat t x, logScore (π t) x - logScore (πHat t) x⟫_ℝ) -
        (1 / 2 : ℝ) *
          ∫ x, π t x *
            ‖(CFC.sqrt D).toEuclideanLin (logScore (π t) x - logScore (πHat t) x)‖ ^ 2) t := by
  refine (hasDerivAt_integral_relEntropy_fokkerPlanck h).congr_of_eventuallyEq ?_
  filter_upwards [h.nhd_mem] with s hs
  exact toReal_klDiv_densityMeasure_eq
    (h.pi_continuous s hs).measurable (h.piHat_continuous s hs).measurable
    (h.pi_pos s hs) (h.piHat_pos s hs) (h.pi_mass s hs) (h.piHat_mass s hs)
    (h.kl_integrable s hs)

/-- **Relative entropy growth rate upper bound (Fokker–Planck)**: if $\pi_t$ and $\hat{\pi}_t$
satisfy the Fokker–Planck equation with common positive-definite diffusion $D$ and drifts
$\phi_t, \hat{f}_t$, then
$\frac{d}{dt} R(\pi_t \| \hat{\pi}_t) \le \frac{1}{2} \mathbb{E}_{\pi_t}[\|D^{-1/2}(\phi_t -
\hat{f}_t)\|_2^2]$. -/
theorem deriv_klDiv_fokkerPlanck_le [Fintype ι] [DecidableEq ι]
    {π πHat : ℝ → EuclideanSpace ℝ ι → ℝ}
    {φ fHat : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {D : Matrix ι ι ℝ} {t : ℝ}
    (h : FokkerPlanckEntropySetup ι π πHat φ fHat D t) :
    deriv
        (fun s ↦ (InformationTheory.klDiv (densityMeasure (π s)) (densityMeasure (πHat s))).toReal)
        t ≤
      (1 / 2 : ℝ) *
        ∫ x, ‖(CFC.sqrt D)⁻¹.toEuclideanLin (φ t x - fHat t x)‖ ^ 2 ∂(densityMeasure (π t)) := by
  have ht_nhd : t ∈ h.nhd := mem_of_mem_nhds h.nhd_mem
  rw [(hasDerivAt_klDiv_fokkerPlanck h).deriv,
    integral_densityMeasure_eq (h.pi_continuous t ht_nhd).measurable
      (fun x ↦ (h.pi_pos t ht_nhd x).le),
    ← integral_const_mul (1 / 2 : ℝ)
      (fun x ↦ π t x * ‖(CFC.sqrt D)⁻¹.toEuclideanLin (φ t x - fHat t x)‖ ^ 2),
    ← integral_const_mul (1 / 2 : ℝ)
      (fun x ↦ π t x * ‖(CFC.sqrt D).toEuclideanLin (logScore (π t) x - logScore (πHat t) x)‖ ^ 2),
    ← integral_sub h.drift_inner_integrable (h.fisher_integrable.const_mul (1 / 2 : ℝ))]
  refine integral_mono
    (h.drift_inner_integrable.sub (h.fisher_integrable.const_mul (1 / 2 : ℝ)))
    (h.discrepancy_integrable.const_mul (1 / 2 : ℝ)) fun x ↦ ?_
  have hy := inner_sub_half_norm_sqrt_le_half_norm_inv_sqrt h.D_posDef
    (φ t x - fHat t x) (logScore (π t) x - logScore (πHat t) x)
  have hmul := mul_le_mul_of_nonneg_left hy (h.pi_pos t ht_nhd x).le
  linarith

end FokkerPlanckEntropyRate

end Papers.arxiv_2607_16977
