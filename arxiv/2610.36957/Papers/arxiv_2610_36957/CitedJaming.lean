module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.Complex.MultiplicativeCharacter
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Jaming's `L¹(ℝⁿ) → C₀(ℝⁿ)` Convolution Homomorphism Characterization

This module defines convolution on `L¹(ℝⁿ, ℂ)` and proves Jaming's characterization theorem cited
in the introduction of `Fourier_Char.tex` (`arXiv:2610.36957v1`)
under standard Lean axioms: every continuous linear operator `T : L¹(ℝⁿ) →L[ℂ] C₀(ℝⁿ)`
satisfying `T (f * g) = T f * T g` has the form `T f ξ = χ_E(ξ) 𝓕 f (φ ξ)` for an open set
`E ⊆ ℝⁿ` and a map `φ : ℝⁿ → ℝⁿ` continuous on `E`.

## Main declarations

* `Papers.arxiv_2610_36957.l1Conv`: `L¹(ℝⁿ, ℂ)` convolution.
* `Papers.arxiv_2610_36957.l1Conv_def`, `Papers.arxiv_2610_36957.coeFn_l1Conv`,
  `Papers.arxiv_2610_36957.l1Conv_comm`: basic API for `l1Conv`.
* `Papers.arxiv_2610_36957.th_jaming`: `L¹(ℝⁿ) → C₀(ℝⁿ)` convolution homomorphism theorem.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1): Section 1, `th: jaming`
  (`L75-85`).
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology ZeroAtInfty

namespace Papers.arxiv_2610_36957

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

section JamingCharacterization

/-- Convolution `f * g` in `L¹(ℝⁿ, ℂ)`, defined as the `L¹` equivalence class of the Lebesgue
convolution `(f ⋆ g)(x) = ∫ y, f y * g (x - y)`. -/
noncomputable def l1Conv {n : ℕ}
    (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((MeasureTheory.L1.integrable_coeFn f).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (MeasureTheory.L1.integrable_coeFn g)).toL1 _

/-- Definitional unfolding of `l1Conv`. -/
theorem l1Conv_def {n : ℕ}
    (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    l1Conv f g = ((MeasureTheory.L1.integrable_coeFn f).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) (MeasureTheory.L1.integrable_coeFn g)).toL1 _ := by
  rfl

/-- Almost-everywhere pointwise formula `(l1Conv f g)(x) = ∫ y, f (x - y) * g y`. -/
theorem coeFn_l1Conv {n : ℕ}
    (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (l1Conv f g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, f (x - y) * g y := by
  filter_upwards [((MeasureTheory.L1.integrable_coeFn f).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (MeasureTheory.L1.integrable_coeFn g)).coeFn_toL1] with x hx
  exact hx.trans (MeasureTheory.convolution_mul_swap (f := (f : Euc n → ℂ)) (g := (g : Euc n → ℂ)))

/-- Commutativity of `L¹(ℝⁿ, ℂ)` convolution. -/
theorem l1Conv_comm {n : ℕ}
    (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    l1Conv f g = l1Conv g f := by
  refine Lp.ext ?_
  have hflip : (ContinuousLinearMap.mul ℂ ℂ).flip = ContinuousLinearMap.mul ℂ ℂ :=
    ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a
  have hsymm : ((f : Euc n → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) =
      ((g : Euc n → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) :=
    MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℂ ℂ) hflip
  filter_upwards [((MeasureTheory.L1.integrable_coeFn f).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) (MeasureTheory.L1.integrable_coeFn g)).coeFn_toL1,
    ((MeasureTheory.L1.integrable_coeFn g).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) (MeasureTheory.L1.integrable_coeFn f)).coeFn_toL1]
    with x hx₁ hx₂
  exact hx₁.trans ((congrFun hsymm x).trans hx₂.symm)

private theorem translateLp_l1Conv {n : ℕ} (h : Euc n) (f g : Lp ℂ 1 (volume : Measure (Euc n))) :
    MeasureTheory.Measure.translateLp volume 1 h (l1Conv f g) =
      l1Conv (MeasureTheory.Measure.translateLp volume 1 h f) g := by
  refine Lp.ext ?_
  have hmp := (MeasureTheory.measurePreserving_add_right
    (volume : Measure (Euc n)) h).quasiMeasurePreserving
  filter_upwards [MeasureTheory.Measure.coeFn_translateLp h (l1Conv f g),
    hmp.ae (coeFn_l1Conv f g),
    coeFn_l1Conv (MeasureTheory.Measure.translateLp volume 1 h f) g] with x hx₁ hx₂ hx₃
  rw [hx₁, Function.comp_apply, hx₂, hx₃]
  refine integral_congr_ae ?_
  have hsub := ((MeasureTheory.measurePreserving_add_left (volume : Measure (Euc n)) x).comp
    (MeasureTheory.Measure.measurePreserving_neg (volume : Measure (Euc n)))).quasiMeasurePreserving
  filter_upwards [hsub.ae (MeasureTheory.Measure.coeFn_translateLp h f)] with y hy
  have hy' : MeasureTheory.Measure.translateLp volume 1 h f (x - y) = f (x - y + h) := by
    simpa [Function.comp_apply, sub_eq_add_neg] using hy
  rw [hy', sub_add_eq_add_sub]

private theorem integrable_smul_translateLp_neg {n : ℕ}
    (f g : Lp ℂ 1 (volume : Measure (Euc n))) :
    Integrable (fun y ↦ f y • MeasureTheory.Measure.translateLp volume 1 (-y) g) volume := by
  have hcont : Continuous (fun y : Euc n ↦ MeasureTheory.Measure.translateLp volume 1 (-y) g) :=
    (MeasureTheory.Measure.continuous_translateLp ENNReal.one_ne_top g).comp continuous_neg
  refine ((MeasureTheory.L1.integrable_coeFn f).norm.mul_const ‖g‖).mono'
    ((MeasureTheory.L1.integrable_coeFn f).aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ by rw [norm_smul, LinearIsometryEquiv.norm_map])

private theorem l1Conv_eq_bochner_integral {n : ℕ} (f g : Lp ℂ 1 (volume : Measure (Euc n))) :
    l1Conv f g = ∫ y, f y • MeasureTheory.Measure.translateLp volume 1 (-y) g := by
  let v : Lp ℂ 1 (volume : Measure (Euc n)) :=
    ∫ y, f y • MeasureTheory.Measure.translateLp volume 1 (-y) g
  refine Lp.ext ((MeasureTheory.L1.integrable_coeFn (l1Conv f g)).ae_eq_of_forall_setIntegral_eq _ _
    (MeasureTheory.L1.integrable_coeFn v) fun s _ _ ↦ ?_)
  let S : Lp ℂ 1 (volume : Measure (Euc n)) →L[ℂ] ℂ :=
    (MeasureTheory.L1.integralCLM' (μ := (volume : Measure (Euc n)).restrict s) ℂ).comp
      (MeasureTheory.LpToLpRestrictCLM (Euc n) ℂ ℂ volume 1 s)
  have hS : ∀ u : Lp ℂ 1 (volume : Measure (Euc n)), S u = ∫ x in s, u x := fun u ↦ by
    rw [ContinuousLinearMap.comp_apply, ← MeasureTheory.L1.integral_eq',
      MeasureTheory.L1.integral_eq_integral]
    exact integral_congr_ae (MeasureTheory.LpToLpRestrictCLM_coeFn ℂ s u)
  have htr : ∀ y : Euc n, ∫ x in s, MeasureTheory.Measure.translateLp volume 1 (-y) g x =
      ∫ x in s, g (x - y) := fun y ↦ by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [MeasureTheory.Measure.coeFn_translateLp (-y) g] with x hx
    exact hx.trans (by simp [sub_eq_add_neg])
  have hlhs : ∫ x in s, l1Conv f g x = ∫ x in s, ∫ y, f y * g (x - y) :=
    integral_congr_ae (ae_restrict_of_ae
      (((MeasureTheory.L1.integrable_coeFn f).integrable_convolution
        (ContinuousLinearMap.mul ℂ ℂ) (MeasureTheory.L1.integrable_coeFn g)).coeFn_toL1))
  have hrhs : ∫ x in s, v x = ∫ y, ∫ x in s, f y * g (x - y) := by
    rw [← hS v, show v = ∫ y, f y • MeasureTheory.Measure.translateLp volume 1 (-y) g from rfl,
      ← S.integral_comp_comm (integrable_smul_translateLp_neg f g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [S.map_smul, smul_eq_mul, hS, htr, ← integral_const_mul]
  rw [hlhs, hrhs]
  have hint_prod : Integrable (fun p : Euc n × Euc n ↦ f p.2 * g (p.1 - p.2))
      (((volume : Measure (Euc n)).restrict s).prod volume) := by
    rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ]
    exact ((MeasureTheory.L1.integrable_coeFn f).convolution_integrand
      (ContinuousLinearMap.mul ℂ ℂ) (MeasureTheory.L1.integrable_coeFn g)).restrict
  exact MeasureTheory.integral_integral_swap (f := fun x y ↦ f y * g (x - y)) hint_prod

private theorem fourier_mod_gaussian_eq {n : ℕ} (a ζ : Euc n) :
    𝓕 (fun x : Euc n ↦ 𝐞 ⟪x, a⟫ • Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2)) ζ =
      Complex.exp (-(Real.pi : ℂ) * ‖ζ - a‖ ^ 2) := by
  have hpi : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  let g0 : 𝓢(Euc n, ℂ) := SchwartzMap.gaussian hpi
  have hfn : (fun x : Euc n ↦ 𝐞 ⟪x, a⟫ • Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2)) =
      fun x : Euc n ↦ 𝐞 ⟪x, a⟫ • (g0 : Euc n → ℂ) x := by
    ext x; simp [g0, SchwartzMap.gaussian_apply]
  rw [hfn, TauCeti.fourier_fourierChar_smul]
  have hinv := SchwartzMap.fourierInv_gaussian hpi (-(ζ - a))
  have hrel : 𝓕 (g0 : Euc n → ℂ) (ζ - a) = 𝓕⁻ g0 (-(ζ - a)) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourier_eq, Real.fourierInv_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [← inner_neg_right, neg_sub])
  rw [hrel, hinv, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow,
    one_mul, norm_neg]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- **Characterization of `L¹(ℝⁿ) → C₀(ℝⁿ)` convolution homomorphisms**: every continuous linear
operator `T : L¹(ℝⁿ) →L[ℂ] C₀(ℝⁿ)` satisfying `T(f * g) = T f * T g` is represented by
`T f ξ = Set.indicator E (fun η ↦ 𝓕 f (φ η)) ξ` for an open subset `E ⊆ ℝⁿ` and a map
`φ : ℝⁿ → ℝⁿ` continuous on `E`. -/
theorem th_jaming {n : ℕ}
    (T : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      C₀(EuclideanSpace ℝ (Fin n), ℂ))
    (hconv : ∀ f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      T (l1Conv f g) = T f * T g) :
    ∃ (E : Set (EuclideanSpace ℝ (Fin n)))
      (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsOpen E ∧ ContinuousOn φ E ∧
      ∀ (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (ξ : EuclideanSpace ℝ (Fin n)),
        T f ξ = Set.indicator E (fun η ↦ 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (φ η)) ξ := by
  classical
  let E : Set (Euc n) := {ξ | ∃ f : Lp ℂ 1 (volume : Measure (Euc n)), T f ξ ≠ 0}
  have hE_open : IsOpen E := by
    have hE_eq : E = ⋃ f : Lp ℂ 1 (volume : Measure (Euc n)), {ξ : Euc n | T f ξ ≠ 0} := by
      ext ξ; simp [E]
    rw [hE_eq]
    exact isOpen_iUnion fun f ↦ isOpen_compl_singleton.preimage (T f).continuous
  have hex_phi : ∀ ξ ∈ E, ∃ w : Euc n, ∀ f : Lp ℂ 1 (volume : Measure (Euc n)),
      T f ξ = 𝓕 (f : Euc n → ℂ) w := by
    intro ξ ⟨f₀, hf₀⟩
    let χ : Euc n → ℂ := fun y ↦ T (MeasureTheory.Measure.translateLp volume 1 (-y) f₀) ξ / T f₀ ξ
    have hχ_cont : Continuous χ := by
      have hc := (((ZeroAtInftyContinuousMap.evalCLM ℂ ξ).continuous.comp
        (T.continuous.comp ((MeasureTheory.Measure.continuous_translateLp
          ENNReal.one_ne_top f₀).comp continuous_neg))).div_const (T f₀ ξ))
      simpa only [Function.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply] using hc
    have hχ_bdd : ∃ C : ℝ, ∀ y : Euc n, ‖χ y‖ ≤ C := by
      refine ⟨‖T‖ * ‖f₀‖ / ‖T f₀ ξ‖, fun y ↦ ?_⟩
      dsimp [χ]; rw [norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      exact (ZeroAtInftyContinuousMap.norm_coe_le_norm _ ξ).trans
        ((T.le_opNorm _).trans (by rw [LinearIsometryEquiv.norm_map]))
    have hχ0 : χ 0 = 1 := by
      dsimp [χ]; rw [neg_zero, MeasureTheory.Measure.translateLp_zero, div_self hf₀]
    have hχ_ne : χ ≠ 0 := fun h0 ↦ one_ne_zero (hχ0.symm.trans (congrFun h0 0))
    have hχ_add : ∀ x y : Euc n, χ (x + y) = χ x * χ y := by
      intro x y
      have htr_eq : l1Conv (MeasureTheory.Measure.translateLp volume 1 (-x) f₀)
            (MeasureTheory.Measure.translateLp volume 1 (-y) f₀) =
          l1Conv (MeasureTheory.Measure.translateLp volume 1 (-(x + y)) f₀) f₀ := by
        rw [← translateLp_l1Conv (-x), l1Conv_comm f₀, ← translateLp_l1Conv (-y)]
        have hcomp : MeasureTheory.Measure.translateLp volume 1 (-x)
            (MeasureTheory.Measure.translateLp volume 1 (-y) (l1Conv f₀ f₀)) =
            MeasureTheory.Measure.translateLp volume 1 (-(x + y)) (l1Conv f₀ f₀) := by
          rw [neg_add_rev, add_comm (-y) (-x), MeasureTheory.Measure.translateLp_add]; rfl
        rw [hcomp, translateLp_l1Conv]
      have heval := congrArg (fun u : C₀(Euc n, ℂ) ↦ u ξ) (congrArg T htr_eq)
      rw [hconv, hconv] at heval
      change T (MeasureTheory.Measure.translateLp volume 1 (-x) f₀) ξ *
          T (MeasureTheory.Measure.translateLp volume 1 (-y) f₀) ξ =
        T (MeasureTheory.Measure.translateLp volume 1 (-(x + y)) f₀) ξ * T f₀ ξ at heval
      dsimp [χ]; rw [div_mul_div_comm, heval, mul_div_mul_right _ _ hf₀]
    obtain ⟨w, hw⟩ :=
      InnerProductSpace.eq_exp_neg_two_pi_I_inner_of_continuous_bounded_add_mul
        hχ_cont hχ_bdd hχ_ne hχ_add
    refine ⟨w, fun f ↦ ?_⟩
    let Lξ : Lp ℂ 1 (volume : Measure (Euc n)) →L[ℂ] ℂ :=
      (ZeroAtInftyContinuousMap.evalCLM ℂ ξ).comp T
    have hLξ_conv : Lξ (l1Conv f f₀) = T f ξ * T f₀ ξ := by
      rw [ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply, hconv]; rfl
    rw [l1Conv_eq_bochner_integral,
      ← Lξ.integral_comp_comm (integrable_smul_translateLp_neg f f₀)] at hLξ_conv
    have hint_eq : (∫ y : Euc n, Lξ (f y • MeasureTheory.Measure.translateLp volume 1 (-y) f₀)) =
        𝓕 (f : Euc n → ℂ) w * T f₀ ξ := by
      have hcongr : (fun y : Euc n ↦
          Lξ (f y • MeasureTheory.Measure.translateLp volume 1 (-y) f₀)) =
          fun y : Euc n ↦ (𝐞 (-⟪y, w⟫) • (f : Euc n → ℂ) y) * T f₀ ξ := by
        ext y
        rw [Lξ.map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
          ZeroAtInftyContinuousMap.evalCLM_apply, Circle.smul_def, smul_eq_mul]
        have hchar : (𝐞 (-⟪y, w⟫) : ℂ) =
            Complex.exp (-(2 * Real.pi * Complex.I) * (⟪y, w⟫ : ℂ)) := by
          rw [Real.fourierChar_apply]; congr 1; push_cast; ring
        have hTy : T (MeasureTheory.Measure.translateLp volume 1 (-y) f₀) ξ = χ y * T f₀ ξ :=
          (div_mul_cancel₀ _ hf₀).symm
        rw [hTy, hw y, hchar]; ring
      rw [hcongr, integral_mul_const, Real.fourier_eq]
    exact mul_right_cancel₀ hf₀ (hLξ_conv.symm.trans hint_eq)
  let φ : Euc n → Euc n := fun ξ ↦ if hξ : ξ ∈ E then (hex_phi ξ hξ).choose else 0
  have hT_eq : ∀ (f : Lp ℂ 1 (volume : Measure (Euc n))) (ξ : Euc n),
      T f ξ = Set.indicator E (fun η ↦ 𝓕 (f : Euc n → ℂ) (φ η)) ξ := by
    intro f ξ
    by_cases hξ : ξ ∈ E
    · rw [Set.indicator_of_mem hξ]; dsimp only [φ]
      simp only [hξ, ↓reduceDIte]
      exact (hex_phi ξ hξ).choose_spec f
    · rw [Set.indicator_of_notMem hξ]; by_contra hne; exact hξ ⟨f, hne⟩
  have hφ_cont : ContinuousOn φ E := by
    intro ξ₀ hξ₀
    refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    have hpi : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
    let g0 : 𝓢(Euc n, ℂ) := SchwartzMap.gaussian hpi
    let hfun : Euc n → ℂ := fun x ↦ 𝐞 ⟪x, φ ξ₀⟫ • g0 x
    have hh_int : Integrable hfun volume :=
      g0.integrable.norm.mono'
        ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          g0.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simp [hfun])
    let hL1 : Lp ℂ 1 (volume : Measure (Euc n)) := hh_int.toL1 hfun
    have hFour : ∀ ζ : Euc n,
        𝓕 (hL1 : Euc n → ℂ) ζ = Complex.exp (-(Real.pi : ℂ) * ‖ζ - φ ξ₀‖ ^ 2) := by
      intro ζ
      have hae : 𝓕 (hL1 : Euc n → ℂ) ζ = 𝓕 hfun ζ := by
        rw [Real.fourier_eq, Real.fourier_eq]
        refine integral_congr_ae ?_
        filter_upwards [hh_int.coeFn_toL1] with x hx; rw [hx]
      rw [hae]
      simpa [hfun, g0, SchwartzMap.gaussian_apply] using fourier_mod_gaussian_eq (φ ξ₀) ζ
    have hbound_lt : Real.exp (-Real.pi * ε ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, sq_pos_of_pos hε])
    have hξ₀_val : ‖T hL1 ξ₀‖ = 1 := by
      rw [hT_eq hL1 ξ₀, Set.indicator_of_mem hξ₀, hFour (φ ξ₀), sub_self, norm_zero]; simp
    have hev1 : ∀ᶠ η in 𝓝 ξ₀, Real.exp (-Real.pi * ε ^ 2) < ‖T hL1 η‖ := by
      have hlt : Real.exp (-Real.pi * ε ^ 2) < ((fun a ↦ ‖a‖) ∘ ⇑(T hL1)) ξ₀ := by
        simpa [hξ₀_val] using hbound_lt
      exact (continuous_norm.comp (T hL1).continuous).continuousAt.eventually (lt_mem_nhds hlt)
    filter_upwards [hE_open.mem_nhds hξ₀, hev1] with η hηE hη_gt
    rw [hT_eq hL1 η, Set.indicator_of_mem hηE, hFour (φ η)] at hη_gt
    have hnorm_exp : ‖Complex.exp (-(Real.pi : ℂ) * ‖φ η - φ ξ₀‖ ^ 2)‖ =
        Real.exp (-Real.pi * ‖φ η - φ ξ₀‖ ^ 2) := by
      rw [show -(Real.pi : ℂ) * (‖φ η - φ ξ₀‖ : ℂ) ^ 2 =
        ((-Real.pi * ‖φ η - φ ξ₀‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm_exp, Real.exp_lt_exp] at hη_gt
    rw [dist_eq_norm]
    have hsq : ‖φ η - φ ξ₀‖ ^ 2 < ε ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith [norm_nonneg (φ η - φ ξ₀)]
  exact ⟨E, φ, hE_open, hφ_cont, hT_eq⟩

end JamingCharacterization

end Papers.arxiv_2610_36957
