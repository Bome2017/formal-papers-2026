module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Hu, Jindong Wang, Jinchao Xu,
   "ReLU$^k$ Neural de Rham Complexes", arXiv:2607.22478, https://arxiv.org/abs/2607.22478.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Constant Differential Forms and the Weak de Rham Complex

Constant differential $p$-forms, weak exterior derivatives on an open domain
$\Omega \subseteq \mathbb{R}^d$, and the ambient weak de Rham cochain complex
$(H\Lambda^\bullet(\Omega), d^\bullet)$ in `CochainComplex (ModuleCat ℝ) ℕ`, built over
`EuclideanSpace`, `TestFunction`, `TauCeti.HasWeakFDerivOn`, and `AEEqFun`.

## Main declarations

* `Papers.arxiv_2607_22478.subsingleton_alternatingMap_of_lt`,
  `Papers.arxiv_2607_22478.constForm`, `Papers.arxiv_2607_22478.extDeriv_constForm`: degree
  vanishing above $d$ and constant $p$-forms.
* `Papers.arxiv_2607_22478.HasWeakExtDerivOn`,
  `Papers.arxiv_2607_22478.hasWeakExtDerivOn_const`,
  `Papers.arxiv_2607_22478.hasWeakExtDerivOn_of_hasWeakFDerivOn`,
  `Papers.arxiv_2607_22478.hasWeakExtDerivOn_extDeriv_of_locallyLipschitzOn`,
  `Papers.arxiv_2607_22478.HasWeakExtDerivOn.hasWeakExtDerivOn_zero`,
  `Papers.arxiv_2607_22478.hasWeakExtDerivOn_zero_of_le`: weak exterior derivative on differential
  $p$-forms, compatibility with weak Fréchet derivatives and locally Lipschitz forms, and $d^2 = 0$.
* `Papers.arxiv_2607_22478.AEEqForm`, `Papers.arxiv_2607_22478.WeakExtDerivAE`,
  `Papers.arxiv_2607_22478.weakDeRhamSubmodule`, `Papers.arxiv_2607_22478.weakExtDerivMap`,
  `Papers.arxiv_2607_22478.weakExtDerivLinear`, `Papers.arxiv_2607_22478.weakDeRhamComplex`:
  a.e.-equivalence classes of $p$-forms, the ambient Sobolev weak de Rham spaces
  $H\Lambda^p(\Omega)$, and the weak de Rham cochain complex.

## Source correspondence

Corresponds to Sections 2 and 3 (`\ref{sec:prelim}` and `\ref{sec:relu-complex}`) of
`arXiv:2607.22478`:
* Constant differential forms (`constForm`) and top-degree vanishing
  (`subsingleton_alternatingMap_of_lt`).
* Weak exterior derivative relation (`HasWeakExtDerivOn`, `WeakExtDerivAE`), weak-to-classical
  compatibility, and nilpotency $d^2 = 0$.
* Ambient weak de Rham cochain complex (`weakDeRhamSubmodule`, `weakExtDerivLinear`,
  `weakDeRhamComplex`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_22478

open CategoryTheory MeasureTheory TopologicalSpace
open scoped Distributions

/-! ### Section 1: Constant Differential Forms -/

section ConstantForms

theorem subsingleton_alternatingMap_of_lt {d p : ℕ} (h : d < p) :
    Subsingleton (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) := by
  have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) < Fintype.card (Fin p) := by
    simpa [finrank_euclideanSpace_fin] using h
  exact ⟨fun a b ↦ (a.eq_zero_of_finrank_lt hlt).trans (b.eq_zero_of_finrank_lt hlt).symm⟩

/-- Constant differential `p`-form `x ↦ α` on `ℝ^d`. -/
def constForm {d p : ℕ} (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ :=
  fun _ ↦ α

theorem constForm_def {d p : ℕ} (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    constForm α = fun _ ↦ α := (rfl)

@[simp, grind =]
theorem constForm_apply {d p : ℕ} (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    constForm α x = α := (rfl)

@[simp]
theorem extDeriv_constForm {d p : ℕ} (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    extDeriv (constForm α) = 0 := by
  ext x v
  simp [constForm_def, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]


end ConstantForms

/-! ### Section 2: Weak Exterior Derivative and the Weak de Rham Complex -/

section WeakDeRham

private theorem integrable_alternatizeUncurryFin_fderiv_smulRight {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    (hω : LocallyIntegrableOn ω Ω volume) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x))) volume := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  have hωK : IntegrableOn ω K volume := hω.integrableOn_compact_subset φ.tsupport_subset hK
  have hfd_cont : Continuous (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    φ.contDiff.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfd_cont.continuousOn
  have hbilin : IsBoundedBilinearMap ℝ (fun q : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) ↦ q.1.smulRight q.2) :=
    { add_left := fun ℓ₁ ℓ₂ α ↦ by ext x; simp [add_smul]
      smul_left := fun c ℓ α ↦ by ext x v; simp [mul_assoc]
      add_right := fun ℓ α₁ α₂ ↦ by ext x; simp [smul_add]
      smul_right := fun c ℓ α ↦ by ext x v; simp [mul_left_comm]
      bound := ⟨1, zero_lt_one, fun ℓ α ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_assoc, mul_comm ‖α‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ℓ.le_opNorm x) (norm_nonneg α)⟩ }
  have hcont_bilin : Continuous (fun q : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) ↦
      ContinuousAlternatingMap.alternatizeUncurryFin (q.1.smulRight q.2)) := by
    rw [show (fun q : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ×
        (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) ↦
        ContinuousAlternatingMap.alternatizeUncurryFin (q.1.smulRight q.2)) =
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin d)) ℝ) ∘
          fun q ↦ q.1.smulRight q.2 from
      funext fun q ↦ (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin d))
      ℝ).continuous.comp hbilin.continuous
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)))
      (volume.restrict K) :=
    hcont_bilin.comp_aestronglyMeasurable
      (hfd_cont.aestronglyMeasurable.prodMk hωK.aestronglyMeasurable)
  have hdom : IntegrableOn (fun x ↦ ((p : ℝ) + 1) * C * ‖ω x‖) K volume :=
    hωK.norm.const_mul _
  have hon : IntegrableOn (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x))) K volume := by
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
    refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
    have hsm : ‖(fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)‖ ≤
        C * ‖ω x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg _)) fun y ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_assoc, mul_comm ‖ω x‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ y).trans
          (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg y)))
        (norm_nonneg (ω x))
    calc
      ((p : ℝ) + 1) * ‖(fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)‖
          ≤ ((p : ℝ) + 1) * (C * ‖ω x‖) := mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = ((p : ℝ) + 1) * C * ‖ω x‖ := by ring
  refine (integrableOn_iff_integrable_of_support_subset (f := fun x ↦
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x))) ?_).mp hon
  intro x hx; by_contra hxK; apply hx
  dsimp only
  rw [fderiv_of_notMem_tsupport ℝ hxK]
  ext v; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Weak exterior derivative relation on an open set `Ω ⊆ ℝ^d`:
`η` is a weak exterior derivative of `ω` on `Ω` if both are locally integrable on `Ω` and satisfy
`∫ φ • η = -∫ dφ ∧ ω` for all scalar test functions `φ ∈ 𝓓(Ω, ℝ)`. -/
def HasWeakExtDerivOn {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)
    (η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) : Prop :=
  LocallyIntegrableOn ω Ω volume ∧
    LocallyIntegrableOn η Ω volume ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • η x =
        -∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x))

theorem hasWeakExtDerivOn_def {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)
    (η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    HasWeakExtDerivOn Ω ω η ↔
      LocallyIntegrableOn ω Ω volume ∧
        LocallyIntegrableOn η Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • η x =
            -∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
              ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)) :=
  Iff.rfl

theorem HasWeakExtDerivOn.locallyIntegrableOn_left {d p : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h : HasWeakExtDerivOn Ω ω η) : LocallyIntegrableOn ω Ω volume := h.1

theorem HasWeakExtDerivOn.locallyIntegrableOn_right {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h : HasWeakExtDerivOn Ω ω η) : LocallyIntegrableOn η Ω volume := h.2.1

theorem HasWeakExtDerivOn.integral_eq {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h : HasWeakExtDerivOn Ω ω η) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • η x =
      -∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)) :=
  h.2.2 φ

theorem HasWeakExtDerivOn.ae_eq {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η₁ η₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h₁ : HasWeakExtDerivOn Ω ω η₁) (h₂ : HasWeakExtDerivOn Ω ω η₂) :
    η₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] η₂ := by
  have hzero : ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) → (η₁ - η₂) x = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h₁.locallyIntegrableOn_right.sub h₂.locallyIntegrableOn_right) fun g hg hgc hgs ↦ ?_
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    have hi₁ : Integrable (fun x ↦ g x • η₁ x) volume :=
      φ.integrable_smul h₁.locallyIntegrableOn_right
    have hi₂ : Integrable (fun x ↦ g x • η₂ x) volume :=
      φ.integrable_smul h₂.locallyIntegrableOn_right
    have hsame : ∫ x, g x • η₁ x = ∫ x, g x • η₂ x :=
      (h₁.integral_eq φ).trans (h₂.integral_eq φ).symm
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi₁ hi₂, hsame, sub_self]
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  simpa [sub_eq_zero] using hx hxΩ

theorem HasWeakExtDerivOn.congr_ae {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η₁ η₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h : HasWeakExtDerivOn Ω ω₁ η₁)
    (hω : ω₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ω₂)
    (hη : η₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] η₂) :
    HasWeakExtDerivOn Ω ω₂ η₂ := by
  refine ⟨h.locallyIntegrableOn_left.congr hω, h.locallyIntegrableOn_right.congr hη, fun φ ↦ ?_⟩
  have hlhs : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • η₁ x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • η₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hη] with x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · rw [hx hxΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hxΩ (φ.tsupport_subset h'), zero_smul,
        zero_smul]
  have hrhs :
      ∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω₁ x)) =
      ∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω₂ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hω] with x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · rw [hx hxΩ]
    · rw [fderiv_of_notMem_tsupport ℝ fun h' ↦ hxΩ (φ.tsupport_subset h')]
      simp [ContinuousLinearMap.zero_smulRight]
  rw [← hlhs, ← hrhs, h.integral_eq φ]

private theorem locallyIntegrableOn_zero_fun {d q : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    LocallyIntegrableOn
      (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin q]→L[ℝ] ℝ) Ω volume :=
  (locallyIntegrableOn_zero (s := (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (μ := volume)).congr (ae_of_all _ fun x ↦ by simp)

theorem hasWeakExtDerivOn_zero {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HasWeakExtDerivOn Ω
      (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) 0 := by
  refine ⟨locallyIntegrableOn_zero_fun Ω, locallyIntegrableOn_zero_fun Ω, fun φ ↦ ?_⟩
  have hzero : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (0 :
        EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)) = 0 := fun x ↦ by
    ext v; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [Pi.zero_apply, smul_zero, integral_zero]
  simp_rw [hzero]; simp

theorem HasWeakExtDerivOn.add {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η₁ η₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h₁ : HasWeakExtDerivOn Ω ω₁ η₁) (h₂ : HasWeakExtDerivOn Ω ω₂ η₂) :
    HasWeakExtDerivOn Ω (ω₁ + ω₂) (η₁ + η₂) := by
  refine ⟨h₁.locallyIntegrableOn_left.add h₂.locallyIntegrableOn_left,
    h₁.locallyIntegrableOn_right.add h₂.locallyIntegrableOn_right, fun φ ↦ ?_⟩
  have hlhs : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • (η₁ + η₂) x =
      (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • η₁ x) +
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • η₂ x := by
    simp only [Pi.add_apply, smul_add]
    exact integral_add (φ.integrable_smul h₁.locallyIntegrableOn_right)
      (φ.integrable_smul h₂.locallyIntegrableOn_right)
  have hadd : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight ((ω₁ + ω₂) x)) =
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω₁ x)) +
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω₂ x)) := fun x ↦ by
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, smul_add,
      Finset.sum_add_distrib]
  have hrhs :
      ∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight ((ω₁ + ω₂) x)) =
      (∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω₁ x))) +
        ∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω₂ x)) := by
    simp_rw [hadd]
    exact integral_add
      (integrable_alternatizeUncurryFin_fderiv_smulRight h₁.locallyIntegrableOn_left φ)
      (integrable_alternatizeUncurryFin_fderiv_smulRight h₂.locallyIntegrableOn_left φ)
  rw [hlhs, hrhs, h₁.integral_eq φ, h₂.integral_eq φ, neg_add]

theorem HasWeakExtDerivOn.smul {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (c : ℝ) (h : HasWeakExtDerivOn Ω ω η) :
    HasWeakExtDerivOn Ω (c • ω) (c • η) := by
  refine ⟨h.locallyIntegrableOn_left.smul c, h.locallyIntegrableOn_right.smul c, fun φ ↦ ?_⟩
  have hsmul : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight ((c • ω) x)) =
      c • ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)) := fun x ↦ by
    ext v
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hsmul]
  simp only [Pi.smul_apply, smul_comm _ c]
  rw [integral_smul, integral_smul, h.integral_eq φ, smul_neg]

theorem HasWeakExtDerivOn.sub {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η₁ η₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h₁ : HasWeakExtDerivOn Ω ω₁ η₁) (h₂ : HasWeakExtDerivOn Ω ω₂ η₂) :
    HasWeakExtDerivOn Ω (ω₁ - ω₂) (η₁ - η₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ ω₂, ← neg_one_smul ℝ η₂]
  exact h₁.add (h₂.smul (-1))

theorem hasWeakExtDerivOn_finset_sum {d p : ℕ} {ι : Type*}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (s : Finset ι)
    {ω : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h : ∀ i ∈ s, HasWeakExtDerivOn Ω (ω i) (η i)) :
    HasWeakExtDerivOn Ω (fun x ↦ ∑ i ∈ s, ω i x) (fun x ↦ ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasWeakExtDerivOn_zero Ω
  | insert a s ha ih =>
    have hstep := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    rw [show (fun x ↦ ∑ i ∈ insert a s, ω i x) = ω a + fun x ↦ ∑ i ∈ s, ω i x from
        funext fun x ↦ Finset.sum_insert ha,
      show (fun x ↦ ∑ i ∈ insert a s, η i x) = η a + fun x ↦ ∑ i ∈ s, η i x from
        funext fun x ↦ Finset.sum_insert ha]
    exact hstep

theorem hasWeakExtDerivOn_const {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :
    HasWeakExtDerivOn Ω (constForm α) 0 := by
  have hconst : LocallyIntegrableOn (constForm α) Ω volume := by
    rw [constForm_def]
    exact (locallyIntegrable_const α).locallyIntegrableOn (Ω : Set (EuclideanSpace ℝ (Fin d)))
  refine ⟨hconst, locallyIntegrableOn_zero_fun Ω, fun φ ↦ ?_⟩
  rw [show (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
      (0 : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) x) = 0 by simp]
  symm
  rw [neg_eq_zero]
  ext v
  have hint := integrable_alternatizeUncurryFin_fderiv_smulRight hconst φ
  change (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ v)
    (∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (constForm α x))) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  have hpoint : ∀ x, ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ v
      (ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (constForm α x))) =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (v i) * α (i.removeNth v)) := by
    intro x
    simp only [ContinuousAlternatingMap.apply_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      constForm_apply, smul_eq_mul,
      ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv)]
  simp_rw [hpoint]
  have hint_i : ∀ i : Fin (p + 1),
      Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (v i)) volume := by
    intro i
    have hcoe : (⇑(LineDeriv.lineDerivOp (v i) φ : 𝓓(Ω, ℝ))) =
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (v i) :=
      funext fun x ↦ TestFunction.lineDerivOp_apply φ (v i) x
    rw [← hcoe]
    exact (LineDeriv.lineDerivOp (v i) φ).continuous.integrable_of_hasCompactSupport
      (LineDeriv.lineDerivOp (v i) φ).hasCompactSupport
  rw [integral_finsetSum _ fun i _ ↦ by
    simpa only [zsmul_eq_mul] using ((hint_i i).mul_const _).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [zsmul_eq_mul, integral_const_mul, integral_mul_const,
    TestFunction.integral_lineDeriv_eq_zero φ (v i), zero_mul, mul_zero]

theorem hasWeakExtDerivOn_of_hasWeakFDerivOn {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {U : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    (h : TauCeti.HasWeakFDerivOn volume Ω ω U) :
    HasWeakExtDerivOn Ω ω (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin (U x)) := by
  have hU : LocallyIntegrableOn
      (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin (U x)) Ω volume := by
    simpa [Function.comp_def, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply] using
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin d))
        ℝ).locallyIntegrableOn_comp h.locallyIntegrableOn_deriv
  refine ⟨h.locallyIntegrableOn, hU, fun φ ↦ ?_⟩
  ext w
  have hint_lhs : Integrable
      (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
        ContinuousAlternatingMap.alternatizeUncurryFin (U x)) volume :=
    φ.integrable_smul hU
  have hint_rhs : Integrable
      (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x))) volume :=
    integrable_alternatizeUncurryFin_fderiv_smulRight h.locallyIntegrableOn φ
  have hcomp_l :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ w).integral_comp_comm hint_lhs
  have hcomp_r :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ w).integral_comp_comm hint_rhs
  simp only [ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.neg_apply]
    at hcomp_l hcomp_r ⊢
  rw [← hcomp_l, ← hcomp_r]
  have hpt_l : ∀ x,
      ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
        ContinuousAlternatingMap.alternatizeUncurryFin (U x)) w =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x • U x (w i)) (i.removeNth w) := by
    intro x
    simp only [ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [zsmul_eq_mul, mul_left_comm]
  have hpt_r : ∀ x,
      (ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x))) w =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (w i) • ω x) (i.removeNth w) := by
    intro x
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv)]
  simp_rw [hpt_l, hpt_r]
  have hint_li : ∀ i : Fin (p + 1), Integrable
      (fun x ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x • U x (w i)) (i.removeNth w)) volume :=
    fun i ↦
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ
        (i.removeNth w)).integrable_comp
        (φ.integrable_smul (h.hasWeakLineDerivOn (w i)).locallyIntegrableOn_deriv)
  have hint_ri : ∀ i : Fin (p + 1), Integrable
      (fun x ↦ (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (w i) • ω x)
        (i.removeNth w)) volume :=
    fun i ↦
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ
        (i.removeNth w)).integrable_comp
        (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn φ (w i))
  rw [integral_finsetSum _ fun i _ ↦ by
      simpa only [zsmul_eq_mul] using (hint_li i).const_mul _,
    integral_finsetSum _ fun i _ ↦ by
      simpa only [zsmul_eq_mul] using (hint_ri i).const_mul _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [zsmul_eq_mul, integral_const_mul, ← mul_neg]
  congr 1
  have hw := (h.hasWeakLineDerivOn (w i)).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hl := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ
      (i.removeNth w)).integral_comp_comm
    (φ.integrable_smul (h.hasWeakLineDerivOn (w i)).locallyIntegrableOn_deriv)
  have hr := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ
      (i.removeNth w)).integral_comp_comm
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn φ (w i))
  simp only [ContinuousAlternatingMap.apply_apply] at hl hr
  have hw' : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • U x (w i) =
      -∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (w i) • ω x :=
    neg_eq_iff_eq_neg.mp hw.symm
  rw [hl, hr, hw', ContinuousAlternatingMap.neg_apply]

theorem hasWeakExtDerivOn_extDeriv_of_locallyLipschitzOn {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    (hω : LocallyLipschitzOn Ω ω) :
    HasWeakExtDerivOn Ω ω (extDeriv ω) :=
  hasWeakExtDerivOn_of_hasWeakFDerivOn hω.hasWeakFDerivOn_fderiv

theorem HasWeakExtDerivOn.hasWeakExtDerivOn_zero {d p : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    {η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h : HasWeakExtDerivOn Ω ω η) :
    HasWeakExtDerivOn Ω η 0 := by
  refine ⟨h.locallyIntegrableOn_right, locallyIntegrableOn_zero_fun Ω, fun φ ↦ ?_⟩
  rw [show (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
      (0 : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 2)]→L[ℝ] ℝ) x) = 0 by simp]
  symm
  rw [neg_eq_zero]
  ext v
  have hint := integrable_alternatizeUncurryFin_fderiv_smulRight h.locallyIntegrableOn_right φ
  change (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ v)
    (∫ x, ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (η x))) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  let ψ : Fin (p + 2) → 𝓓(Ω, ℝ) := fun i ↦ LineDeriv.lineDerivOp (v i) φ
  have hpt : ∀ x,
      ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ v
        (ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (η x))) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x • η x) (i.removeNth v)) := by
    intro x
    simp only [ContinuousAlternatingMap.apply_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, ψ,
      TestFunction.lineDerivOp_apply_eq_fderiv]
  simp_rw [hpt]
  have hint_i : ∀ i : Fin (p + 2),
      Integrable (fun x ↦ ((ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x • η x) (i.removeNth v))
        volume := fun i ↦
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (i.removeNth v)).integrable_comp
      ((ψ i).integrable_smul h.locallyIntegrableOn_right)
  rw [integral_finsetSum _ fun i _ ↦ by
    simpa only [zsmul_eq_mul] using (hint_i i).const_mul _]
  have hterm : ∀ i : Fin (p + 2),
      ∫ x, (-1 : ℤ) ^ (i : ℕ) • ((ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x • η x) (i.removeNth v) =
      -∫ x, (-1 : ℤ) ^ (i : ℕ) •
        (ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)))
            (i.removeNth v) := fun i ↦ by
    simp only [zsmul_eq_mul, integral_const_mul]
    have hl :=
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ
        (i.removeNth v)).integral_comp_comm
        ((ψ i).integrable_smul h.locallyIntegrableOn_right)
    have hr :=
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ
        (i.removeNth v)).integral_comp_comm
        (integrable_alternatizeUncurryFin_fderiv_smulRight h.locallyIntegrableOn_left (ψ i))
    simp only [ContinuousAlternatingMap.apply_apply] at hl hr
    rw [hl, h.integral_eq (ψ i), ContinuousAlternatingMap.neg_apply, hr, mul_neg]
  simp_rw [hterm]
  have hint_alt : ∀ i : Fin (p + 2),
      Integrable (fun x ↦ (-1 : ℤ) ^ (i : ℕ) •
        (ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)))
            (i.removeNth v)) volume := fun i ↦ by
    simpa only [zsmul_eq_mul, ContinuousAlternatingMap.apply_apply] using
      ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ
        (i.removeNth v)).integrable_comp
        (integrable_alternatizeUncurryFin_fderiv_smulRight h.locallyIntegrableOn_left
          (ψ i))).const_mul _
  rw [Finset.sum_neg_distrib, neg_eq_zero, ← integral_finsetSum _ fun i _ ↦ hint_alt i]
  have hsymm_sum : ∀ x,
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x)))
            (i.removeNth v)) = 0 := by
    intro x
    let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
        (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun u ↦
            (fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x u).smulRight (ω x)
          map_add' := fun u₁ u₂ ↦ by ext w; simp [add_smul]
          map_smul' := fun c u ↦ by ext w y; simp [mul_assoc] }
        (‖fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ * ‖ω x‖)
        fun u ↦ by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [ContinuousLinearMap.smulRight_apply, norm_smul]
          refine (mul_le_mul_of_nonneg_right
            ((ContinuousLinearMap.le_opNorm
              ((fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x) u) w).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg w)))
            (norm_nonneg (ω x))).trans_eq (by ring)
    have hsymm_fd : ∀ u w,
        fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x u w =
          fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x w u :=
      ((φ.contDiff.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq
    have hB_symm : ∀ u w, B u w = B w u := fun u w ↦ by
      ext y
      simp only [B, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, hsymm_fd u w]
    have hB_eq : ∀ u,
        fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y u) x =
          fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x u := fun u ↦ by
      have hd : DifferentiableAt ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x :=
        (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
      ext w
      rw [fderiv_clm_apply hd (differentiableAt_const u)]
      simp [hsymm_fd w u]
    have hvan := congrArg
      (fun α : EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 2)]→L[ℝ] ℝ ↦ α v)
      (ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
        hB_symm)
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at hvan
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hvan
    refine Eq.trans ?_ hvan
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hψ_fun : (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) =
        fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y (v i) :=
      funext fun y ↦ TestFunction.lineDerivOp_apply_eq_fderiv φ (v i) y
    have hB_vi : B (v i) =
        (fderiv ℝ (ψ i : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight (ω x) := by
      ext u w
      simp only [B, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.smulRight_apply, hψ_fun, hB_eq (v i)]
    simp [hB_vi]
  simp_rw [hsymm_sum, integral_zero]

theorem hasWeakExtDerivOn_zero_of_le {d p : ℕ} (hdp : d ≤ p) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ}
    (hω : LocallyIntegrableOn ω Ω volume) : HasWeakExtDerivOn Ω ω 0 := by
  have _ : Subsingleton (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) :=
    subsingleton_alternatingMap_of_lt (Nat.lt_succ_of_le hdp)
  exact ⟨hω, locallyIntegrableOn_zero_fun Ω, fun _ ↦ Subsingleton.elim _ _⟩

/-- Space of `volume.restrict Ω`-a.e. equivalence classes of differential `p`-forms on `Ω`. -/
abbrev AEEqForm (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :=
  AEEqFun (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) [⋀^Fin p]→L[ℝ] ℝ)
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Weak exterior derivative relation lifted to `AEEqForm` classes on `Ω`. -/
def WeakExtDerivAE {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : AEEqForm d Ω p) (v : AEEqForm d Ω (p + 1)) : Prop := HasWeakExtDerivOn Ω u v

theorem weakExtDerivAE_def {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : AEEqForm d Ω p) (v : AEEqForm d Ω (p + 1)) :
    WeakExtDerivAE Ω u v ↔ HasWeakExtDerivOn Ω u v := Iff.rfl

@[simp, grind =]
theorem weakExtDerivAE_iff {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : AEEqForm d Ω p) (v : AEEqForm d Ω (p + 1)) :
    WeakExtDerivAE Ω u v ↔ HasWeakExtDerivOn Ω u v := Iff.rfl

theorem weakExtDerivAE_unique {d p : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : AEEqForm d Ω p} {v₁ v₂ : AEEqForm d Ω (p + 1)}
    (h₁ : WeakExtDerivAE Ω u v₁) (h₂ : WeakExtDerivAE Ω u v₂) : v₁ = v₂ :=
  AEEqFun.ext ((weakExtDerivAE_iff Ω u v₁).mp h₁ |>.ae_eq ((weakExtDerivAE_iff Ω u v₂).mp h₂))

theorem weakExtDerivAE_zero {d p : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    WeakExtDerivAE Ω (0 : AEEqForm d Ω p) 0 :=
  (hasWeakExtDerivOn_zero Ω).congr_ae AEEqFun.coeFn_zero.symm AEEqFun.coeFn_zero.symm

theorem WeakExtDerivAE.add {d p : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : AEEqForm d Ω p} {v₁ v₂ : AEEqForm d Ω (p + 1)}
    (h₁ : WeakExtDerivAE Ω u₁ v₁) (h₂ : WeakExtDerivAE Ω u₂ v₂) :
    WeakExtDerivAE Ω (u₁ + u₂) (v₁ + v₂) :=
  ((weakExtDerivAE_iff Ω u₁ v₁).mp h₁ |>.add ((weakExtDerivAE_iff Ω u₂ v₂).mp h₂)).congr_ae
    (AEEqFun.coeFn_add _ _).symm (AEEqFun.coeFn_add _ _).symm

theorem WeakExtDerivAE.smul {d p : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : AEEqForm d Ω p} {v : AEEqForm d Ω (p + 1)}
    (c : ℝ) (h : WeakExtDerivAE Ω u v) :
    WeakExtDerivAE Ω (c • u) (c • v) :=
  ((weakExtDerivAE_iff Ω u v).mp h |>.smul c).congr_ae
    (AEEqFun.coeFn_smul _ _).symm (AEEqFun.coeFn_smul _ _).symm

theorem WeakExtDerivAE.sub {d p : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : AEEqForm d Ω p} {v₁ v₂ : AEEqForm d Ω (p + 1)}
    (h₁ : WeakExtDerivAE Ω u₁ v₁) (h₂ : WeakExtDerivAE Ω u₂ v₂) :
    WeakExtDerivAE Ω (u₁ - u₂) (v₁ - v₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ u₂, ← neg_one_smul ℝ v₂]
  exact h₁.add (h₂.smul (-1))

theorem WeakExtDerivAE.weakExtDerivAE_zero {d p : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : AEEqForm d Ω p} {v : AEEqForm d Ω (p + 1)} (h : WeakExtDerivAE Ω u v) :
    WeakExtDerivAE Ω v 0 :=
  ((weakExtDerivAE_iff Ω u v).mp h).hasWeakExtDerivOn_zero.congr_ae Filter.EventuallyEq.rfl
    AEEqFun.coeFn_zero.symm

/-- Ambient Sobolev/weak de Rham submodule `H Λ^p(Ω)` of `AEEqForm` classes admitting a weak
exterior derivative on `Ω`. -/
def weakDeRhamSubmodule {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :
    Submodule ℝ (AEEqForm d Ω p) where
  carrier := {u | ∃ v : AEEqForm d Ω (p + 1), WeakExtDerivAE Ω u v}
  zero_mem' := ⟨0, weakExtDerivAE_zero Ω⟩
  add_mem' := by rintro _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩; exact ⟨v₁ + v₂, hv₁.add hv₂⟩
  smul_mem' := by rintro c _ ⟨v, hv⟩; exact ⟨c • v, hv.smul c⟩

theorem weakDeRhamSubmodule_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :
    (weakDeRhamSubmodule Ω p : Set (AEEqForm d Ω p)) =
      {u | ∃ v : AEEqForm d Ω (p + 1), WeakExtDerivAE Ω u v} := (rfl)

@[simp, grind =]
theorem mem_weakDeRhamSubmodule_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℕ}
    {u : AEEqForm d Ω p} :
    u ∈ weakDeRhamSubmodule Ω p ↔ ∃ v : AEEqForm d Ω (p + 1), WeakExtDerivAE Ω u v := by
  rw [← SetLike.mem_coe, weakDeRhamSubmodule_def]; rfl

/-- Weak exterior derivative map `weakDeRhamSubmodule Ω p →ₗ[ℝ] AEEqForm d Ω (p + 1)`. -/
def weakExtDerivMap {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :
    weakDeRhamSubmodule Ω p →ₗ[ℝ] AEEqForm d Ω (p + 1) where
  toFun u := Classical.choose (mem_weakDeRhamSubmodule_iff.mp u.2)
  map_add' u₁ u₂ :=
    weakExtDerivAE_unique (Classical.choose_spec (mem_weakDeRhamSubmodule_iff.mp (u₁ + u₂).2))
      ((Classical.choose_spec (mem_weakDeRhamSubmodule_iff.mp u₁.2)).add
        (Classical.choose_spec (mem_weakDeRhamSubmodule_iff.mp u₂.2)))
  map_smul' c u :=
    weakExtDerivAE_unique (Classical.choose_spec (mem_weakDeRhamSubmodule_iff.mp (c • u).2))
      ((Classical.choose_spec (mem_weakDeRhamSubmodule_iff.mp u.2)).smul c)

theorem weakExtDerivMap_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ)
    (u : weakDeRhamSubmodule Ω p) :
    weakExtDerivMap Ω p u = Classical.choose (mem_weakDeRhamSubmodule_iff.mp u.2) := (rfl)

theorem weakExtDerivAE_weakExtDerivMap {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℕ}
    (u : weakDeRhamSubmodule Ω p) :
    WeakExtDerivAE Ω u.1 (weakExtDerivMap Ω p u) :=
  Classical.choose_spec (mem_weakDeRhamSubmodule_iff.mp u.2)

theorem weakExtDerivMap_eq_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℕ}
    (u : weakDeRhamSubmodule Ω p) (v : AEEqForm d Ω (p + 1)) :
    weakExtDerivMap Ω p u = v ↔ WeakExtDerivAE Ω u.1 v :=
  ⟨fun h ↦ h ▸ weakExtDerivAE_weakExtDerivMap u,
    fun h ↦ weakExtDerivAE_unique (weakExtDerivAE_weakExtDerivMap u) h⟩

theorem weakExtDerivMap_mem_weakDeRhamSubmodule {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : ℕ) (u : weakDeRhamSubmodule Ω p) :
    weakExtDerivMap Ω p u ∈ weakDeRhamSubmodule Ω (p + 1) :=
  ⟨0, (weakExtDerivAE_weakExtDerivMap u).weakExtDerivAE_zero⟩

/-- Weak exterior derivative operator `d^p : H Λ^p(Ω) →ₗ[ℝ] H Λ^(p + 1)(Ω)`. -/
def weakExtDerivLinear {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :
    weakDeRhamSubmodule Ω p →ₗ[ℝ] weakDeRhamSubmodule Ω (p + 1) :=
  (weakExtDerivMap Ω p).codRestrict (weakDeRhamSubmodule Ω (p + 1))
    (weakExtDerivMap_mem_weakDeRhamSubmodule Ω p)

theorem weakExtDerivLinear_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :
    weakExtDerivLinear Ω p =
      (weakExtDerivMap Ω p).codRestrict (weakDeRhamSubmodule Ω (p + 1))
        (weakExtDerivMap_mem_weakDeRhamSubmodule Ω p) := (rfl)

@[simp, grind =]
theorem coe_weakExtDerivLinear_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ)
    (u : weakDeRhamSubmodule Ω p) :
    (weakExtDerivLinear Ω p u : AEEqForm d Ω (p + 1)) = weakExtDerivMap Ω p u := (rfl)

theorem weakExtDerivLinear_comp_weakExtDerivLinear {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :
    (weakExtDerivLinear Ω (p + 1)).comp (weakExtDerivLinear Ω p) = 0 := by
  refine LinearMap.ext fun u ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    coe_weakExtDerivLinear_apply, weakExtDerivMap_eq_iff, coe_weakExtDerivLinear_apply]
  exact (weakExtDerivAE_weakExtDerivMap u).weakExtDerivAE_zero

/-- The ambient weak de Rham cochain complex `(H Λ^•(Ω), d^•)` in
`CochainComplex (ModuleCat ℝ) ℕ`. -/
@[expose] def weakDeRhamComplex {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun p ↦ ModuleCat.of ℝ (weakDeRhamSubmodule Ω p))
    (fun p ↦ ModuleCat.ofHom (weakExtDerivLinear Ω p))
    (fun p ↦ ModuleCat.hom_ext (weakExtDerivLinear_comp_weakExtDerivLinear Ω p))

theorem weakDeRhamComplex_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    weakDeRhamComplex Ω = CochainComplex.of
      (fun p ↦ ModuleCat.of ℝ (weakDeRhamSubmodule Ω p))
      (fun p ↦ ModuleCat.ofHom (weakExtDerivLinear Ω p))
      (fun p ↦ ModuleCat.hom_ext (weakExtDerivLinear_comp_weakExtDerivLinear Ω p)) := (rfl)

@[simp]
theorem weakDeRhamComplex_X {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :
    (weakDeRhamComplex Ω).X p = ModuleCat.of ℝ (weakDeRhamSubmodule Ω p) := (rfl)

@[simp]
theorem weakDeRhamComplex_d {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℕ) :
    (weakDeRhamComplex Ω).d p (p + 1) = ModuleCat.ofHom (weakExtDerivLinear Ω p) :=
  CochainComplex.of_d (fun p ↦ ModuleCat.of ℝ (weakDeRhamSubmodule Ω p))
    (fun p ↦ ModuleCat.ofHom (weakExtDerivLinear Ω p)) p

end WeakDeRham

end Papers.arxiv_2607_22478
