module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.EllipticParametrixSymbols
public import TauCeti.Analysis.Pseudodifferential.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition
import TauCeti.Analysis.Pseudodifferential.Symbol.Homogeneous

/-!
# Classical Elliptic Symbols and Explicit Right-Parametrix Terms

Classical order-$2$ pseudodifferential symbol `divSchrodClassical` associated with
$-\nabla\cdot(\gamma_{\mathrm{ext}}\nabla) + q_{\mathrm{ext}}$, ellipticity whenever
$\gamma_{\mathrm{ext}}$ is everywhere nonvanishing, and explicit closed-form formulas for the
first three right-parametrix terms (`j = 0, 1, 2`) together with Schrödinger ($\gamma_{\mathrm{ext}}
\equiv 1$) and conductivity ($q_{\mathrm{ext}} \equiv 0$) specializations in Lean with standard
axioms for Cătălin I. Cârstea, *"A note on several inverse problems with generally random
coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `divSchrodPrincipal`, `divSchrodOrder1`, `divSchrodOrder0`: homogeneous symbol components of
  degrees $2, 1, 0$ of $-\nabla\cdot(\gamma_{\mathrm{ext}}\nabla) + q_{\mathrm{ext}}$.
* `divSchrodClassical`, `coefficient_toSymbol_divSchrodClassical`,
  `term_divSchrodClassical_zero`, `term_divSchrodClassical_one`, `term_divSchrodClassical_two`,
  `term_divSchrodClassical_add_three`, `isElliptic_divSchrodClassical`: classical symbol packaging
  and ellipticity.
* `divSchrod_rightInverseTerms_zero`, `divSchrod_rightInverseTerms_one`,
  `divSchrod_rightInverseTerms_two`: explicit $r_0, r_1, r_2$ terms in terms of
  $a_{\mathrm{ext}} = \gamma_{\mathrm{ext}}^{-1}$ and $q_{\mathrm{ext}}$.
* `schrod_rightInverseTerms_zero`, `schrod_rightInverseTerms_one`,
  `schrod_rightInverseTerms_two`, `conductivity_rightInverseTerms_two`: Schrödinger and
  conductivity specializations.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: classical symbol representation
  of $-\Delta + q$ and $-\nabla\cdot(\gamma\nabla)$ and the explicit $r_{-2}, r_{-3}, r_{-4}$
  right-parametrix components.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory Set Topology
open TauCeti TauCeti.PDE
open scoped ContDiff Real RealInnerProductSpace

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Homogeneous Components and Classical Symbol for `-∇·(γ_ext ∇) + q_ext` -/

section ClassicalDivSchrod

private lemma contDiff_lineDeriv_eval {n : ℕ} {f : CoordinateSpace n → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin n) : ContDiff ℝ ∞ fun x ↦ lineDeriv ℝ f x (eVec j) := by
  have h : (fun x ↦ lineDeriv ℝ f x (eVec j)) = fun x ↦ fderiv ℝ f x (eVec j) :=
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [h]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_ofReal_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x ↦ (g x : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
  (Complex.ofRealCLM.contDiff.comp hg).smul contDiff_const

/-- Principal homogeneous symbol (`m = 2`) of `-∇·(γ_ext ∇) + q_ext`. -/
def divSchrodPrincipal {n : ℕ} (γ_ext : CoordinateSpace n → ℝ) (hγ : ContDiff ℝ ∞ γ_ext) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 2 :=
  HomogeneousSymbol.mk'
    (fun p ↦ ((γ_ext p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    ((contDiff_ofReal_smul_id
      ((hγ.comp contDiff_fst).mul (contDiff_snd.norm_sq ℝ))).contDiffOn)
    fun x ξ _ t ht ↦ by
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, Real.rpow_two, ← Complex.coe_smul,
        smul_smul]
      congr 1; simp only [Complex.ofReal_mul]; ring

@[simp]
theorem coefficient_divSchrodPrincipal_of_ne_zero {n : ℕ} (γ_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (divSchrodPrincipal γ_ext hγ).coefficient (x, ξ) =
      ((γ_ext x * ‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
  HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Order-`1` homogeneous symbol of `-∇·(γ_ext ∇) + q_ext`. -/
def divSchrodOrder1 {n : ℕ} (γ_ext : CoordinateSpace n → ℝ) (hγ : ContDiff ℝ ∞ γ_ext) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1 :=
  HomogeneousSymbol.mk'
    (fun p ↦ (-Complex.I * ∑ j : Fin n,
      ((lineDeriv ℝ γ_ext p.1 (eVec j) * ⟪p.2, eVec j⟫_ℝ : ℝ) : ℂ)) •
        ContinuousLinearMap.id ℂ ℂ)
    ((contDiff_const.mul (ContDiff.sum fun j _ ↦ Complex.ofRealCLM.contDiff.comp
      (((contDiff_lineDeriv_eval hγ j).comp contDiff_fst).mul
        (contDiff_snd.inner ℝ contDiff_const)))).smul contDiff_const).contDiffOn
    fun x ξ _ t ht ↦ by
      dsimp only
      simp only [Real.rpow_one, real_inner_smul_left, ← Complex.coe_smul, smul_smul]
      congr 1
      simp only [Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

@[simp]
theorem coefficient_divSchrodOrder1_of_ne_zero {n : ℕ} (γ_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (divSchrodOrder1 γ_ext hγ).coefficient (x, ξ) =
      (-Complex.I * ∑ j : Fin n,
        ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)) •
          ContinuousLinearMap.id ℂ ℂ :=
  HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Order-`0` homogeneous symbol of `-∇·(γ_ext ∇) + q_ext`. -/
def divSchrodOrder0 {n : ℕ} (q_ext : CoordinateSpace n → ℝ) (hq : ContDiff ℝ ∞ q_ext) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 0 :=
  HomogeneousSymbol.mk'
    (fun p ↦ ((q_ext p.1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (contDiff_ofReal_smul_id (hq.comp contDiff_fst)).contDiffOn
    fun x ξ _ t _ ↦ by simp

@[simp]
theorem coefficient_divSchrodOrder0_of_ne_zero {n : ℕ} (q_ext : CoordinateSpace n → ℝ)
    (hq : ContDiff ℝ ∞ q_ext) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (divSchrodOrder0 q_ext hq).coefficient (x, ξ) =
      ((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
  HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

private def divSchrodPolyClassical {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) : ClassicalSymbol n ℂ ℂ 2 :=
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  ClassicalSymbol.ofHomogeneous χ (divSchrodPrincipal γ_ext hγ) +
    ClassicalSymbol.inclusion 1 (by norm_num)
      (ClassicalSymbol.ofHomogeneous χ (divSchrodOrder1 γ_ext hγ)) +
    ClassicalSymbol.inclusion 2 (by norm_num)
      (ClassicalSymbol.ofHomogeneous χ (divSchrodOrder0 q_ext hq))

private lemma contDiff_divSchrodDiffSymbol {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) :
    ContDiff ℝ ∞ (divSchrodDiffSymbol γ_ext q_ext) := by
  have hfun : divSchrodDiffSymbol γ_ext q_ext = fun p ↦
      ((((γ_ext p.1 * ‖p.2‖ ^ 2 + q_ext p.1 : ℝ) : ℂ) -
        Complex.I * ∑ j : Fin n,
          ((lineDeriv ℝ γ_ext p.1 (eVec j) * ⟪p.2, eVec j⟫_ℝ : ℝ) : ℂ)) •
          ContinuousLinearMap.id ℂ ℂ) := by
    funext ⟨x, ξ⟩
    exact divSchrodDiffSymbol_apply γ_ext q_ext x ξ
  rw [hfun]
  have hre : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦
      γ_ext p.1 * ‖p.2‖ ^ 2 + q_ext p.1 :=
    ((hγ.comp contDiff_fst).mul (contDiff_snd.norm_sq ℝ)).add (hq.comp contDiff_fst)
  have him : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦
      Complex.I * ∑ j : Fin n, ((lineDeriv ℝ γ_ext p.1 (eVec j) * ⟪p.2, eVec j⟫_ℝ : ℝ) : ℂ) :=
    contDiff_const.mul (ContDiff.sum fun j _ ↦ Complex.ofRealCLM.contDiff.comp
      (((contDiff_lineDeriv_eval hγ j).comp contDiff_fst).mul
        (contDiff_snd.inner ℝ contDiff_const)))
  exact ((Complex.ofRealCLM.contDiff.comp hre).sub him).smul contDiff_const

private lemma divSchrodRemainder_eq_zero {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (x ξ : CoordinateSpace n) (hξ : 2 ≤ ‖ξ‖) :
    divSchrodDiffSymbol γ_ext q_ext (x, ξ) -
      (divSchrodPolyClassical γ_ext q_ext hγ hq).toSymbol.coefficient (x, ξ) = 0 := by
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hχ : (default : FrequencyCutoff (CoordinateSpace n)) ξ = 1 :=
    FrequencyCutoff.apply_eq_one_of_two_le_norm _ hξ
  simp only [divSchrodPolyClassical, ClassicalSymbol.toSymbol_add,
    ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_ofHomogeneous,
    Symbol.coefficient_add, Symbol.coefficient_inclusion, Pi.add_apply,
    HomogeneousSymbol.coefficient_cutoffSymbol, hχ, one_smul,
    coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hξ_ne,
    coefficient_divSchrodOrder1_of_ne_zero γ_ext hγ x hξ_ne,
    coefficient_divSchrodOrder0_of_ne_zero q_ext hq x hξ_ne, divSchrodDiffSymbol_apply]
  rw [← add_smul, ← add_smul, sub_eq_zero]
  congr 1; simp only [Complex.ofReal_add]; ring

private def divSchrodRemainderSymbol {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) : Symbol n ℂ ℂ 2 :=
  Symbol.ofBoundedFrequencySupport
    (fun p ↦ divSchrodDiffSymbol γ_ext q_ext p -
      (divSchrodPolyClassical γ_ext q_ext hγ hq).toSymbol.coefficient p)
    ((contDiff_divSchrodDiffSymbol γ_ext q_ext hγ hq).sub
      (divSchrodPolyClassical γ_ext q_ext hγ hq).toSymbol.contDiff_coefficient)
    2 (fun x ξ hξ ↦ divSchrodRemainder_eq_zero γ_ext q_ext hγ hq x ξ hξ)

private lemma isSmoothing_divSchrodRemainderSymbol {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) :
    (divSchrodRemainderSymbol γ_ext q_ext hγ hq).IsSmoothing :=
  Symbol.isSmoothing_ofBoundedFrequencySupport _ _ _ _

/-- Order-`2` `ClassicalSymbol` representing `-∇·(γ_ext ∇) + q_ext`. -/
def divSchrodClassical {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) : ClassicalSymbol n ℂ ℂ 2 :=
  divSchrodPolyClassical γ_ext q_ext hγ hq +
    ClassicalSymbol.ofIsSmoothing (divSchrodRemainderSymbol γ_ext q_ext hγ hq)
      (isSmoothing_divSchrodRemainderSymbol γ_ext q_ext hγ hq)

@[simp]
theorem coefficient_toSymbol_divSchrodClassical {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) :
    (divSchrodClassical γ_ext q_ext hγ hq).toSymbol.coefficient =
      divSchrodDiffSymbol γ_ext q_ext := by
  funext p
  simp only [divSchrodClassical, ClassicalSymbol.toSymbol_add,
    ClassicalSymbol.toSymbol_ofIsSmoothing, Symbol.coefficient_add, Pi.add_apply,
    divSchrodRemainderSymbol, Symbol.coefficient_ofBoundedFrequencySupport, add_sub_cancel]

private lemma term_zero_ofHomogeneous {n : ℕ} {m : ℝ}
    (χ : FrequencyCutoff (CoordinateSpace n))
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ m) :
    (ClassicalSymbol.ofHomogeneous χ a).term 0 = a.castDegree (by simp) := by
  have h := ClassicalSymbol.principal_ofHomogeneous (χ := χ) a
  rw [ClassicalSymbol.principal_def] at h
  have h' := congrArg (HomogeneousSymbol.castDegree (by simp : m = m - (0 : ℕ))) h
  simpa [HomogeneousSymbol.castDegree_castDegree] using h'

@[simp]
theorem term_divSchrodClassical_zero {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) :
    (divSchrodClassical γ_ext q_ext hγ hq).term 0 =
      (divSchrodPrincipal γ_ext hγ).castDegree (by simp) := by
  rw [divSchrodClassical, ClassicalSymbol.term_add, ClassicalSymbol.term_ofIsSmoothing, add_zero,
    divSchrodPolyClassical, ClassicalSymbol.term_add, ClassicalSymbol.term_add,
    ClassicalSymbol.term_inclusion, ClassicalSymbol.term_inclusion]
  simp only [show ¬(1 : ℕ) ≤ 0 by omega, show ¬(2 : ℕ) ≤ 0 by omega, ↓reduceDIte, add_zero]
  exact term_zero_ofHomogeneous _ _

@[simp]
theorem principal_divSchrodClassical {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) :
    (divSchrodClassical γ_ext q_ext hγ hq).principal = divSchrodPrincipal γ_ext hγ := by
  rw [ClassicalSymbol.principal_def, term_divSchrodClassical_zero,
    HomogeneousSymbol.castDegree_castDegree, HomogeneousSymbol.castDegree_rfl]

@[simp]
theorem term_divSchrodClassical_one {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) :
    (divSchrodClassical γ_ext q_ext hγ hq).term 1 =
      (divSchrodOrder1 γ_ext hγ).castDegree (by norm_num) := by
  have t0 : (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
      (divSchrodPrincipal γ_ext hγ)).term 1 = 0 :=
    ClassicalSymbol.term_ofHomogeneous_succ _ _ 0
  have t1 : (ClassicalSymbol.inclusion (m := 2) 1 (by norm_num)
      (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder1 γ_ext hγ))).term 1 =
      (divSchrodOrder1 γ_ext hγ).castDegree (by norm_num) := by
    have h := ClassicalSymbol.term_inclusion_add (m := (2 : ℝ)) (k := 1) (hk := by norm_num)
      (b := ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder1 γ_ext hγ)) 0
    rw [term_zero_ofHomogeneous, HomogeneousSymbol.castDegree_castDegree] at h
    exact h
  have t2 : (ClassicalSymbol.inclusion (m := 2) 2 (by norm_num)
      (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder0 q_ext hq))).term 1 = 0 :=
    ClassicalSymbol.term_inclusion_of_lt (m := (2 : ℝ)) (k := 2) (by norm_num) _ (by norm_num)
  rw [divSchrodClassical, ClassicalSymbol.term_add, ClassicalSymbol.term_ofIsSmoothing, add_zero,
    divSchrodPolyClassical, ClassicalSymbol.term_add, ClassicalSymbol.term_add, t0, t1, t2,
    zero_add, add_zero]

@[simp]
theorem term_divSchrodClassical_two {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) :
    (divSchrodClassical γ_ext q_ext hγ hq).term 2 =
      (divSchrodOrder0 q_ext hq).castDegree (by norm_num) := by
  have t0 : (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
      (divSchrodPrincipal γ_ext hγ)).term 2 = 0 :=
    ClassicalSymbol.term_ofHomogeneous_succ _ _ 1
  have t1 : (ClassicalSymbol.inclusion (m := 2) 1 (by norm_num)
      (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder1 γ_ext hγ))).term 2 = 0 := by
    have h := ClassicalSymbol.term_inclusion_add (m := (2 : ℝ)) (k := 1) (hk := by norm_num)
      (b := ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder1 γ_ext hγ)) 1
    rw [ClassicalSymbol.term_ofHomogeneous_succ, HomogeneousSymbol.castDegree_zero] at h
    exact h
  have t2 : (ClassicalSymbol.inclusion (m := 2) 2 (by norm_num)
      (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder0 q_ext hq))).term 2 =
      (divSchrodOrder0 q_ext hq).castDegree (by norm_num) := by
    have h := ClassicalSymbol.term_inclusion_add (m := (2 : ℝ)) (k := 2) (hk := by norm_num)
      (b := ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder0 q_ext hq)) 0
    rw [term_zero_ofHomogeneous, HomogeneousSymbol.castDegree_castDegree] at h
    exact h
  rw [divSchrodClassical, ClassicalSymbol.term_add, ClassicalSymbol.term_ofIsSmoothing, add_zero,
    divSchrodPolyClassical, ClassicalSymbol.term_add, ClassicalSymbol.term_add, t0, t1, t2,
    zero_add, zero_add]

@[simp]
theorem term_divSchrodClassical_add_three {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (k : ℕ) :
    (divSchrodClassical γ_ext q_ext hγ hq).term (k + 3) = 0 := by
  have t0 : (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
      (divSchrodPrincipal γ_ext hγ)).term (k + 3) = 0 := by
    rw [show k + 3 = (k + 2) + 1 by omega, ClassicalSymbol.term_ofHomogeneous_succ]
  have t1 : (ClassicalSymbol.inclusion (m := 2) 1 (by norm_num)
      (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder1 γ_ext hγ))).term (k + 3) = 0 := by
    have h := ClassicalSymbol.term_inclusion_add (m := (2 : ℝ)) (k := 1) (hk := by norm_num)
      (b := ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder1 γ_ext hγ)) ((k + 1) + 1)
    rw [ClassicalSymbol.term_ofHomogeneous_succ, HomogeneousSymbol.castDegree_zero] at h
    rwa [show 1 + ((k + 1) + 1) = k + 3 by omega] at h
  have t2 : (ClassicalSymbol.inclusion (m := 2) 2 (by norm_num)
      (ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder0 q_ext hq))).term (k + 3) = 0 := by
    have h := ClassicalSymbol.term_inclusion_add (m := (2 : ℝ)) (k := 2) (hk := by norm_num)
      (b := ClassicalSymbol.ofHomogeneous (default : FrequencyCutoff _)
        (divSchrodOrder0 q_ext hq)) (k + 1)
    rw [ClassicalSymbol.term_ofHomogeneous_succ, HomogeneousSymbol.castDegree_zero] at h
    rwa [show 2 + (k + 1) = k + 3 by omega] at h
  rw [divSchrodClassical, ClassicalSymbol.term_add, ClassicalSymbol.term_ofIsSmoothing, add_zero,
    divSchrodPolyClassical, ClassicalSymbol.term_add, ClassicalSymbol.term_add, t0, t1, t2,
    add_zero, add_zero]

/-- The principal symbol of `divSchrodClassical γ_ext q_ext hγ hq` is elliptic whenever
`γ_ext x ≠ 0` everywhere. -/
theorem isElliptic_principal_divSchrodClassical {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0) :
    (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic := by
  rw [HomogeneousSymbol.isElliptic_iff]
  intro x ξ hξ
  rw [principal_divSchrodClassical, coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hξ,
    ContinuousLinearMap.isInvertible_smul_iff]
  · exact ⟨ContinuousLinearEquiv.refl ℂ ℂ, rfl⟩
  · exact Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (hγ_ne x) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)))

/-- `divSchrodClassical γ_ext q_ext hγ hq` is elliptic whenever `γ_ext x ≠ 0` everywhere. -/
theorem isElliptic_divSchrodClassical {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0) :
    (divSchrodClassical γ_ext q_ext hγ hq).IsElliptic :=
  ClassicalSymbol.isElliptic_def.mpr
    (isElliptic_principal_divSchrodClassical γ_ext q_ext hγ hq hγ_ne)

end ClassicalDivSchrod

/-! ### 2. Explicit Right-Parametrix Homogeneous Terms (`j = 0, 1, 2`) -/

section ParametrixTerms

private lemma coordinateDeriv_real_smul_id {n : ℕ} (f : CoordinateSpace n → ℝ) (j : Fin n)
    (x : CoordinateSpace n) :
    coordinateDeriv [j] (fun y ↦ (f y : ℂ) • ContinuousLinearMap.id ℂ ℂ) x =
      (coordinateDeriv (A := ℝ) [j] f x : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  let L : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    ContinuousLinearMap.smulRight Complex.ofRealCLM (ContinuousLinearMap.id ℂ ℂ)
  have hcomp : (fun y ↦ (f y : ℂ) • ContinuousLinearMap.id ℂ ℂ) = fun y ↦ L (f y) := by
    funext y; simp [L, ContinuousLinearMap.smulRight_apply]
  by_cases hf : DifferentiableAt ℝ f x
  · have h : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
      L.hasFDerivAt.comp x hf.hasFDerivAt
    rw [hcomp, coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil,
      h.fderiv]
    simp [L, ContinuousLinearMap.smulRight_apply]
  · rw [hcomp, coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil,
      fderiv_zero_of_not_differentiableAt hf]
    have hnd : ¬DifferentiableAt ℝ (fun y ↦ L (f y)) x := fun hL ↦ by
      let ev : (ℂ →L[ℂ] ℂ) →L[ℝ] ℝ :=
        Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)
      have hev : (fun y ↦ ev (L (f y))) = f := by
        funext y; simp [ev, L, ContinuousLinearMap.smulRight_apply]
      exact hf (hev ▸ (ev.differentiableAt.comp x hL))
    rw [fderiv_zero_of_not_differentiableAt hnd]
    simp

private lemma coordinateDeriv_complex_smul_id {n : ℕ} (f : CoordinateSpace n → ℂ)
    {x : CoordinateSpace n} (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    coordinateDeriv [j] (fun y ↦ f y • ContinuousLinearMap.id ℂ ℂ) x =
      coordinateDeriv [j] f x • ContinuousLinearMap.id ℂ ℂ := by
  let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℂ ℂ)
  have h : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  change coordinateDeriv [j] (fun y ↦ L (f y)) x = _
  rw [coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil,
    h.fderiv]
  simp [L]

private lemma coordinateDeriv_ofReal_complex {n : ℕ} (f : CoordinateSpace n → ℝ)
    {x : CoordinateSpace n} (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    coordinateDeriv [j] (fun y ↦ (f y : ℂ)) x = (coordinateDeriv (A := ℝ) [j] f x : ℂ) := by
  have h : HasFDerivAt (fun y ↦ Complex.ofRealCLM (f y))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change coordinateDeriv [j] (fun y ↦ Complex.ofRealCLM (f y)) x = _
  rw [coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil,
    h.fderiv]
  simp

private lemma coordinateDeriv_const_mul_real {n : ℕ} (c : ℝ) (f : CoordinateSpace n → ℝ)
    (j : Fin n) (x : CoordinateSpace n) :
    coordinateDeriv [j] (fun y ↦ c * f y) x = c * coordinateDeriv [j] f x := by
  change coordinateDeriv [j] (c • f) x = _
  rw [coordinateDeriv_const_smul]; rfl

private lemma coordinateDeriv_mul_const_real {n : ℕ} (f : CoordinateSpace n → ℝ) (c : ℝ)
    (j : Fin n) (x : CoordinateSpace n) :
    coordinateDeriv [j] (fun y ↦ f y * c) x = coordinateDeriv [j] f x * c := by
  simp_rw [mul_comm (f _) c]
  rw [coordinateDeriv_const_mul_real c f j x, mul_comm]

private lemma coordinateDeriv_norm_sq {n : ℕ} (ξ : CoordinateSpace n) (j : Fin n) :
    coordinateDeriv [j] (fun η : CoordinateSpace n ↦ ‖η‖ ^ 2) ξ = 2 * ⟪ξ, eVec j⟫_ℝ := by
  have h0 : HasFDerivAt (fun y : CoordinateSpace n ↦ ⟪y, y⟫_ℝ)
      ((fderivInnerCLM ℝ (ξ, ξ)).comp
        ((ContinuousLinearMap.id ℝ (CoordinateSpace n)).prod
          (ContinuousLinearMap.id ℝ (CoordinateSpace n)))) ξ :=
    (hasFDerivAt_id ξ).inner ℝ (hasFDerivAt_id ξ)
  have h : HasFDerivAt (fun y : CoordinateSpace n ↦ ⟪y, y⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ ξ) ξ := by
    convert h0 using 1
    ext v
    simp [real_inner_comm v ξ, two_mul]
  have hnorm : (fun η : CoordinateSpace n ↦ ‖η‖ ^ 2) = fun η ↦ ⟪η, η⟫_ℝ :=
    funext fun η ↦ (real_inner_self_eq_norm_sq η).symm
  rw [hnorm, coordinateDeriv_cons, coordinateDeriv_nil, h.fderiv]
  simp

private lemma coordinateDeriv_inner_left_const {n : ℕ} (v ξ : CoordinateSpace n) (j : Fin n) :
    coordinateDeriv [j] (fun η : CoordinateSpace n ↦ ⟪η, v⟫_ℝ) ξ = ⟪eVec j, v⟫_ℝ := by
  have h : HasFDerivAt (fun η ↦ ⟪η, v⟫_ℝ) (innerSL ℝ v) ξ := by
    simpa [real_inner_comm] using (innerSL ℝ v).hasFDerivAt
  rw [coordinateDeriv_cons, coordinateDeriv_nil, h.fderiv]
  simp [real_inner_comm]

private lemma coordinateDeriv_single_eq_lineDeriv {n : ℕ} (f : CoordinateSpace n → ℝ)
    {x : CoordinateSpace n} (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    coordinateDeriv [j] f x = lineDeriv ℝ f x (eVec j) := by
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hf.lineDeriv_eq_fderiv]

private lemma sum_inner_mul_inner_iteratedFDeriv {n : ℕ} {f : CoordinateSpace n → ℝ}
    (hf : ContDiff ℝ ∞ f) (x ξ : CoordinateSpace n) :
    ∑ i : Fin n, ∑ j : Fin n,
        ⟪ξ, eVec i⟫_ℝ * ⟪ξ, eVec j⟫_ℝ * coordinateDeriv [i, j] f x =
      iteratedFDeriv ℝ 2 f x ![ξ, ξ] := by
  have hcd : ∀ i j : Fin n, coordinateDeriv [i, j] f x =
      fderiv ℝ (fderiv ℝ f) x (eVec i) (eVec j) := fun i j ↦ by
    rw [coordinateDeriv_eq_iteratedFDeriv [i, j] (hf.of_le (by simp)) x]
    simp only [List.length_cons, List.length_nil]
    rw [iteratedFDeriv_two_apply]
    simp
  simp_rw [hcd]
  have hbas : ξ = ∑ i : Fin n, ⟪ξ, eVec i⟫_ℝ • eVec i := by
    have h0 := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' ξ).symm
    simp only [EuclideanSpace.basisFun_apply] at h0
    simpa only [real_inner_comm (eVec _)] using h0
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_rhs => rw [hbas]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hf2 : ContDiffAt ℝ (2 : WithTop ℕ∞) f x := hf.contDiffAt.of_le (by simp)
  have hsym := (hf2.isSymmSndFDerivAt (by simp) (x := x)).eq
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsym (eVec i) (eVec j), mul_assoc]

private lemma laplacian_eq_sum_coordinateDeriv_self {n : ℕ} {f : CoordinateSpace n → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : CoordinateSpace n) :
    Δ f x = ∑ j : Fin n, coordinateDeriv [j, j] f x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hfd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : coordinateDeriv [j] f = fun y ↦ fderiv ℝ f y (eVec j) :=
    funext fun y ↦ by rw [coordinateDeriv_cons, coordinateDeriv_nil]
  simp only [EuclideanSpace.basisFun_apply]
  rw [coordinateDeriv_cons, h1]

private lemma inner_eVec_eVec' {n : ℕ} (i j : Fin n) :
    ⟪eVec i, eVec j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

private lemma lineDeriv_inv_eq {n : ℕ} {γ_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0) (x : CoordinateSpace n) (j : Fin n) :
    lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) =
      -((γ_ext x) ^ 2)⁻¹ * lineDeriv ℝ γ_ext x (eVec j) := by
  have hd : DifferentiableAt ℝ γ_ext x := hγ.differentiable (by simp) x
  have hinv := (hasFDerivAt_inv (hγ_ne x)).comp x hd.hasFDerivAt
  change lineDeriv ℝ ((fun y : ℝ ↦ y⁻¹) ∘ γ_ext) x (eVec j) = _
  rw [hinv.differentiableAt.lineDeriv_eq_fderiv, hinv.fderiv, hd.lineDeriv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

private lemma lineDeriv_eq_inv_deriv {n : ℕ} {γ_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0) (x : CoordinateSpace n) (j : Fin n) :
    lineDeriv ℝ γ_ext x (eVec j) =
      -((γ_ext x) ^ 2) * lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) := by
  rw [lineDeriv_inv_eq hγ hγ_ne x j]
  have hne := hγ_ne x
  field_simp

private lemma sharpTerm_zero_apply_ne_zero {n : ℕ} {d₁ d₂ : ℝ}
    (b : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d₁)
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d₂)
    (x ξ : CoordinateSpace n) :
    (HomogeneousSymbol.sharpTerm 0 b a).coefficient (x, ξ) =
      b.coefficient (x, ξ) ∘L a.coefficient (x, ξ) :=
  HomogeneousSymbol.coefficient_sharpTerm_zero b a (x, ξ)

private lemma sharpTerm_one_apply_ne_zero {n : ℕ} {d₁ d₂ : ℝ}
    (b : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d₁)
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d₂)
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (HomogeneousSymbol.sharpTerm 1 b a).coefficient (x, ξ) =
      (-Complex.I) • ∑ j : Fin n,
        (coordinateDeriv [j] (fun η ↦ b.coefficient (x, η)) ξ).comp
          (coordinateDeriv [j] (fun y ↦ a.coefficient (y, ξ)) x) := by
  rw [HomogeneousSymbol.coefficient_sharpTerm _ _ 1 hξ]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun w ↦ ?_
  have hw : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
  rw [hw]
  rfl

private lemma sharpTerm_two_apply_ne_zero {n : ℕ} {d₁ d₂ : ℝ}
    (b : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d₁)
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d₂)
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (HomogeneousSymbol.sharpTerm 2 b a).coefficient (x, ξ) =
      (-(1 / 2 : ℂ)) • ∑ i : Fin n, ∑ j : Fin n,
        (coordinateDeriv [i, j] (fun η ↦ b.coefficient (x, η)) ξ).comp
          (coordinateDeriv [i, j] (fun y ↦ a.coefficient (y, ξ)) x) := by
  rw [HomogeneousSymbol.coefficient_sharpTerm _ _ 2 hξ]
  have hc : (-Complex.I) ^ 2 / (Nat.factorial 2 : ℂ) = -(1 / 2 : ℂ) := by
    norm_num [Complex.I_sq]
  rw [hc]
  congr 1
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    ⟨fun w ↦ (w 0, w 1), fun p ↦ ![p.1, p.2],
      fun w ↦ by ext k; fin_cases k <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun w ↦ ?_
  have hw : List.ofFn w = [w 0, w 1] := by simp [List.ofFn_succ]
  rw [hw]; rfl

private lemma divSchrod_rightInverseTerms_zero_coeff {n : ℕ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 0).coefficient (x, ξ) =
      (((γ_ext x)⁻¹ * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [ClassicalSymbol.coefficient_rightInverseTerms_zero, principal_divSchrodClassical,
    coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hξ, ContinuousLinearMap.inverse_smul,
    ContinuousLinearMap.inverse_id, ← Complex.ofReal_inv, mul_inv,
    ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_neg (norm_nonneg ξ)]
  rfl

/-- Explicit `j = 0` right-parametrix term `r_0(x, ξ) = γ_ext(x)⁻¹ |ξ|⁻²` for
`divSchrodClassical`. -/
theorem divSchrod_rightInverseTerms_zero {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 0).coefficient (x, ξ) 1 =
      (((γ_ext x)⁻¹ * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  rw [divSchrod_rightInverseTerms_zero_coeff hγ hq hp x hξ]
  simp

private lemma coordDeriv_x_divSchrod_r0 {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (j : Fin n) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    coordinateDeriv [j]
        (fun y ↦ ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 0).coefficient
          (y, ξ)) x =
      ((lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ ℂ := by
  have hev : (fun y ↦ ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 0).coefficient
      (y, ξ)) = fun y ↦ (((γ_ext y)⁻¹ * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ ℂ :=
    funext fun y ↦ divSchrod_rightInverseTerms_zero_coeff hγ hq hp y hξ
  have ha : ContDiff ℝ ∞ fun y ↦ (γ_ext y)⁻¹ := hγ.inv hγ_ne
  rw [hev, coordinateDeriv_real_smul_id, coordinateDeriv_mul_const_real,
    coordinateDeriv_single_eq_lineDeriv _ (ha.differentiable (by simp) x)]

private lemma coordDeriv2_x_divSchrod_r0 {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (i j : Fin n) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    coordinateDeriv [i, j]
        (fun y ↦ ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 0).coefficient
          (y, ξ)) x =
      ((coordinateDeriv [i, j] (fun y ↦ (γ_ext y)⁻¹) x * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ ℂ := by
  have ha : ContDiff ℝ ∞ fun y ↦ (γ_ext y)⁻¹ := hγ.inv hγ_ne
  have hev : (fun y ↦ coordinateDeriv [j]
      (fun z ↦ ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 0).coefficient
        (z, ξ)) y) =
      fun y ↦ ((coordinateDeriv (A := ℝ) [j] (fun z ↦ (γ_ext z)⁻¹) y *
          ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ ℂ := by
    funext y
    rw [coordDeriv_x_divSchrod_r0 hγ hq hγ_ne hp j y hξ,
      coordinateDeriv_single_eq_lineDeriv _ (ha.differentiable (by simp) y)]
  change coordinateDeriv ([i] ++ [j]) _ x = _
  rw [coordinateDeriv_append]
  change coordinateDeriv [i] (fun y ↦ coordinateDeriv [j] _ y) x = _
  rw [hev, coordinateDeriv_real_smul_id, coordinateDeriv_mul_const_real,
    ← coordinateDeriv_append [i] [j]]
  rfl

private lemma coordDeriv_xi_divSchrod_term0 {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (j : Fin n)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    coordinateDeriv [j]
        (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 0).coefficient (x, η)) ξ =
      ((2 * γ_ext x * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  have hev : (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 0).coefficient (x, η)) =ᶠ[𝓝 ξ]
      fun η ↦ ((γ_ext x * ‖η‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
    rw [term_divSchrodClassical_zero, HomogeneousSymbol.coefficient_castDegree,
      coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hη]
  rw [(hev.coordinateDeriv [j]).eq_of_nhds, coordinateDeriv_real_smul_id,
    coordinateDeriv_const_mul_real, coordinateDeriv_norm_sq ξ j]
  congr 1; push_cast; ring

private lemma coordDeriv2_xi_divSchrod_term0 {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (i j : Fin n)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    coordinateDeriv [i, j]
        (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 0).coefficient (x, η)) ξ =
      (if i = j then ((2 * γ_ext x : ℝ) : ℂ) else 0) • ContinuousLinearMap.id ℂ ℂ := by
  have hev : (fun η ↦ coordinateDeriv [j]
      (fun ζ ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 0).coefficient (x, ζ)) η) =ᶠ[𝓝 ξ]
      fun η ↦ ((2 * γ_ext x * ⟪η, eVec j⟫_ℝ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
    exact coordDeriv_xi_divSchrod_term0 hγ hq j x hη
  change coordinateDeriv ([i] ++ [j])
    (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 0).coefficient (x, η)) ξ = _
  rw [coordinateDeriv_append]
  change coordinateDeriv [i] (fun η ↦ coordinateDeriv [j]
    (fun ζ ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 0).coefficient (x, ζ)) η) ξ = _
  rw [(hev.coordinateDeriv [i]).eq_of_nhds, coordinateDeriv_real_smul_id,
    coordinateDeriv_const_mul_real, coordinateDeriv_inner_left_const (eVec j) ξ i,
    inner_eVec_eVec']
  split_ifs with hij <;> simp

private lemma coordDeriv_xi_divSchrod_term1 {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (j : Fin n)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    coordinateDeriv [j]
        (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 1).coefficient (x, η)) ξ =
      (-Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) •
        ContinuousLinearMap.id ℂ ℂ := by
  let f : CoordinateSpace n → ℂ := fun η ↦
    -Complex.I * ∑ l : Fin n, ((lineDeriv ℝ γ_ext x (eVec l) * ⟪η, eVec l⟫_ℝ : ℝ) : ℂ)
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_const.mul (ContDiff.sum fun l _ ↦ Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)))
  have hev : (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 1).coefficient (x, η)) =ᶠ[𝓝 ξ]
      fun η ↦ f η • ContinuousLinearMap.id ℂ ℂ := by
    filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
    rw [term_divSchrodClassical_one, HomogeneousSymbol.coefficient_castDegree,
      coefficient_divSchrodOrder1_of_ne_zero γ_ext hγ x hη]
  change coordinateDeriv [j] _ ξ = _
  rw [(hev.coordinateDeriv [j]).eq_of_nhds,
    coordinateDeriv_complex_smul_id f (hf_cd.differentiable (by simp) ξ) j]
  congr 1
  have hfn : f = ∑ l : Fin n,
      (fun η : CoordinateSpace n ↦
        (-Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ)) * (⟪η, eVec l⟫_ℝ : ℂ)) := by
    ext η; simp [f, Finset.mul_sum, mul_assoc]
  rw [hfn, coordinateDeriv_sum, Finset.sum_apply]
  · have hterm : ∀ l : Fin n,
        coordinateDeriv [j] (fun η : CoordinateSpace n ↦
          (-Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ)) * (⟪η, eVec l⟫_ℝ : ℂ)) ξ =
        if j = l then -Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ) else 0 := fun l ↦ by
      have hsm := coordinateDeriv_const_smul [j] (fun η : CoordinateSpace n ↦ (⟪η, eVec l⟫_ℝ : ℂ))
        (-Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ))
      change coordinateDeriv [j]
          (((-Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ)) •
            fun η : CoordinateSpace n ↦ (⟪η, eVec l⟫_ℝ : ℂ))) ξ = _
      have hinner_cd : ContDiff ℝ ∞ fun η : CoordinateSpace n ↦ ⟪η, eVec l⟫_ℝ :=
        contDiff_id.inner ℝ contDiff_const
      rw [hsm, Pi.smul_apply, smul_eq_mul,
        coordinateDeriv_ofReal_complex (fun η : CoordinateSpace n ↦ ⟪η, eVec l⟫_ℝ)
          (hinner_cd.differentiable (by simp) ξ),
        coordinateDeriv_inner_left_const (eVec l) ξ j, inner_eVec_eVec']
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
    simp
  · intro l _
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_id.inner ℝ contDiff_const))).of_le le_top

private lemma divSchrod_rightInverseTerms_one_coeff {n : ℕ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (hγ_ne : ∀ x, γ_ext x ≠ 0) (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 1).coefficient (x, ξ) =
      (Complex.I *
        ∑ j : Fin n, ((lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
          ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
  let p := divSchrodClassical γ_ext q_ext hγ hq
  rw [ClassicalSymbol.coefficient_rightInverseTerms_succ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.zero_le, le_refl, ↓reduceIte]
  rw [sharpTerm_one_apply_ne_zero _ _ hξ, sharpTerm_zero_apply_ne_zero]
  rw [term_divSchrodClassical_one, HomogeneousSymbol.coefficient_castDegree,
    coefficient_divSchrodOrder1_of_ne_zero γ_ext hγ x hξ,
    divSchrod_rightInverseTerms_zero_coeff hγ hq hp x hξ]
  have h1 : (∑ j : Fin n,
      (coordinateDeriv [j] (fun η ↦ (p.term 0).coefficient (x, η)) ξ).comp
        (coordinateDeriv [j] (fun y ↦ (p.rightInverseTerms hp 0).coefficient (y, ξ)) x)) =
      (∑ j : Fin n, ((2 * γ_ext x * ⟪ξ, eVec j⟫_ℝ *
        lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) •
        ContinuousLinearMap.id ℂ ℂ := by
    have ht : ∀ j : Fin n,
        (coordinateDeriv [j] (fun η ↦ (p.term 0).coefficient (x, η)) ξ).comp
          (coordinateDeriv [j] (fun y ↦ (p.rightInverseTerms hp 0).coefficient (y, ξ)) x) =
        ((2 * γ_ext x * ⟪ξ, eVec j⟫_ℝ *
          lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ ℂ := fun j ↦ by
      rw [coordDeriv_xi_divSchrod_term0 hγ hq j x hξ,
        coordDeriv_x_divSchrod_r0 hγ hq hγ_ne hp j x hξ, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
        ← Complex.ofReal_mul]
      congr 2; ring
    rw [Finset.sum_congr rfl fun j _ ↦ ht j, ← Finset.sum_smul]
  rw [h1, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul, smul_smul,
    ← add_smul, principal_divSchrodClassical,
    coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hξ, ContinuousLinearMap.inverse_smul,
    ContinuousLinearMap.inverse_id, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul, ← neg_smul]
  congr 1
  have hinv : (‖ξ‖ ^ (-2 : ℝ)) * (‖ξ‖ ^ (-2 : ℝ)) = ‖ξ‖ ^ (-4 : ℝ) := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hξ)]; norm_num
  have hderiv : ∀ j : Fin n, lineDeriv ℝ γ_ext x (eVec j) =
      -((γ_ext x) ^ 2) * lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) :=
    fun j ↦ lineDeriv_eq_inv_deriv hγ hγ_ne x j
  have hne := hγ_ne x
  have hnorm_inv : ((γ_ext x * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ =
      (γ_ext x : ℂ)⁻¹ * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, mul_inv, ← Real.rpow_natCast ‖ξ‖ 2,
      ← Real.rpow_neg (norm_nonneg ξ), Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_inv]
  let S : ℂ := ∑ j : Fin n,
    ((lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)
  have hSum1 : (∑ j : Fin n, ((2 * γ_ext x * ⟪ξ, eVec j⟫_ℝ *
      lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) =
      (2 * (γ_ext x : ℂ) * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) * S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hSum2 : (∑ j : Fin n, ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)) =
      (-((γ_ext x : ℂ) ^ 2)) * S := by
    simp only [S, hderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hmul : (((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) =
      ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hinv]
  have hRHS : (Complex.I * ∑ j : Fin n,
      ((lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
        ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) =
      Complex.I * S * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
    simp only [S, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hnorm_inv, hSum1, hSum2, hRHS]
  have hgc : (γ_ext x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  push_cast
  calc -((γ_ext x : ℂ)⁻¹ * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) *
        (-Complex.I * (2 * (γ_ext x : ℂ) * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * S) +
          -Complex.I * (-((γ_ext x : ℂ) ^ 2) * S) *
            ((γ_ext x : ℂ)⁻¹ * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ))))
      = Complex.I * S * (((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) *
          (2 * ((γ_ext x : ℂ)⁻¹ * (γ_ext x : ℂ)) -
            (γ_ext x : ℂ)⁻¹ * (γ_ext x : ℂ) ^ 2 * (γ_ext x : ℂ)⁻¹) := by ring
    _ = Complex.I * S * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
        rw [hmul]; field_simp [hgc]; ring

/-- Explicit `j = 1` right-parametrix term `r_1(x, ξ) = i (∇(γ_ext⁻¹) · ξ) |ξ|⁻⁴` for
`divSchrodClassical`. -/
theorem divSchrod_rightInverseTerms_one {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 1).coefficient (x, ξ) 1 =
      Complex.I *
        ∑ j : Fin n, ((lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
          ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
  rw [divSchrod_rightInverseTerms_one_coeff hγ hq hγ_ne hp x hξ]
  simp

private lemma coordDeriv_x_divSchrod_r1 {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (j : Fin n) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    coordinateDeriv [j]
        (fun y ↦ ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 1).coefficient
          (y, ξ)) x =
      (Complex.I *
        ∑ l : Fin n, ((coordinateDeriv [j, l] (fun y ↦ (γ_ext y)⁻¹) x * ⟪ξ, eVec l⟫_ℝ : ℝ) : ℂ) *
          ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
  let a_ext : CoordinateSpace n → ℝ := fun y ↦ (γ_ext y)⁻¹
  have ha : ContDiff ℝ ∞ a_ext := hγ.inv hγ_ne
  let g : CoordinateSpace n → ℂ := fun y ↦
    Complex.I * ∑ l : Fin n, ((lineDeriv ℝ a_ext y (eVec l) * ⟪ξ, eVec l⟫_ℝ : ℝ) : ℂ) *
      ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_const.mul (ContDiff.sum fun l _ ↦ (Complex.ofRealCLM.contDiff.comp
      ((contDiff_lineDeriv_eval ha l).mul contDiff_const)).mul contDiff_const)
  have hev : (fun y ↦ ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 1).coefficient
      (y, ξ)) = fun y ↦ g y • ContinuousLinearMap.id ℂ ℂ :=
    funext fun y ↦ divSchrod_rightInverseTerms_one_coeff hγ hq hγ_ne hp y hξ
  rw [hev, coordinateDeriv_complex_smul_id g (hg_cd.differentiable (by simp) x) j]
  congr 1
  have hg_eq : g = ∑ l : Fin n, fun y ↦
      (Complex.I * (⟪ξ, eVec l⟫_ℝ : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) *
        ((coordinateDeriv (A := ℝ) [l] a_ext y : ℝ) : ℂ) := by
    ext y
    simp only [g, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coordinateDeriv_single_eq_lineDeriv _ (ha.differentiable (by simp) y)]
    push_cast; ring
  rw [hg_eq, coordinateDeriv_sum, Finset.sum_apply, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsm := coordinateDeriv_const_smul [j]
      (fun y : CoordinateSpace n ↦ ((coordinateDeriv (A := ℝ) [l] a_ext y : ℝ) : ℂ))
      (Complex.I * (⟪ξ, eVec l⟫_ℝ : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ))
    change coordinateDeriv [j]
        (((Complex.I * (⟪ξ, eVec l⟫_ℝ : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
          fun y ↦ ((coordinateDeriv (A := ℝ) [l] a_ext y : ℝ) : ℂ))) x = _
    rw [hsm, Pi.smul_apply, smul_eq_mul,
      coordinateDeriv_ofReal_complex _ ((ha.coordinateDeriv [l]).differentiable (by simp) x),
      ← coordinateDeriv_append [j] [l]]
    dsimp only [a_ext]; rw [List.singleton_append]; push_cast; ring
  · intro l _
    exact ((contDiff_const : ContDiff ℝ ∞ fun _ ↦
        Complex.I * (⟪ξ, eVec l⟫_ℝ : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)).mul
      (Complex.ofRealCLM.contDiff.comp (ha.coordinateDeriv [l]))).of_le (by simp)

private lemma divSchrod_rightInverseTerms_two_coeff {n : ℕ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (hγ_ne : ∀ x, γ_ext x ≠ 0) (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 2).coefficient (x, ξ) =
      ((((-(q_ext x * (γ_ext x)⁻¹ ^ 2) + Δ (fun y ↦ (γ_ext y)⁻¹) x -
          γ_ext x * ∑ j : Fin n, coordinateDeriv [j] (fun y ↦ (γ_ext y)⁻¹) x ^ 2) *
            ‖ξ‖ ^ (-4 : ℝ) +
        (-2 * iteratedFDeriv ℝ 2 (fun y ↦ (γ_ext y)⁻¹) x ![ξ, ξ] +
          γ_ext x * (∑ j : Fin n,
            coordinateDeriv [j] (fun y ↦ (γ_ext y)⁻¹) x * ⟪ξ, eVec j⟫_ℝ) ^ 2) *
            ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
  let p := divSchrodClassical γ_ext q_ext hγ hq
  let a_ext : CoordinateSpace n → ℝ := fun y ↦ (γ_ext y)⁻¹
  have ha : ContDiff ℝ ∞ a_ext := hγ.inv hγ_ne
  rw [ClassicalSymbol.coefficient_rightInverseTerms_succ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
  rw [sharpTerm_two_apply_ne_zero _ _ hξ, sharpTerm_one_apply_ne_zero _ _ hξ,
    sharpTerm_zero_apply_ne_zero, sharpTerm_one_apply_ne_zero _ _ hξ, sharpTerm_zero_apply_ne_zero]
  -- Term A: sharpTerm 2 (p.term 0) (r 0)
  have hA : (-(1 / 2 : ℂ)) • ∑ i : Fin n, ∑ j : Fin n,
      (coordinateDeriv [i, j] (fun η ↦ (p.term 0).coefficient (x, η)) ξ).comp
        (coordinateDeriv [i, j] (fun y ↦ (p.rightInverseTerms hp 0).coefficient (y, ξ)) x) =
      ((-(γ_ext x * Δ a_ext x * ‖ξ‖ ^ (-2 : ℝ)) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    have hij : ∀ i j : Fin n,
        (coordinateDeriv [i, j] (fun η ↦ (p.term 0).coefficient (x, η)) ξ).comp
          (coordinateDeriv [i, j] (fun y ↦ (p.rightInverseTerms hp 0).coefficient (y, ξ)) x) =
        (if i = j then
          ((2 * γ_ext x * coordinateDeriv [j, j] a_ext x * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) else 0) •
          ContinuousLinearMap.id ℂ ℂ := fun i j ↦ by
      rw [coordDeriv2_xi_divSchrod_term0 hγ hq i j x hξ,
        coordDeriv2_x_divSchrod_r0 hγ hq hγ_ne hp i j x hξ]
      split_ifs with heq
      · subst heq
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_id, smul_smul, ← Complex.ofReal_mul]
        congr 2; dsimp only [a_ext]; ring
      · simp
    simp only [hij, ← Finset.sum_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      smul_smul]
    congr 1
    rw [← Complex.ofReal_sum]
    have hre : ∑ i : Fin n, 2 * γ_ext x * coordinateDeriv [i, i] a_ext x * ‖ξ‖ ^ (-2 : ℝ) =
        2 * (γ_ext x * Δ a_ext x * ‖ξ‖ ^ (-2 : ℝ)) := by
      rw [laplacian_eq_sum_coordinateDeriv_self ha x, Finset.mul_sum, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hre]; push_cast; ring
  -- Term B: sharpTerm 1 (p.term 1) (r 0)
  have hB : (-Complex.I) • ∑ j : Fin n,
      (coordinateDeriv [j] (fun η ↦ (p.term 1).coefficient (x, η)) ξ).comp
        (coordinateDeriv [j] (fun y ↦ (p.rightInverseTerms hp 0).coefficient (y, ξ)) x) =
      ((γ_ext x ^ 2 * (∑ j : Fin n, coordinateDeriv [j] a_ext x ^ 2) *
        ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    have hj : ∀ j : Fin n,
        (coordinateDeriv [j] (fun η ↦ (p.term 1).coefficient (x, η)) ξ).comp
          (coordinateDeriv [j] (fun y ↦ (p.rightInverseTerms hp 0).coefficient (y, ξ)) x) =
        (Complex.I * ((γ_ext x ^ 2 * coordinateDeriv [j] a_ext x ^ 2 *
          ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ := fun j ↦ by
      rw [coordDeriv_xi_divSchrod_term1 hγ hq j x hξ,
        coordDeriv_x_divSchrod_r0 hγ hq hγ_ne hp j x hξ, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
        lineDeriv_eq_inv_deriv hγ hγ_ne x j,
        coordinateDeriv_single_eq_lineDeriv _ (ha.differentiable (by simp) x)]
      congr 1; push_cast; ring
    simp_rw [hj, ← Finset.sum_smul, smul_smul, ← Finset.mul_sum]
    congr 1
    rw [← Complex.ofReal_sum]
    have hre : ∑ j : Fin n, γ_ext x ^ 2 * coordinateDeriv [j] a_ext x ^ 2 * ‖ξ‖ ^ (-2 : ℝ) =
        γ_ext x ^ 2 * (∑ j : Fin n, coordinateDeriv [j] a_ext x ^ 2) * ‖ξ‖ ^ (-2 : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hre]
    have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    calc (-Complex.I) * (Complex.I *
            ((γ_ext x ^ 2 * (∑ j : Fin n, coordinateDeriv [j] a_ext x ^ 2) *
              ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ))
        = ((-Complex.I) * Complex.I) *
            ((γ_ext x ^ 2 * (∑ j : Fin n, coordinateDeriv [j] a_ext x ^ 2) *
              ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by ring
      _ = ((γ_ext x ^ 2 * (∑ j : Fin n, coordinateDeriv [j] a_ext x ^ 2) *
            ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by rw [hI, one_mul]
  -- Term C: sharpTerm 0 (p.term 2) (r 0)
  have hC : ((p.term 2).coefficient (x, ξ)).comp ((p.rightInverseTerms hp 0).coefficient (x, ξ)) =
      ((q_ext x * a_ext x * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    rw [term_divSchrodClassical_two, HomogeneousSymbol.coefficient_castDegree,
      coefficient_divSchrodOrder0_of_ne_zero q_ext hq x hξ,
      divSchrod_rightInverseTerms_zero_coeff hγ hq hp x hξ, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul, ← Complex.ofReal_mul]
    congr 2; dsimp [a_ext]; ring
  -- Term D: sharpTerm 1 (p.term 0) (r 1)
  have hD : (-Complex.I) • ∑ j : Fin n,
      (coordinateDeriv [j] (fun η ↦ (p.term 0).coefficient (x, η)) ξ).comp
        (coordinateDeriv [j] (fun y ↦ (p.rightInverseTerms hp 1).coefficient (y, ξ)) x) =
      ((2 * γ_ext x * iteratedFDeriv ℝ 2 a_ext x ![ξ, ξ] * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ ℂ := by
    have hj : ∀ j : Fin n,
        (coordinateDeriv [j] (fun η ↦ (p.term 0).coefficient (x, η)) ξ).comp
          (coordinateDeriv [j] (fun y ↦ (p.rightInverseTerms hp 1).coefficient (y, ξ)) x) =
        (Complex.I * ((2 * γ_ext x * (∑ l : Fin n,
          ⟪ξ, eVec j⟫_ℝ * ⟪ξ, eVec l⟫_ℝ * coordinateDeriv [j, l] a_ext x) *
          ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ := fun j ↦ by
      rw [coordDeriv_xi_divSchrod_term0 hγ hq j x hξ,
        coordDeriv_x_divSchrod_r1 hγ hq hγ_ne hp j x hξ, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
      congr 1
      rw [← mul_assoc _ Complex.I, mul_comm _ Complex.I, mul_assoc Complex.I]
      congr 1
      rw [Finset.mul_sum]
      simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [a_ext]; ring
    simp_rw [hj, ← Finset.sum_smul, smul_smul, ← Finset.mul_sum]
    congr 1
    rw [← Complex.ofReal_sum]
    have hre : ∑ j : Fin n, 2 * γ_ext x * (∑ l : Fin n,
          ⟪ξ, eVec j⟫_ℝ * ⟪ξ, eVec l⟫_ℝ * coordinateDeriv [j, l] a_ext x) * ‖ξ‖ ^ (-4 : ℝ) =
        2 * γ_ext x * iteratedFDeriv ℝ 2 a_ext x ![ξ, ξ] * ‖ξ‖ ^ (-4 : ℝ) := by
      rw [← sum_inner_mul_inner_iteratedFDeriv ha x ξ, Finset.mul_sum, Finset.sum_mul]
    rw [hre]
    have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    calc (-Complex.I) * (Complex.I *
            ((2 * γ_ext x * iteratedFDeriv ℝ 2 a_ext x ![ξ, ξ] * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ))
        = ((-Complex.I) * Complex.I) *
            ((2 * γ_ext x * iteratedFDeriv ℝ 2 a_ext x ![ξ, ξ] * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
          ring
      _ = ((2 * γ_ext x * iteratedFDeriv ℝ 2 a_ext x ![ξ, ξ] * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
          rw [hI, one_mul]
  -- Term E: sharpTerm 0 (p.term 1) (r 1)
  have hE : ((p.term 1).coefficient (x, ξ)).comp ((p.rightInverseTerms hp 1).coefficient (x, ξ)) =
      ((-((γ_ext x) ^ 2 * (∑ j : Fin n, coordinateDeriv [j] a_ext x * ⟪ξ, eVec j⟫_ℝ) ^ 2 *
        ‖ξ‖ ^ (-4 : ℝ)) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    rw [term_divSchrodClassical_one, HomogeneousSymbol.coefficient_castDegree,
      coefficient_divSchrodOrder1_of_ne_zero γ_ext hγ x hξ,
      divSchrod_rightInverseTerms_one_coeff hγ hq hγ_ne hp x hξ, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
    congr 1
    have hderiv : ∀ j : Fin n, lineDeriv ℝ γ_ext x (eVec j) =
        -((γ_ext x) ^ 2) * coordinateDeriv [j] a_ext x := fun j ↦ by
      rw [lineDeriv_eq_inv_deriv hγ hγ_ne x j,
        coordinateDeriv_single_eq_lineDeriv _ (ha.differentiable (by simp) x)]
    have hld : ∀ j : Fin n, lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) =
        coordinateDeriv (A := ℝ) [j] a_ext x := fun j ↦
      (coordinateDeriv_single_eq_lineDeriv a_ext (ha.differentiable (by simp) x) j).symm
    simp only [hderiv, hld, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    have hS1 : (∑ j : Fin n, -((γ_ext x : ℂ) ^ 2) *
          ((coordinateDeriv (A := ℝ) [j] a_ext x : ℝ) : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ)) =
        -((γ_ext x : ℂ) ^ 2) * ∑ j : Fin n,
          (((coordinateDeriv (A := ℝ) [j] a_ext x : ℝ) : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hS2 : (∑ j : Fin n, ((coordinateDeriv (A := ℝ) [j] a_ext x : ℝ) : ℂ) *
          (⟪ξ, eVec j⟫_ℝ : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) =
        (∑ j : Fin n, ((coordinateDeriv (A := ℝ) [j] a_ext x : ℝ) : ℂ) *
          (⟪ξ, eVec j⟫_ℝ : ℂ)) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
    rw [hS1, hS2]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (-Complex.I) * (-((γ_ext x : ℂ) ^ 2) * ∑ j : Fin n,
          ((coordinateDeriv (A := ℝ) [j] a_ext x : ℝ) : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ)) *
          (Complex.I * ((∑ j : Fin n,
            ((coordinateDeriv (A := ℝ) [j] a_ext x : ℝ) : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ)) *
            ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)))
        = (Complex.I * Complex.I) * ((γ_ext x : ℂ) ^ 2 * (∑ j : Fin n,
            ((coordinateDeriv (A := ℝ) [j] a_ext x : ℝ) : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ)) ^ 2 *
            ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) := by ring
      _ = -((γ_ext x : ℂ) ^ 2 * (∑ j : Fin n,
            ((coordinateDeriv (A := ℝ) [j] a_ext x : ℝ) : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ)) ^ 2 *
            ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) := by rw [hII]; ring
    push_cast; ring
  -- Combine A, B, C, D, E and multiply by -(p_2)^{-1}
  rw [hA, hB, hC, hD, hE, add_zero, ← add_smul, ← add_smul, ← add_smul, ← add_smul,
    principal_divSchrodClassical, coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hξ,
    ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    smul_smul, ← neg_smul]
  congr 1
  rw [← Complex.ofReal_inv, mul_inv, ← Real.rpow_natCast ‖ξ‖ 2,
    ← Real.rpow_neg (norm_nonneg ξ), Nat.cast_ofNat]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  have hr24 : ‖ξ‖ ^ (-2 : ℝ) * ‖ξ‖ ^ (-2 : ℝ) = ‖ξ‖ ^ (-4 : ℝ) := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hξ)]; norm_num
  have hr26 : ‖ξ‖ ^ (-2 : ℝ) * ‖ξ‖ ^ (-4 : ℝ) = ‖ξ‖ ^ (-6 : ℝ) := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hξ)]; norm_num
  have hne := hγ_ne x
  have hreal : -((γ_ext x)⁻¹ * ‖ξ‖ ^ (-2 : ℝ) * (-(γ_ext x * Δ a_ext x * ‖ξ‖ ^ (-2 : ℝ)) +
        γ_ext x ^ 2 * (∑ j : Fin n, coordinateDeriv [j] a_ext x ^ 2) * ‖ξ‖ ^ (-2 : ℝ) +
        q_ext x * (γ_ext x)⁻¹ * ‖ξ‖ ^ (-2 : ℝ) +
        (2 * γ_ext x * iteratedFDeriv ℝ 2 a_ext x ![ξ, ξ] * ‖ξ‖ ^ (-4 : ℝ) +
        (-(γ_ext x ^ 2 * (∑ j : Fin n, coordinateDeriv [j] a_ext x * ⟪ξ, eVec j⟫_ℝ) ^ 2 *
          ‖ξ‖ ^ (-4 : ℝ)))))) =
      (-(q_ext x * (γ_ext x)⁻¹ ^ 2) + Δ a_ext x -
          γ_ext x * ∑ j : Fin n, coordinateDeriv [j] a_ext x ^ 2) *
            (‖ξ‖ ^ (-2 : ℝ) * ‖ξ‖ ^ (-2 : ℝ)) +
        (-2 * iteratedFDeriv ℝ 2 a_ext x ![ξ, ξ] +
          γ_ext x * (∑ j : Fin n, coordinateDeriv [j] a_ext x * ⟪ξ, eVec j⟫_ℝ) ^ 2) *
            (‖ξ‖ ^ (-2 : ℝ) * ‖ξ‖ ^ (-4 : ℝ)) := by
    field_simp [hne]
    ring
  dsimp only [a_ext] at hreal ⊢
  rw [hreal, hr24, hr26]

/-- Explicit `j = 2` right-parametrix term `r_2(x, ξ)` for `divSchrodClassical`. -/
theorem divSchrod_rightInverseTerms_two {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp 2).coefficient (x, ξ) 1 =
      (((-(q_ext x * (γ_ext x)⁻¹ ^ 2) + Δ (fun y ↦ (γ_ext y)⁻¹) x -
          γ_ext x * ∑ j : Fin n, coordinateDeriv [j] (fun y ↦ (γ_ext y)⁻¹) x ^ 2) *
            ‖ξ‖ ^ (-4 : ℝ) +
        (-2 * iteratedFDeriv ℝ 2 (fun y ↦ (γ_ext y)⁻¹) x ![ξ, ξ] +
          γ_ext x * (∑ j : Fin n,
            coordinateDeriv [j] (fun y ↦ (γ_ext y)⁻¹) x * ⟪ξ, eVec j⟫_ℝ) ^ 2) *
            ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) := by
  rw [divSchrod_rightInverseTerms_two_coeff hγ hq hγ_ne hp x hξ]
  simp

/-- Schrödinger specialization (`γ_ext ≡ 1`): `r_0(x, ξ) = |ξ|⁻²`. -/
theorem schrod_rightInverseTerms_zero {n : ℕ} {q_ext : CoordinateSpace n → ℝ}
    (hq : ContDiff ℝ ∞ q_ext)
    (hp : (divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).rightInverseTerms hp 0).coefficient
        (x, ξ) 1 =
      ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  simpa using divSchrod_rightInverseTerms_zero contDiff_const hq hp x hξ

/-- Schrödinger specialization (`γ_ext ≡ 1`): `r_1(x, ξ) = 0`. -/
theorem schrod_rightInverseTerms_one {n : ℕ} {q_ext : CoordinateSpace n → ℝ}
    (hq : ContDiff ℝ ∞ q_ext)
    (hp : (divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).rightInverseTerms hp 1).coefficient
        (x, ξ) 1 = 0 := by
  rw [divSchrod_rightInverseTerms_one contDiff_const hq (fun _ ↦ one_ne_zero) hp x hξ]
  have h0 : ∀ j : Fin n, lineDeriv ℝ (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x (eVec j) = 0 :=
    fun j ↦ by simp [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
  simp [h0]

/-- Schrödinger specialization (`γ_ext ≡ 1`): `r_2(x, ξ) = -q_ext(x) |ξ|⁻⁴`. -/
theorem schrod_rightInverseTerms_two {n : ℕ} {q_ext : CoordinateSpace n → ℝ}
    (hq : ContDiff ℝ ∞ q_ext)
    (hp : (divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).rightInverseTerms hp 2).coefficient
        (x, ξ) 1 =
      ((-q_ext x * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
  rw [divSchrod_rightInverseTerms_two contDiff_const hq (fun _ ↦ one_ne_zero) hp x hξ]
  have h1 : (fun _ : CoordinateSpace n ↦ (1 : ℝ)⁻¹) = fun _ ↦ (1 : ℝ) := by funext; simp
  have hcd : ∀ j : Fin n, coordinateDeriv [j] (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x = 0 :=
    fun j ↦ by simp [coordinateDeriv_const (1 : ℝ) (by simp : ([j] : List (Fin n)) ≠ [])]
  have hcd2 : ∀ j : Fin n,
      coordinateDeriv [j, j] (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x = 0 := fun j ↦ by
    simp [coordinateDeriv_const (1 : ℝ) (by simp : ([j, j] : List (Fin n)) ≠ [])]
  have hlap : Δ (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x = 0 := by
    rw [laplacian_eq_sum_coordinateDeriv_self contDiff_const x]
    simp [hcd2]
  have hf2 : iteratedFDeriv ℝ 2 (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x ![ξ, ξ] = 0 := by
    rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp
  rw [h1]
  simp [hcd, hlap, hf2]

/-- Conductivity specialization (`q_ext ≡ 0`): explicit order `-4` term `r_2(x, ξ)` in terms of
`a_ext = γ_ext⁻¹`. -/
theorem conductivity_rightInverseTerms_two {n : ℕ} {γ_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hp : (divSchrodClassical γ_ext (fun _ ↦ 0) hγ contDiff_const).principal.IsElliptic)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((divSchrodClassical γ_ext (fun _ ↦ 0) hγ contDiff_const).rightInverseTerms hp 2).coefficient
        (x, ξ) 1 =
      ((((Δ (fun y ↦ (γ_ext y)⁻¹) x -
          γ_ext x * ∑ j : Fin n,
            lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) ^ 2) * ‖ξ‖ ^ (-4 : ℝ) +
        (-2 * iteratedFDeriv ℝ 2 (fun y ↦ (γ_ext y)⁻¹) x ![ξ, ξ] +
          γ_ext x * (∑ j : Fin n,
            lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2) *
            ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) := by
  have ha : ContDiff ℝ ∞ fun y ↦ (γ_ext y)⁻¹ := hγ.inv hγ_ne
  rw [divSchrod_rightInverseTerms_two hγ contDiff_const hγ_ne hp x hξ]
  have hcd : ∀ j : Fin n,
      coordinateDeriv [j] (fun y ↦ (γ_ext y)⁻¹) x =
        lineDeriv ℝ (fun y ↦ (γ_ext y)⁻¹) x (eVec j) :=
    fun j ↦ coordinateDeriv_single_eq_lineDeriv _ (ha.differentiable (by simp) x) j
  simp [hcd]

end ParametrixTerms

end Papers.arxiv_2605_20004
