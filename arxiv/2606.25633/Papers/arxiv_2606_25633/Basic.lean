module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma, "Complex symmetric
   generalized product type operators on weighted Bergman spaces", arXiv:2606.25633,
   https://arxiv.org/abs/2606.25633. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanProjection
public import PaperLib.Analysis.Complex.DiskSpace.WeightedCompositionDiff
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.BasisDiagonal
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.RankOne

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Foundations, Conjugations, and Adjoint Kernel Formula (`arXiv:2606.25633`)

Formalization under standard Lean axioms of Section 1 and Section 2 (Lemma 1) of Aakriti Sharma,
"Complex symmetric generalized product type operators on weighted Bergman spaces"
(`arXiv:2606.25633`), together with shared reproducing-kernel and analytic helpers for Sections 2
and 3.

## Main declarations

* `definition1_isConjugation_iff`: Definition 1 characterization of Hilbert-space conjugations
  (conjugate-linear, involutive, isometric).
* `definition2_cSymmetric_iff`, `definition2_selfAdjoint_iff`, `definition2_normal_iff`:
  Definition 2 operator classes on a complex Hilbert space.
* `erratum4_norm_adjoint_eq_not_normal`, `erratum4_l2_norm_adjoint_eq_not_normal`: counterexamples
  showing `‖L‖ = ‖L.adjoint‖` does not characterize normality.
* `moebiusConjugation_isConjugation_iff`: involution criterion $\kappa \alpha = \overline{\alpha}$.
* `erratum1_swappedSymbol`, `erratum1_swappedSymbol_apply`, `erratum1_swappedSymbol_not_mapsTo`,
  `erratum1_moebiusConjugation_not_isConjugation`: Section 1 Erratum 1 counterexamples.
* `lemma1_adjoint_reproducingKernel`, `lemma1_adjoint_reproducingKernel_apply`: Section 2 Lemma 1
  adjoint action on reproducing kernels.

## Source correspondence

* Section 1, Definition 1: `definition1_isConjugation_iff`.
* Section 1, Definition 2: `definition2_cSymmetric_iff`,
  `definition2_selfAdjoint_iff`, `definition2_normal_iff`, `erratum4_norm_adjoint_eq_not_normal`,
  `erratum4_l2_norm_adjoint_eq_not_normal`.
* Section 1, $J W_{u_\alpha, \vartheta_\alpha}$:
  `moebiusConjugation_isConjugation_iff`, Erratum 1 witnesses.
* Section 2, Lemma 1: `lemma1_adjoint_reproducingKernel`,
  `lemma1_adjoint_reproducingKernel_apply`.

## Formalization Notes

1. **Erratum 1 (Section 1)**: swaps $u_\alpha, \vartheta_\alpha$ in $W_{u_\alpha, \vartheta_\alpha}$
   and omits the involution condition $\kappa \alpha = \overline{\alpha}$.
2. **Erratum 4 (Section 1, Definition 2(3))**: states that normality ($L L^* = L^* L$) is
   equivalent to $\|L\| = \|L^*\|$, which holds identically for every bounded operator.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal Real lp

namespace Papers.arxiv_2606_25633

/-- Scoped witness `-1 < (0 : ℝ)` for unweighted Bergman space examples on $A_0^2(\mathbb{D})$. -/
scoped instance instFactNegOneLtZero : Fact (-1 < (0 : ℝ)) := ⟨by norm_num⟩

/-- Scoped witness `-1 < (1 / 2 : ℝ)` for weighted Bergman space examples on
$A_{1/2}^2(\mathbb{D})$. -/
scoped instance instFactNegOneLtHalf : Fact (-1 < (1 / 2 : ℝ)) := ⟨by norm_num⟩

/-! ### Section 1: Conjugations, Operator Classes, and Erratum 4 -/

section Definitions

/-- Characterization of conjugations on a complex inner product space: a map `Υ : H → H` lifts to a
bundled conjugation (`InnerProductSpace.IsConjugation`) if and only if it is additive,
conjugate-homogeneous, involutive (`Υ (Υ x) = x`), and norm-preserving (`‖Υ x‖ = ‖x‖`). -/
theorem definition1_isConjugation_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Υ : H → H) :
    (∃ C : H ≃ₗᵢ⋆[ℂ] H, (C : H → H) = Υ ∧ InnerProductSpace.IsConjugation C) ↔
      (∀ x y : H, Υ (x + y) = Υ x + Υ y) ∧
      (∀ (c : ℂ) (x : H), Υ (c • x) = (starRingEnd ℂ c) • Υ x) ∧
      (∀ x : H, Υ (Υ x) = x) ∧
      (∀ x : H, ‖Υ x‖ = ‖x‖) := by
  constructor
  · rintro ⟨C, rfl, hC⟩
    exact ⟨C.map_add, C.map_smulₛₗ, hC.apply_apply, C.norm_map⟩
  · rintro ⟨hadd, hsmul, hinv, hnorm⟩
    let J : H →ₗ⋆[ℂ] H :=
      { toFun := Υ
        map_add' := hadd
        map_smul' := hsmul }
    exact ⟨InnerProductSpace.conjugationOfInvolutiveIsometry J hinv hnorm, rfl,
      InnerProductSpace.isConjugation_conjugationOfInvolutiveIsometry J hinv hnorm⟩

/-- For a conjugate-linear isometric equivalence `C` on a complex Hilbert space `H`, a bounded
linear operator `T` is `C`-complex symmetric if and only if `T x = C (T.adjoint (C x))` for all
`x : H`. -/
theorem definition2_cSymmetric_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    ContinuousLinearMap.IsCSymmetric C T ↔ ∀ x : H, T x = C (T.adjoint (C x)) :=
  ContinuousLinearMap.isCSymmetric_iff

/-- A bounded linear operator `T` on a complex Hilbert space `H` is self-adjoint if and only if
`T = T.adjoint`. -/
theorem definition2_selfAdjoint_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    IsSelfAdjoint T ↔ T = T.adjoint := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm]

/-- A bounded linear operator `T` on a complex Hilbert space `H` is normal (`IsStarNormal T`) if
and only if `T * T.adjoint = T.adjoint * T`. -/
theorem definition2_normal_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    IsStarNormal T ↔ T * T.adjoint = T.adjoint * T := by
  rw [isStarNormal_iff, Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint, eq_comm]

/-- The constant-symbol weighted composition operator $W_{1, 1/2}^0$ on $A_0^2(\mathbb{D})$ is
bounded and satisfies `‖T‖ = ‖T.adjoint‖` yet is not normal. -/
theorem erratum4_norm_adjoint_eq_not_normal :
    ∃ hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff
        0 0 (fun _ : ℂ ↦ (1 : ℂ)) (fun _ : ℂ ↦ (1 / 2 : ℂ)),
      ‖Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 0 hW‖ =
        ‖(Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 0 hW).adjoint‖ ∧
      ¬ IsStarNormal (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 0 hW) := by
  let u : ℂ → ℂ := fun _ ↦ 1
  let ϑ : ℂ → ℂ := fun _ ↦ 1 / 2
  have hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff 0 0 u ϑ :=
    Complex.DiskWeightedBergmanSpace.isBoundedWeightedCompDiff_of_supNorm_lt_one
      (r := 1 / 2) (M := 1) 0 0 (differentiableOn_const 1) (differentiableOn_const (1 / 2))
      (by norm_num) (fun _ _ ↦ by dsimp only [ϑ]; norm_num)
      (fun _ _ ↦ by dsimp only [u]; norm_num)
  refine ⟨hW, (ContinuousLinearMap.adjoint.norm_map _).symm, fun hN ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hw0 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hu_mem : MemLp u (ENNReal.ofReal 2) (Complex.weightedDiskAreaMeasure 0) :=
    (Complex.DiskWeightedBergmanSpace.monomial 2 0 0).memLp.ae_eq
      ((Complex.ae_mem_ball_weightedDiskAreaMeasure 0).mono fun z hz ↦ by
        simp [u, Complex.DiskWeightedBergmanSpace.monomial_apply_of_mem 2 0 0 hz])
  have hrank : Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 0 hW =
      ContinuousLinearMap.rankOneOp
        (Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn 2 0 u
          hW.differentiableOn_weight hu_mem)
        (Complex.DiskWeightedBergmanSpace.derivReproducingKernel 0 0 (1 / 2) hw0) :=
    Complex.DiskWeightedBergmanSpace.weightedCompDiffOp_const_symbol_eq_rankOneOp hw0 hW hu_mem
  let u_elt := Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn 2 0 u
    hW.differentiableOn_weight hu_mem
  let k_elt := Complex.DiskWeightedBergmanSpace.derivReproducingKernel 0 0 (1 / 2) hw0
  have hu_ne : u_elt ≠ 0 := fun h ↦ by
    have h0' := congrArg (fun f : Complex.DiskWeightedBergmanSpace 2 0 ↦ f 0) h
    simp [u_elt, u, h0] at h0'
  have hk_ne : k_elt ≠ 0 := fun h ↦ by
    have h0' := congrArg (fun f : Complex.DiskWeightedBergmanSpace 2 0 ↦ f 0) h
    simp [k_elt, h0, Complex.weightedBergmanKernel_def] at h0'
  rw [hrank, ContinuousLinearMap.isStarNormal_rankOneOp_iff u_elt k_elt hu_ne hk_ne] at hN
  obtain ⟨c, hc⟩ := hN
  have hc0 := congrArg (fun f : Complex.DiskWeightedBergmanSpace 2 0 ↦ f 0) hc
  have hcw := congrArg (fun f : Complex.DiskWeightedBergmanSpace 2 0 ↦ f (1 / 2)) hc
  simp only [u_elt, k_elt, Complex.DiskWeightedBergmanSpace.smul_apply,
    Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 0 _ _ _ h0,
    Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 0 _ _ _ hw0,
    Complex.DiskWeightedBergmanSpace.derivReproducingKernel_apply_of_mem 0 0 (1 / 2) hw0 h0,
    Complex.DiskWeightedBergmanSpace.derivReproducingKernel_apply_of_mem 0 0 (1 / 2) hw0 hw0,
    Complex.weightedBergmanDerivKernel_def, u] at hc0 hcw
  have hc_one : c = 1 := by simpa using hc0.symm
  rw [hc_one, show star (1 / 2 : ℂ) = 1 / 2 by norm_num,
    show (1 - (1 / 2 : ℂ) * (1 / 2)) ^ (-((0 : ℝ) + (0 : ℕ) + 2 : ℂ)) =
      (3 / 4 : ℂ) ^ ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast] at hcw
  norm_num at hcw

/-- Existence of a bounded linear operator on `ℓ²(ℕ, ℂ)` satisfying `‖T‖ = ‖T.adjoint‖` that is
not normal. -/
theorem erratum4_l2_norm_adjoint_eq_not_normal :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ‖T‖ = ‖T.adjoint‖ ∧ ¬ IsStarNormal T :=
  ContinuousLinearMap.exists_norm_adjoint_eq_not_isStarNormal

end Definitions

/-! ### Section 1: Möbius Conjugations and Erratum 1 -/

section Section1

/-- For `-1 < β`, `α ∈ Metric.ball (0 : ℂ) 1`, and unimodular `kappa` (`‖kappa‖ = 1`), the
antiunitary operator `moebiusConjugation β α 1 kappa hα (by simp) hkappa` on
`DiskWeightedBergmanSpace 2 β` is an involutive conjugation if and only if `kappa * α = star α`. -/
theorem moebiusConjugation_isConjugation_iff (β : ℝ) [Fact (-1 < β)] (α kappa : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) :
    InnerProductSpace.IsConjugation
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          β α 1 kappa hα (by simp) hkappa) ↔
      kappa * α = star α :=
  Complex.DiskWeightedBergmanSpace.isConjugation_moebiusConjugation_iff
    β α 1 kappa hα (by simp) hkappa

/-- The swapped function
$z \mapsto (1 - |\alpha|^2)^{(\beta+2)/2} / (1 - \overline{\alpha} z)^{\beta+2}$ on `ℂ`. -/
def erratum1_swappedSymbol (β : ℝ) (α z : ℂ) : ℂ :=
  (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) / (1 - star α * z) ^ (β + 2 : ℂ)

/-- Unapplied definitional equation for `erratum1_swappedSymbol`. -/
theorem erratum1_swappedSymbol_def (β : ℝ) (α : ℂ) :
    erratum1_swappedSymbol β α =
      fun z ↦ (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) / (1 - star α * z) ^ (β + 2 : ℂ) := by rfl

/-- Pointwise evaluation of `erratum1_swappedSymbol`. -/
@[simp, grind =]
theorem erratum1_swappedSymbol_apply (β : ℝ) (α z : ℂ) :
    erratum1_swappedSymbol β α z =
      (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ) / (1 - star α * z) ^ (β + 2 : ℂ) := by rfl

/-- For `β = 0` and `α = 1 / 2 ∈ Metric.ball (0 : ℂ) 1`, `erratum1_swappedSymbol 0 (1 / 2)` does
not map `Metric.ball (0 : ℂ) 1` into itself, taking the value `4 / 3` at `z = 1 / 2`. -/
theorem erratum1_swappedSymbol_not_mapsTo :
    ¬ MapsTo (erratum1_swappedSymbol 0 (1 / 2)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro hmaps
  have himg := mem_ball_zero_iff.mp
    (hmaps (show (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num))
  rw [show erratum1_swappedSymbol 0 (1 / 2) (1 / 2) = (4 / 3 : ℂ) by
    rw [erratum1_swappedSymbol_apply, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
      show star (1 / 2 : ℂ) = 1 / 2 by norm_num]; norm_num] at himg
  norm_num at himg

/-- For `β = 0`, `α = 1 / 2 ∈ Metric.ball (0 : ℂ) 1`, and `kappa = Complex.I`,
`moebiusConjugation 0 (1 / 2) 1 Complex.I` is not an involutive conjugation because
`Complex.I * (1 / 2 : ℂ) ≠ star (1 / 2 : ℂ)`. -/
theorem erratum1_moebiusConjugation_not_isConjugation :
    ¬ InnerProductSpace.IsConjugation
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          0 (1 / 2) 1 Complex.I (by norm_num) (by simp) (by simp)) := by
  rw [moebiusConjugation_isConjugation_iff]
  intro h; have him := congrArg Complex.im h; norm_num at him

end Section1

/-! ### Section 2, Lemma 1: Adjoint Action on Reproducing Kernels -/

section Lemma1

/-- If `W_{u,ϑ}^n` is bounded on `DiskWeightedBergmanSpace 2 β`, then its Hilbert-space adjoint
maps `reproducingKernel β ξ hξ` to
`star (u ξ) • derivReproducingKernel β n (ϑ ξ) (hW.mapsTo hξ)` for every
`ξ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem lemma1_adjoint_reproducingKernel {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW).adjoint
        (Complex.DiskWeightedBergmanSpace.reproducingKernel β ξ hξ) =
      star (u ξ) •
        Complex.DiskWeightedBergmanSpace.derivReproducingKernel β n (ϑ ξ) (hW.mapsTo hξ) :=
  Complex.DiskWeightedBergmanSpace.adjoint_weightedCompDiffOp_reproducingKernel hW hξ

/-- Pointwise evaluation of `(W_{u,ϑ}^n)^* K_ξ` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem lemma1_adjoint_reproducingKernel_apply {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    {ξ z : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW).adjoint
        (Complex.DiskWeightedBergmanSpace.reproducingKernel β ξ hξ) z =
      star (u ξ) * Complex.weightedBergmanDerivKernel β n (ϑ ξ) z := by
  simp [lemma1_adjoint_reproducingKernel hW hξ,
    Complex.DiskWeightedBergmanSpace.derivReproducingKernel_apply_of_mem
      β n (ϑ ξ) (hW.mapsTo hξ) hz]

end Lemma1

/-! ### Shared Analytic, RKHS, and Kernel-Polynomial Helpers -/

section Helpers

open Complex.DiskWeightedBergmanSpace

/-- Derivative identity for `f₁ * f₂ =ᶠ[𝓝 a] const * g₂`. -/
theorem mul_deriv_eq_const_mul {f₁ f₂ g₂ : ℂ → ℂ} {a A B d₁ d₂ d₃ : ℂ}
    (hf₁ : HasDerivAt f₁ d₁ a) (hf₁0 : f₁ a = A) (hf₂ : HasDerivAt f₂ d₂ a) (hf₂0 : f₂ a = B)
    (hg₂ : HasDerivAt g₂ d₃ a) (hev : (fun z ↦ f₁ z * f₂ z) =ᶠ[𝓝 a] fun z ↦ B * g₂ z) :
    d₁ * B + A * d₂ = B * d₃ := by
  have hL := (hf₁.mul hf₂).deriv; have hR := (hg₂.const_mul B).deriv
  rw [hf₁0, hf₂0] at hL; rw [← hL, ← hR]; exact Filter.EventuallyEq.deriv_eq hev

private lemma analyticOnNhd_cpow_const {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hslit : ∀ w ∈ U, f w ∈ slitPlane) (s : ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ (f w) ^ s) U :=
  DifferentiableOn.analyticOnNhd
    (fun w hw ↦ ((hf w hw).differentiableAt.cpow_const (hslit w hw)).differentiableWithinAt) hU

/-- Multiplicativity of complex powers when both factors lie in the open right half-plane. -/
theorem mul_cpow_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (s : ℂ) :
    (a * b) ^ s = a ^ s * b ^ s := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb
  have ha_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have hb_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hb_ne),
    Complex.cpow_def_of_ne_zero ha_ne, Complex.cpow_def_of_ne_zero hb_ne,
    Complex.log_mul ha_ne hb_ne ⟨by linarith, by linarith⟩, add_mul, Complex.exp_add]

/-- Analyticity at a point `a` of `w ↦ (f w) ^ s` when `f a ∈ Complex.slitPlane`. -/
theorem analyticAt_cpow_const {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hslit : f a ∈ slitPlane) (s : ℂ) : AnalyticAt ℂ (fun w ↦ (f w) ^ s) a := by
  obtain ⟨W, hW_mem, hW_open, haW⟩ := _root_.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hf.continuousAt (isOpen_slitPlane.mem_nhds hslit)))
  exact (analyticOnNhd_cpow_const hW_open (fun w hw ↦ (hW_mem hw).1)
    (fun w hw ↦ (hW_mem hw).2) s) a haW

/-- A non-identically-zero analytic function on the open unit disc has a non-zero value away
from any given point `a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_ne_and_ne_zero_of_analyticOnNhd {u : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u (ball (0 : ℂ) 1)) (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : ∃ z₁ ∈ ball (0 : ℂ) 1, z₁ ≠ a ∧ u z₁ ≠ 0 := by
  obtain ⟨z₀, hz₀, huz₀⟩ := hu_nz; by_contra hcon; push Not at hcon
  exact huz₀ ((hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected ha
    ((hu a ha).frequently_zero_iff_eventually_zero.mp
      (eventually_nhdsWithin_iff.mpr (eventually_of_mem (isOpen_ball.mem_nhds ha)
        fun z hz hza ↦ hcon z hz hza)).frequently)) hz₀)

/-- Value of `iteratedDeriv n (fun z ↦ (z - a) ^ n * g z) a` for `g` analytic at `a`. -/
theorem iteratedDeriv_sub_pow_mul {a : ℂ} (n : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a) :
    iteratedDeriv n (fun z : ℂ ↦ (z - a) ^ n * g z) a = (n.factorial : ℂ) * g a := by
  let g₀ : ℂ → ℂ := fun w ↦ g (w + a)
  have hg₀ : AnalyticAt ℂ g₀ 0 := AnalyticAt.comp (g := g) (f := fun w : ℂ ↦ w + a)
    (by simpa using hg) (analyticAt_id.add analyticAt_const)
  have hcomp : (fun z : ℂ ↦ (z - a) ^ n * g z) =
      fun z : ℂ ↦ (fun w : ℂ ↦ w ^ n * g₀ w) (z - a) := by ext z; simp [g₀]
  have hshift := congrFun
    (iteratedDeriv_comp_sub_const (f := fun w : ℂ ↦ w ^ n * g₀ w) (s := a) n) a
  simp only [sub_self] at hshift
  have hp : ContDiffAt ℂ n (fun w : ℂ ↦ w ^ n) 0 :=
    ((analyticAt_id (𝕜 := ℂ)).pow n).contDiffAt.of_le le_top
  rw [hcomp, hshift,
    show iteratedDeriv n (fun w : ℂ ↦ w ^ n * g₀ w) 0 =
      iteratedDeriv n ((fun w : ℂ ↦ w ^ n) * g₀) 0 from rfl,
    iteratedDeriv_mul hp (hg₀.contDiffAt.of_le le_top)]
  simp only [iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single n (fun i _ hin ↦ by simp [hin])
    (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))))]
  simp [g₀]

/-- Extending a two-variable kernel equality from the punctured domain `(U \ {a}) × (U \ {a})` to
`U × U` by separate continuity at `a`. -/
theorem eq_of_punctured_eq {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    {F G : ℂ → ℂ → ℂ} (hF1 : ∀ w ∈ U, w ≠ a → ContinuousAt (F w) a)
    (hG1 : ∀ w ∈ U, w ≠ a → ContinuousAt (G w) a)
    (hF2 : ∀ ξ ∈ U, ContinuousAt (fun x ↦ F x ξ) a)
    (hG2 : ∀ ξ ∈ U, ContinuousAt (fun x ↦ G x ξ) a)
    (hpunct : ∀ z ∈ U, z ≠ a → ∀ ξ ∈ U, ξ ≠ a → F z ξ = G z ξ) :
    ∀ z ∈ U, ∀ ξ ∈ U, F z ξ = G z ξ := by
  let lim_eq : ∀ f g : ℂ → ℂ, ContinuousAt f a → ContinuousAt g a →
      (∀ᶠ x in 𝓝[≠] a, f x = g x) → f a = g a := fun f g hf hg hev ↦
    tendsto_nhds_unique_of_eventuallyEq hf.continuousWithinAt hg.continuousWithinAt hev
  have hhalf : ∀ z ∈ U, z ≠ a → ∀ ξ ∈ U, F z ξ = G z ξ := fun z hz hza ξ hξ ↦ by
    by_cases hξa : ξ = a
    · rw [hξa]; exact lim_eq (F z) (G z) (hF1 z hz hza) (hG1 z hz hza)
        (eventually_nhdsWithin_iff.mpr (eventually_of_mem (hU.mem_nhds (hξa ▸ hξ))
          fun x hx hxa ↦ hpunct z hz hza x hx hxa))
    · exact hpunct z hz hza ξ hξ hξa
  intro z hz ξ hξ
  by_cases hza : z = a
  · rw [hza]; exact lim_eq (fun x ↦ F x ξ) (fun x ↦ G x ξ) (hF2 ξ hξ) (hG2 ξ hξ)
      (eventually_nhdsWithin_iff.mpr (eventually_of_mem (hU.mem_nhds ha)
        fun x hx hxa ↦ hhalf x hx hxa ξ hξ))
  · exact hhalf z hz hza ξ hξ

/-- Reproducing-kernel characterization of `C`-symmetry on `DiskWeightedBergmanSpace 2 β`. -/
theorem isCSymmetric_iff_forall_reproducingKernel {β : ℝ} [Fact (-1 < β)]
    {C : DiskWeightedBergmanSpace 2 β ≃ₗᵢ⋆[ℂ] DiskWeightedBergmanSpace 2 β}
    (hC : InnerProductSpace.IsConjugation C)
    (T : DiskWeightedBergmanSpace 2 β →L[ℂ] DiskWeightedBergmanSpace 2 β) :
    ContinuousLinearMap.IsCSymmetric C T ↔
      ∀ (ξ : ℂ) (hξ : ξ ∈ ball (0 : ℂ) 1) (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1),
        T (C (reproducingKernel β ξ hξ)) z = C (T.adjoint (reproducingKernel β ξ hξ)) z := by
  have hinv : ∀ f : DiskWeightedBergmanSpace 2 β, C (C f) = f := hC.apply_apply
  rw [ContinuousLinearMap.isCSymmetric_iff]
  refine ⟨fun hT ξ hξ z _ ↦ ?_, fun hK x ↦ ?_⟩
  · have h := hT (C (reproducingKernel β ξ hξ)); rw [hinv (reproducingKernel β ξ hξ)] at h; rw [h]
  · have hinner : ∀ u v : DiskWeightedBergmanSpace 2 β, ⟪u, C v⟫_ℂ = ⟪v, C u⟫_ℂ := fun u v ↦ by
      have h := InnerProductSpace.inner_conjLinearIsometryEquiv C (C u) v; rwa [hinv u] at h
    have hK' : ∀ y : DiskWeightedBergmanSpace 2 β, T (C y) = C (T.adjoint y) := fun y ↦ by
      refine DiskWeightedBergmanSpace.ext fun ξ hξ ↦ ?_
      have hKξ : T (C (reproducingKernel β ξ hξ)) = C (T.adjoint (reproducingKernel β ξ hξ)) :=
        DiskWeightedBergmanSpace.ext fun z hz ↦ hK ξ hξ z hz
      calc T (C y) ξ
          = ⟪reproducingKernel β ξ hξ, T (C y)⟫_ℂ := (inner_reproducingKernel hξ (T (C y))).symm
        _ = ⟪T.adjoint (reproducingKernel β ξ hξ), C y⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left T (C y) (reproducingKernel β ξ hξ)).symm
        _ = ⟪y, T (C (reproducingKernel β ξ hξ))⟫_ℂ := by
            rw [hinner (T.adjoint (reproducingKernel β ξ hξ)) y, hKξ]
        _ = ⟪T.adjoint y, C (reproducingKernel β ξ hξ)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left T (C (reproducingKernel β ξ hξ)) y).symm
        _ = C (T.adjoint y) ξ := by
            rw [hinner (T.adjoint y) (reproducingKernel β ξ hξ)]
            exact inner_reproducingKernel hξ (C (T.adjoint y))
    have h := hK' (C x); rwa [hinv x] at h

/-- Reproducing-kernel characterization of self-adjointness on `DiskWeightedBergmanSpace 2 β`. -/
theorem isSelfAdjoint_iff_forall_reproducingKernel {β : ℝ} [Fact (-1 < β)]
    (T : DiskWeightedBergmanSpace 2 β →L[ℂ] DiskWeightedBergmanSpace 2 β) :
    IsSelfAdjoint T ↔
      ∀ (ξ : ℂ) (hξ : ξ ∈ ball (0 : ℂ) 1) (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1),
        T (reproducingKernel β ξ hξ) z = T.adjoint (reproducingKernel β ξ hξ) z := by
  refine ⟨fun hT ξ hξ _ _ ↦ by rw [hT.adjoint_eq], fun hK ↦ ?_⟩
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ DiskWeightedBergmanSpace.ext fun ξ hξ ↦ ?_
  have hKξ : T (reproducingKernel β ξ hξ) = T.adjoint (reproducingKernel β ξ hξ) :=
    DiskWeightedBergmanSpace.ext fun z hz ↦ hK ξ hξ z hz
  calc T.adjoint x ξ
      = ⟪reproducingKernel β ξ hξ, T.adjoint x⟫_ℂ := (inner_reproducingKernel hξ _).symm
    _ = ⟪T.adjoint (reproducingKernel β ξ hξ), x⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right T, hKξ]
    _ = T x ξ := by
        rw [ContinuousLinearMap.adjoint_inner_left T, inner_reproducingKernel hξ]

/-- Möbius kernel denominator `1 - w * star kappa * star α - z * (α - star kappa * w)` associated
with `moebiusConjugation`. -/
def moebiusKernelDen (α kappa w z : ℂ) : ℂ :=
  1 - w * star kappa * star α - z * (α - star kappa * w)

/-- Unapplied definitional equation for `moebiusKernelDen`. -/
theorem moebiusKernelDen_def (α kappa : ℂ) :
    moebiusKernelDen α kappa =
      fun w z ↦ 1 - w * star kappa * star α - z * (α - star kappa * w) := by rfl

/-- Pointwise evaluation of `moebiusKernelDen`. -/
@[simp, grind =]
theorem moebiusKernelDen_apply (α kappa w z : ℂ) :
    moebiusKernelDen α kappa w z = 1 - w * star kappa * star α - z * (α - star kappa * w) := by rfl

private lemma star_kappa_mul_star_alpha {α kappa : ℂ} (hka : kappa * α = star α) :
    star kappa * star α = α := by simpa [star_mul', mul_comm] using congrArg star hka

private lemma star_kappa_mul_kappa {kappa : ℂ} (hkappa : ‖kappa‖ = 1) : star kappa * kappa = 1 := by
  have h := Complex.conj_mul' kappa; rw [← Complex.star_def, hkappa] at h; simpa using h

/-- Symmetry of `moebiusKernelDen α kappa w z` in `w` and `z` when `kappa * α = star α`. -/
theorem moebiusKernelDen_symm {α kappa : ℂ} (hka : kappa * α = star α) (w z : ℂ) :
    moebiusKernelDen α kappa w z = moebiusKernelDen α kappa z w := by
  have hsk := star_kappa_mul_star_alpha hka; simp only [moebiusKernelDen_apply]
  linear_combination (z - w) * hsk

/-- Evaluation of `moebiusKernelDen α kappa (star α) z` when `kappa * α = star α`. -/
theorem moebiusKernelDen_star_alpha_left {α kappa : ℂ} (hka : kappa * α = star α) (z : ℂ) :
    moebiusKernelDen α kappa (star α) z = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by
  have hsk := star_kappa_mul_star_alpha hka
  have haa : star α * α = ((‖α‖ : ℂ) ^ 2) := by rw [Complex.star_def]; exact Complex.conj_mul' α
  simp only [moebiusKernelDen_apply]; push_cast; linear_combination -(star α - z) * hsk - haa

/-- Evaluation of `moebiusKernelDen α kappa w (star α)` when `kappa * α = star α`. -/
theorem moebiusKernelDen_star_alpha_right {α kappa : ℂ} (hka : kappa * α = star α) (w : ℂ) :
    moebiusKernelDen α kappa w (star α) = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by
  rw [moebiusKernelDen_symm hka, moebiusKernelDen_star_alpha_left hka]

/-- Linear-in-`z` rewrite `moebiusKernelDen α kappa w z = 1 - α * w + z * (star kappa * w - α)`
when `kappa * α = star α`. -/
theorem moebiusKernelDen_eq_one_sub_add {α kappa : ℂ} (hka : kappa * α = star α) (w z : ℂ) :
    moebiusKernelDen α kappa w z = 1 - α * w + z * (star kappa * w - α) := by
  have hsk := star_kappa_mul_star_alpha hka; simp only [moebiusKernelDen_apply]
  linear_combination -w * hsk

/-- Whenever `α, w, z ∈ Metric.ball (0 : ℂ) 1`, `‖kappa‖ = 1`, and `kappa * α = star α`,
`moebiusKernelDen α kappa w z` lies in `Complex.slitPlane`. -/
theorem moebiusKernelDen_mem_slitPlane {α kappa w z : ℂ} (hα : α ∈ ball (0 : ℂ) 1)
    (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α)
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusKernelDen α kappa w z ∈ slitPlane := by
  have hsk_sa := star_kappa_mul_star_alpha hka; have hsk_k := star_kappa_mul_kappa hkappa
  by_contra hnot; rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
  obtain ⟨hx_le, him⟩ := hnot; set x : ℝ := (moebiusKernelDen α kappa w z).re
  have hz_eq : z * (α - star kappa * w) = (1 - α * w) - (x : ℂ) := by
    have hP_eq : moebiusKernelDen α kappa w z = (x : ℂ) := Complex.ext rfl him
    rw [moebiusKernelDen_eq_one_sub_add hka] at hP_eq; linear_combination -hP_eq
  have hnorm_le : ‖(1 - α * w) - (x : ℂ)‖ ^ 2 ≤ ‖α - star kappa * w‖ ^ 2 := by
    rw [← hz_eq, norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
  have hdiff_r : ‖1 - α * w‖ ^ 2 - ‖α - star kappa * w‖ ^ 2 = (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    Complex.ofReal_inj.mp (by
      push_cast; rw [← Complex.conj_mul' (1 - α * w), ← Complex.conj_mul' (α - star kappa * w),
        ← Complex.conj_mul' α, ← Complex.conj_mul' w]
      simp only [← Complex.star_def, star_sub, star_one, star_mul', star_star]
      calc (1 - star α * star w) * (1 - α * w) - (star α - kappa * star w) * (α - star kappa * w)
          = (1 - α * w - star α * star w + (star w * w) * (star α * α)) -
              (star α * α - (kappa * α) * star w - (star kappa * star α) * w +
                (star w * w) * (star kappa * kappa)) := by ring
        _ = (1 - star α * α) * (1 - star w * w) := by rw [hsk_k, hka, hsk_sa]; ring)
  have hx_expand :
      ‖(1 - α * w) - (x : ℂ)‖ ^ 2 = ‖1 - α * w‖ ^ 2 - 2 * x * (1 - α * w).re + x ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im]; ring
  have haw_re : 0 < (1 - α * w).re := by
    have hnorm : ‖α * w‖ < 1 := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le
        (norm_nonneg α)).trans_lt ((mul_one ‖α‖).trans_lt (mem_ball_zero_iff.mp hα))
    have hre := Complex.re_le_norm (α * w); simp only [sub_re, one_re]; linarith
  have ha1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα; have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hprod_pos : 0 < (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg α]) (by nlinarith [norm_nonneg w])
  have hx_nn : 0 ≤ -2 * x * (1 - α * w).re := by nlinarith
  nlinarith [sq_nonneg x]

/-- Nonvanishing of `moebiusKernelDen α kappa w z` on `Metric.ball (0 : ℂ) 1`. -/
theorem moebiusKernelDen_ne_zero {α kappa w z : ℂ} (hα : α ∈ ball (0 : ℂ) 1)
    (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α) (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : moebiusKernelDen α kappa w z ≠ 0 :=
  slitPlane_ne_zero (moebiusKernelDen_mem_slitPlane hα hkappa hka hw hz)

/-- Nonvanishing of `moebiusKernelDen α kappa w z ^ s` on `Metric.ball (0 : ℂ) 1`. -/
theorem moebiusKernelDen_cpow_ne_zero {α kappa w z s : ℂ} (hα : α ∈ ball (0 : ℂ) 1)
    (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α) (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : moebiusKernelDen α kappa w z ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (moebiusKernelDen_ne_zero hα hkappa hka hw hz))

/-- Conjugation of `(1 - u * v) ^ (s : ℂ)` for real `s` and `‖u * v‖ < 1`. -/
theorem star_one_sub_mul_cpow {u v : ℂ} (huv : ‖u * v‖ < 1) (s : ℝ) :
    star ((1 - u * v) ^ (s : ℂ)) = (1 - star u * star v) ^ (s : ℂ) := by
  have harg : (1 - star u * star v).arg ≠ Real.pi := by
    intro h; have hnorm' : ‖star u * star v‖ < 1 := by simpa [norm_mul, norm_star] using huv
    have hre := Complex.re_le_norm (star u * star v)
    have hpos : 0 < (1 - star u * star v).re := by simp only [sub_re, one_re]; linarith
    linarith [(Complex.arg_eq_pi_iff.mp h).1]
  have hc := (Complex.cpow_conj (1 - star u * star v) (s : ℂ) harg).symm
  have hexp : (starRingEnd ℂ) (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  have hbase : (starRingEnd ℂ) (1 - star u * star v) = 1 - u * v := by
    simp only [map_sub, map_one, map_mul, ← Complex.star_def, star_star]
  rw [hexp, hbase, ← Complex.star_def] at hc; exact hc

/-- Sufficient boundedness criterion for fractional-linear weights and symbols on
`DiskWeightedBergmanSpace 2 β`. -/
theorem isBoundedWeightedCompDiff_fracLinear (β : ℝ) [Fact (-1 < β)] (n : ℕ)
    (a b c d : ℂ) {r : ℝ} (hr : 0 ≤ r) (hc : ‖c‖ ≤ 1 / 4)
    (hϑ_lt : ‖b‖ + ‖d‖ * (1 + ‖a‖) / (3 / 4) < 1) :
    IsBoundedWeightedCompDiff β n (fun z : ℂ ↦ (z - a) ^ n / (1 - c * z) ^ (r : ℂ))
      (fun z : ℂ ↦ b + d * (z - a) / (1 - c * z)) := by
  have hden_slit : ∀ z ∈ ball (0 : ℂ) 1, 1 - c * z ∈ slitPlane := fun z hz ↦
    one_sub_mul_mem_slitPlane_of_norm_lt_one (by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [norm_mul]; nlinarith [norm_nonneg c, norm_nonneg z])
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - c * z ≠ 0 :=
    fun z hz ↦ slitPlane_ne_zero (hden_slit z hz)
  have hden_ge : ∀ z ∈ ball (0 : ℂ) 1, 3 / 4 ≤ ‖1 - c * z‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have h1 := norm_sub_norm_le (1 : ℂ) (c * z)
    have h2 : ‖c * z‖ ≤ 1 / 4 := by rw [norm_mul]; nlinarith [norm_nonneg c, norm_nonneg z]
    rw [norm_one] at h1; linarith
  refine isBoundedWeightedCompDiff_of_supNorm_lt_one β n
    (fun z hz ↦ (((differentiableAt_id.sub (differentiableAt_const a)).pow n).div
      (((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const c).mul differentiableAt_id)).cpow_const (hden_slit z hz))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (hden_ne z hz)))).differentiableWithinAt)
    (fun z hz ↦ ((differentiableAt_const b).add (((differentiableAt_const d).mul
      (differentiableAt_id.sub (differentiableAt_const a))).div
      ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const c).mul differentiableAt_id))
      (hden_ne z hz))).differentiableWithinAt)
    hϑ_lt
    (fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have hd := hden_ge z hz
      have hza : ‖z - a‖ ≤ 1 + ‖a‖ := (norm_sub_le z a).trans (by linarith)
      exact (norm_add_le _ _).trans (by rw [norm_div, norm_mul]; gcongr))
    (fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have hd := hden_ge z hz
      have hnum : ‖(z - a) ^ n‖ ≤ (1 + ‖a‖) ^ n := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le z a).trans (by linarith)) n
      have hden : ‖((1 - c * z) ^ (r : ℂ))⁻¹‖ ≤ (3 / 4 : ℝ) ^ (-r) := by
        rw [norm_inv, Complex.norm_cpow_of_ne_zero (hden_ne z hz), Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, ← Real.rpow_neg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 3 / 4) hd (neg_nonpos.mpr hr)
      rw [div_eq_mul_inv, norm_mul]; exact mul_le_mul hnum hden (norm_nonneg _) (by positivity))

/-- Action of $W_{a z^n, c z}^n$ on each monomial `DiskWeightedBergmanSpace.monomial 2 β k`. -/
theorem weightedCompDiffOp_monomial_weight_symbol_monomial {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ) {a c : ℂ}
    (hu : ∀ z ∈ ball (0 : ℂ) 1, u z = a * z ^ n)
    (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = c * z) (k : ℕ) :
    weightedCompDiffOp β n hW (monomial 2 β k) =
      (if k < n then (0 : ℂ)
        else ((k.factorial : ℂ) / ((k - n).factorial : ℂ)) * a * c ^ (k - n)) •
        monomial 2 β k := by
  ext z hz
  rw [weightedCompDiffOp_apply_of_mem β n hW _ hz, hu z hz, hϑ z hz, smul_apply,
    monomial_apply_of_mem 2 β k hz]
  have hev : (monomial 2 β k : ℂ → ℂ) =ᶠ[𝓝 (c * z)] fun w : ℂ ↦ w ^ k := by
    filter_upwards [isOpen_ball.mem_nhds (hϑ z hz ▸ hW.mapsTo hz)] with w hw
    exact monomial_apply_of_mem 2 β k hw
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_pow k n]
  split_ifs with hkn
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero, zero_mul, mul_zero, zero_mul]
  · have hnk : n ≤ k := Nat.le_of_not_lt hkn
    have hdesc : (k.descFactorial n : ℂ) =
        (k.factorial : ℂ) / ((k - n).factorial : ℂ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - n))]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnk
    rw [hdesc, mul_pow]
    have hpow : z ^ n * z ^ (k - n) = z ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hnk]
    calc (a * z ^ n) * (((k.factorial : ℂ) / ((k - n).factorial : ℂ)) *
            (c ^ (k - n) * z ^ (k - n)))
        = (((k.factorial : ℂ) / ((k - n).factorial : ℂ)) * a * c ^ (k - n)) *
            (z ^ n * z ^ (k - n)) := by ring
      _ = (((k.factorial : ℂ) / ((k - n).factorial : ℂ)) * a * c ^ (k - n)) * z ^ k := by
          rw [hpow]

/-- Diagonal action of $W_{a z^n, c z}^n$ on the orthonormal Hilbert basis
`DiskWeightedBergmanSpace.orthonormalBasis β`. -/
theorem isDiagonalOnBasis_monomial_weight_symbol {β : ℝ} [Fact (-1 < β)] {n : ℕ}
    {u ϑ : ℂ → ℂ} (hW : IsBoundedWeightedCompDiff β n u ϑ) {a c : ℂ}
    (hu : ∀ z ∈ ball (0 : ℂ) 1, u z = a * z ^ n)
    (hϑ : ∀ z ∈ ball (0 : ℂ) 1, ϑ z = c * z) :
    ContinuousLinearMap.IsDiagonalOnBasis (orthonormalBasis β) (weightedCompDiffOp β n hW)
      (fun m : ℕ ↦
        if m < n then 0 else ((m.factorial : ℂ) / ((m - n).factorial : ℂ)) * a * c ^ (m - n)) := by
  intro m
  rw [orthonormalBasis_apply, map_smul,
    weightedCompDiffOp_monomial_weight_symbol_monomial hW hu hϑ m, smul_comm]

end Helpers

end Papers.arxiv_2606_25633

end

end
