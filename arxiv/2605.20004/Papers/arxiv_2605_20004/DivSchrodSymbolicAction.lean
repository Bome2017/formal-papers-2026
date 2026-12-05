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

public import Papers.arxiv_2605_20004.EllipticClassicalSymbols

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition

/-!
# Symbolic Action of the Divergence-Schrödinger Operator on Quantized Symbols

Exact symbolic composition identity `divSchrodApplySchwartz_quantizeSchwartzValue_eq` for
$(-\nabla\cdot(\gamma_{\mathrm{ext}}\nabla) + q_{\mathrm{ext}}) \circ \mathrm{Op}(b)$ on compactly
spatially supported symbols $b : \mathrm{Symbol}\, n\, \mathbb{C}\, \mathbb{C}\, m$, together with
compact spatial support preservation of the `sharpTerm` coefficients in Lean with standard axioms
for Cătălin I. Cârstea, *"A note on several inverse problems with generally random coefficients"*
(`arXiv:2605.20004`).

## Main declarations

* `quantizeSchwartz`, `quantizeSchwartz_apply`, `hasCompactSupport_quantizeSchwartz`: Schwartz
  quantization `Op(b) u` for compactly spatially supported symbols.
* `hasCompactSpatialSupport_sharpTerm_divSchrod`: compact spatial support of
  `(divSchrodClassical γ_ext q_ext hγ hq).toSymbol.sharpTerm b k`.
* `divSchrodApplySchwartz_quantizeSchwartzValue_eq`: exact symbolic identity expressing
  `divSchrodApplySchwartz γ_ext q_ext hγ hq (Op(b) u)` as the quantization of the first three
  `sharpTerm`s of `divSchrodClassical` and `b`.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: local left-inverse remainder
  identity for $L_{\gamma, q} \circ \mathrm{Op}(r^{(M)})$ on compactly supported symbols.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Set
open TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ContDiff FourierTransform LineDeriv Real RealInnerProductSpace SchwartzMap

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

private lemma sum_inner_eVec_sq' {n : ℕ} (ξ : CoordinateSpace n) :
    ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner ξ ξ
  simp only [EuclideanSpace.basisFun_apply] at h
  calc ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ ^ 2
      = ∑ j : Fin n, ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ *
          ⟪EuclideanSpace.single j (1 : ℝ), ξ⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (EuclideanSpace.single j 1) ξ, sq]
    _ = ⟪ξ, ξ⟫_ℝ := h
    _ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ

private def freqCoordCLM {n : ℕ} (j : Fin n) : CoordinateSpace n →L[ℝ] (ℂ →L[ℂ] ℂ) where
  toFun ξ := (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ
  map_add' ξ₁ ξ₂ := by
    ext; simp only [inner_add_left, Complex.ofReal_add, mul_add, add_apply, smul_apply,
      id_apply, smul_eq_mul]; ring
  map_smul' c ξ := by
    ext; simp only [inner_smul_left, RingHom.id_apply, Complex.ofReal_mul, smul_apply,
      id_apply, Complex.real_smul, smul_eq_mul, conj_trivial]; ring
  cont := (continuous_const.mul (Complex.ofRealCLM.continuous.comp
    (continuous_id.inner continuous_const))).smul continuous_const

private def freqCoordSymbol {n : ℕ} (j : Fin n) : Symbol n ℂ ℂ 1 :=
  Symbol.ofFrequency (freqCoordCLM j) (freqCoordCLM j).contDiff fun k ↦ by
    cases k with
    | zero =>
      refine ⟨‖freqCoordCLM j‖, fun ξ ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero]
      simp only [Nat.cast_zero, sub_zero]
      have h1 : ‖(freqCoordCLM j) ξ‖ ≤ ‖freqCoordCLM j‖ * ‖ξ‖ := (freqCoordCLM j).le_opNorm ξ
      have h2 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        calc ‖ξ‖ = √(‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
          _ ≤ √(1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg (freqCoordCLM j)))
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨‖freqCoordCLM j‖, fun ξ ↦ ?_⟩
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        simp
      | succ k'' =>
        refine ⟨0, fun ξ ↦ ?_⟩
        have hf : fderiv ℝ (freqCoordCLM j) = Function.const _ (freqCoordCLM j) := by
          funext x; exact (freqCoordCLM j).fderiv
        have hiter : iteratedFDeriv ℝ 2 (freqCoordCLM j) = 0 := by
          funext x; apply ContinuousMultilinearMap.ext; intro m
          rw [iteratedFDeriv_two_apply, hf, fderiv_const]; simp
        have hstep : ∀ d : ℕ, iteratedFDeriv ℝ (d + 2) (freqCoordCLM j) = 0 := by
          intro d; induction d with
          | zero => exact hiter
          | succ d ih =>
            funext x; apply ContinuousMultilinearMap.ext; intro m
            rw [iteratedFDeriv_succ_apply_left, ih]; simp
        simp [hstep k'']

private lemma coefficient_freqCoordSymbol {n : ℕ} (j : Fin n) (x ξ : CoordinateSpace n) :
    (freqCoordSymbol j).coefficient (x, ξ) =
      (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
  rw [freqCoordSymbol, Symbol.coefficient_ofFrequency]; rfl

private lemma coefficient_freqCoordSymbol_comp {n : ℕ} {m : ℝ} (j : Fin n)
    (a : Symbol n ℂ ℂ m) (x ξ : CoordinateSpace n) :
    ((freqCoordSymbol j).comp a).coefficient (x, ξ) =
      (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • a.coefficient (x, ξ) := by
  rw [Symbol.coefficient_comp, coefficient_freqCoordSymbol,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

private lemma quantizeSchwartzValue_lineDerivOp_coord {n : ℕ} {m : ℝ} (a : Symbol n ℂ ℂ m)
    (j : Fin n) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue a.coefficient (∂_{eVec j} u) x =
      quantizeSchwartzValue ((freqCoordSymbol j).comp a).coefficient u x := by
  simp only [quantizeSchwartzValue_def, coefficient_freqCoordSymbol_comp]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [SchwartzMap.fourier_lineDerivOp_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  have hr : (⟪(2 * π) • ζ, eVec j⟫_ℝ : ℂ) = (2 * π : ℂ) * (⟪ζ, eVec j⟫_ℝ : ℂ) := by
    rw [real_inner_smul_left]; push_cast; ring
  rw [hr]
  congr 1
  calc (2 * π : ℂ) * Complex.I * (⟪ζ, eVec j⟫_ℝ : ℂ) *
        (a.coefficient (x, (2 * π) • ζ) (𝓕 u ζ))
      = Complex.I * ((2 * π : ℂ) * (⟪ζ, eVec j⟫_ℝ : ℂ)) *
          (a.coefficient (x, (2 * π) • ζ) (𝓕 u ζ)) := by ring
    _ = ((Complex.I * ((2 * π : ℂ) * (⟪ζ, eVec j⟫_ℝ : ℂ))) •
          a.coefficient (x, (2 * π) • ζ)) (𝓕 u ζ) := by
          rw [smul_apply, smul_eq_mul]

private def firstDerivSymbol {n : ℕ} {m : ℝ} (b : Symbol n ℂ ℂ m) (j : Fin n) :
    Symbol n ℂ ℂ (m + 1) :=
  Symbol.inclusion (by linarith : 1 + m ≤ m + 1) ((freqCoordSymbol j).comp b) +
    Symbol.inclusion (by linarith : m ≤ m + 1) (Symbol.spatialDeriv j b)

private lemma firstDerivSymbol_coeff {n : ℕ} {m : ℝ} (b : Symbol n ℂ ℂ m) (j : Fin n)
    (x ξ : CoordinateSpace n) :
    (firstDerivSymbol b j).coefficient (x, ξ) =
      (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • b.coefficient (x, ξ) +
        TauCeti.coordinateDeriv [j] (fun y ↦ b.coefficient (y, ξ)) x := by
  simp [firstDerivSymbol, Symbol.coefficient_add, Symbol.coefficient_inclusion,
    coefficient_freqCoordSymbol, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
    Symbol.coefficient_spatialDeriv]

private lemma quantizeSchwartzValue_firstDeriv {n : ℕ} {m : ℝ} (b : Symbol n ℂ ℂ m) (j : Fin n)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    TauCeti.coordinateDeriv [j] (quantizeSchwartzValue b.coefficient u) x =
      quantizeSchwartzValue (firstDerivSymbol b j).coefficient u x := by
  have hc := congrFun (Symbol.coordinateDeriv_quantizeSchwartzValue b j u) x
  rw [hc, Pi.add_apply, quantizeSchwartzValue_lineDerivOp_coord]
  have hm₁ : AEStronglyMeasurable (fun ξ ↦ ((freqCoordSymbol j).comp b).coefficient (x, ξ))
      volume := (((freqCoordSymbol j).comp b).continuous_coefficient_slice x).aestronglyMeasurable
  have hC₁ := (((freqCoordSymbol j).comp b).exists_bound_coefficient_slice x).choose_spec.2
  have hm₂ : AEStronglyMeasurable (fun ξ ↦ (Symbol.spatialDeriv j b).coefficient (x, ξ))
      volume := ((Symbol.spatialDeriv j b).continuous_coefficient_slice x).aestronglyMeasurable
  have hC₂ := ((Symbol.spatialDeriv j b).exists_bound_coefficient_slice x).choose_spec.2
  change _ = quantizeSchwartzValue (Symbol.inclusion (by linarith : 1 + m ≤ m + 1)
      ((freqCoordSymbol j).comp b) +
    Symbol.inclusion (by linarith : m ≤ m + 1) (Symbol.spatialDeriv j b)).coefficient u x
  rw [Symbol.coefficient_add]
  have hinc₁ : (fun ξ : CoordinateSpace n ↦ (Symbol.inclusion (by linarith : 1 + m ≤ m + 1)
      ((freqCoordSymbol j).comp b)).coefficient (x, ξ)) =
      fun ξ ↦ ((freqCoordSymbol j).comp b).coefficient (x, ξ) := funext fun ξ ↦ by simp
  have hinc₂ : (fun ξ : CoordinateSpace n ↦ (Symbol.inclusion (by linarith : m ≤ m + 1)
      (Symbol.spatialDeriv j b)).coefficient (x, ξ)) =
      fun ξ ↦ (Symbol.spatialDeriv j b).coefficient (x, ξ) := funext fun ξ ↦ by simp
  have hq := (quantizeSchwartzValue_add_left hm₁ hC₁ hm₂ hC₂ u).symm
  convert hq using 2
  ext ⟨y, ξ⟩
  simp [Symbol.coefficient_inclusion]

private lemma lineDeriv_quantizeSchwartzValue_eq {n : ℕ} {m : ℝ} (b : Symbol n ℂ ℂ m)
    (j : Fin n) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    lineDeriv ℝ (quantizeSchwartzValue b.coefficient u) x (eVec j) =
      quantizeSchwartzValue (firstDerivSymbol b j).coefficient u x := by
  have hd : DifferentiableAt ℝ (quantizeSchwartzValue b.coefficient u) x :=
    (b.contDiff_quantizeSchwartzValue u).differentiable (by simp) x
  rw [hd.lineDeriv_eq_fderiv, ← TauCeti.coordinateDeriv_nil
      (f := quantizeSchwartzValue b.coefficient u),
    ← TauCeti.coordinateDeriv_cons, quantizeSchwartzValue_firstDeriv]

/-- The Schwartz function `Op(b) u` obtained by quantizing a compactly spatially supported symbol
`b : Symbol n ℂ ℂ m` on `u : 𝓢(CoordinateSpace n, ℂ)`. -/
def quantizeSchwartz {n : ℕ} {m : ℝ} (b : Symbol n ℂ ℂ m) (hb : b.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, ℂ)) : 𝓢(CoordinateSpace n, ℂ) :=
  (hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
    (b.contDiff_quantizeSchwartzValue u)

@[simp, grind =]
theorem quantizeSchwartz_apply {n : ℕ} {m : ℝ} (b : Symbol n ℂ ℂ m)
    (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartz b hb u x = quantizeSchwartzValue b.coefficient u x :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

/-- Compact spatial support of `sharpTerm b k` when `b` has compact spatial support. -/
theorem hasCompactSpatialSupport_sharpTerm_divSchrod {n : ℕ} {m : ℝ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    {b : Symbol n ℂ ℂ m} (hb : b.HasCompactSpatialSupport) (k : ℕ) :
    ((divSchrodClassical γ_ext q_ext hγ hq).toSymbol.sharpTerm b k).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKb⟩ := Symbol.hasCompactSpatialSupport_iff.1 hb
  refine Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ ?_⟩
  rw [Symbol.coefficient_sharpTerm]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  have hzero : ∀ᶠ y in 𝓝 x, ∀ η, b.coefficient (y, η) = 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy η
    exact hKb y hy η
  rw [TauCeti.mixedDeriv_eq_zero_of_eventually hzero _ _, ContinuousLinearMap.comp_zero]

private lemma divSchrod_sharpTerm_zero_coeff {n : ℕ} {m : ℝ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (b : Symbol n ℂ ℂ m) (x ξ : CoordinateSpace n) :
    ((divSchrodClassical γ_ext q_ext hγ hq).toSymbol.sharpTerm b 0).coefficient (x, ξ) =
      ((((γ_ext x * ‖ξ‖ ^ 2 + q_ext x : ℝ) : ℂ) -
        Complex.I * ∑ j : Fin n, ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)) •
          b.coefficient (x, ξ)) := by
  rw [Symbol.coefficient_sharpTerm_zero, coefficient_toSymbol_divSchrodClassical,
    divSchrodDiffSymbol_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

private lemma coordinateDeriv_divSchrodDiffSymbol_xi {n : ℕ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (_hγ : ContDiff ℝ ∞ γ_ext)
    (j : Fin n) (x ξ : CoordinateSpace n) :
    TauCeti.coordinateDeriv [j] (fun η ↦ divSchrodDiffSymbol γ_ext q_ext (x, η)) ξ =
      (((2 * γ_ext x * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) -
        Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
  let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℂ ℂ)
  let g : CoordinateSpace n → ℂ := fun η ↦
    ((γ_ext x * ‖η‖ ^ 2 + q_ext x : ℝ) : ℂ) -
      Complex.I * ∑ l : Fin n, ((lineDeriv ℝ γ_ext x (eVec l) * ⟪η, eVec l⟫_ℝ : ℝ) : ℂ)
  have hfun : (fun η ↦ divSchrodDiffSymbol γ_ext q_ext (x, η)) = L ∘ g := funext fun η ↦ by
    simp [divSchrodDiffSymbol_apply, L, g, ContinuousLinearMap.smulRight_apply]
  have hg_cd : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).add
      contDiff_const)).sub (contDiff_const.mul (ContDiff.sum fun l _ ↦
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))))
  rw [hfun, L.coordinateDeriv_comp_left [j] (hg_cd.of_le (by simp)) ξ]
  simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  congr 1
  let g₁ : CoordinateSpace n → ℂ := fun η ↦ ((γ_ext x * ‖η‖ ^ 2 + q_ext x : ℝ) : ℂ)
  let g₂ : CoordinateSpace n → ℂ := fun η ↦
    Complex.I * ∑ l : Fin n, ((lineDeriv ℝ γ_ext x (eVec l) * ⟪η, eVec l⟫_ℝ : ℝ) : ℂ)
  have hg₁ : ContDiff ℝ ∞ g₁ := Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const)
  have hg₂ : ContDiff ℝ ∞ g₂ := contDiff_const.mul (ContDiff.sum fun l _ ↦
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)))
  have hgsub : g = g₁ + fun η ↦ -g₂ η := funext fun η ↦ by simp [g, g₁, g₂, sub_eq_add_neg]
  rw [hgsub, TauCeti.coordinateDeriv_add [j] (hg₁.of_le (by simp)) (hg₂.neg.of_le (by simp)),
    Pi.add_apply, show TauCeti.coordinateDeriv [j] (fun η ↦ -g₂ η) ξ =
      -TauCeti.coordinateDeriv [j] g₂ ξ from congrFun (TauCeti.coordinateDeriv_neg [j] g₂) ξ,
    ← sub_eq_add_neg]
  have hd₁ : TauCeti.coordinateDeriv [j] g₁ ξ = ((2 * γ_ext x * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) := by
    have hre : ContDiff ℝ ∞ fun η : CoordinateSpace n ↦ γ_ext x * ‖η‖ ^ 2 + q_ext x :=
      (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const
    have h1 : g₁ = Complex.ofRealCLM ∘ fun η ↦ γ_ext x * ‖η‖ ^ 2 + q_ext x := rfl
    rw [h1, Complex.ofRealCLM.coordinateDeriv_comp_left [j] (hre.of_le (by simp)) ξ]
    have h0 : HasFDerivAt (fun y : CoordinateSpace n ↦ ⟪y, y⟫_ℝ)
        ((fderivInnerCLM ℝ (ξ, ξ)).comp
          ((ContinuousLinearMap.id ℝ (CoordinateSpace n)).prod
            (ContinuousLinearMap.id ℝ (CoordinateSpace n)))) ξ :=
      (hasFDerivAt_id ξ).inner ℝ (hasFDerivAt_id ξ)
    have hnorm : HasFDerivAt (fun η : CoordinateSpace n ↦ ‖η‖ ^ 2) ((2 : ℝ) • innerSL ℝ ξ) ξ := by
      have hsq : (fun η : CoordinateSpace n ↦ ‖η‖ ^ 2) = fun η ↦ ⟪η, η⟫_ℝ :=
        funext fun η ↦ (real_inner_self_eq_norm_sq η).symm
      rw [hsq]
      convert h0 using 1
      ext v
      simp [real_inner_comm v ξ, two_mul]
    have hf := ((hnorm.const_mul (γ_ext x)).add_const (q_ext x))
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hf.fderiv]
    simp only [Complex.ofRealCLM_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; rw [real_inner_comm]; ring
  have hd₂ : TauCeti.coordinateDeriv [j] g₂ ξ =
      Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) := by
    have hfn : g₂ = ∑ l : Fin n, fun η : CoordinateSpace n ↦
        (Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ)) * (⟪η, eVec l⟫_ℝ : ℂ) := by
      ext η; simp [g₂, Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
    rw [hfn, TauCeti.coordinateDeriv_sum, Finset.sum_apply]
    · have ht : ∀ l : Fin n, TauCeti.coordinateDeriv [j] (fun η : CoordinateSpace n ↦
          (Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ)) * (⟪η, eVec l⟫_ℝ : ℂ)) ξ =
          if j = l then Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ) else 0 := fun l ↦ by
        have hsm := TauCeti.coordinateDeriv_const_smul [j]
          (fun η : CoordinateSpace n ↦ (⟪η, eVec l⟫_ℝ : ℂ))
          (Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ))
        change TauCeti.coordinateDeriv [j]
            ((Complex.I * ((lineDeriv ℝ γ_ext x (eVec l) : ℝ) : ℂ)) •
              fun η : CoordinateSpace n ↦ (⟪η, eVec l⟫_ℝ : ℂ)) ξ = _
        rw [hsm, Pi.smul_apply, smul_eq_mul]
        have hlin : (fun η : CoordinateSpace n ↦ (⟪η, eVec l⟫_ℝ : ℂ)) =
            Complex.ofRealCLM ∘ (fun η ↦ ⟪η, eVec l⟫_ℝ) := rfl
        have hinn : ContDiff ℝ ∞ (fun η : CoordinateSpace n ↦ ⟪η, eVec l⟫_ℝ) :=
          contDiff_id.inner ℝ contDiff_const
        rw [hlin, Complex.ofRealCLM.coordinateDeriv_comp_left [j] (hinn.of_le (by simp)) ξ,
          TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
        have hf : HasFDerivAt (fun η : CoordinateSpace n ↦ ⟪η, eVec l⟫_ℝ)
            (innerSL ℝ (eVec l)) ξ := by
          simpa [real_inner_comm] using (innerSL ℝ (eVec l)).hasFDerivAt
        rw [hf.fderiv]
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, PiLp.single_apply]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun l _ ↦ ht l]; simp
    · intro l _
      exact (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const))).of_le le_top
  rw [hd₁, hd₂]

private lemma divSchrod_sharpTerm_one_coeff {n : ℕ} {m : ℝ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (b : Symbol n ℂ ℂ m) (x ξ : CoordinateSpace n) :
    ((divSchrodClassical γ_ext q_ext hγ hq).toSymbol.sharpTerm b 1).coefficient (x, ξ) =
      ∑ j : Fin n,
        (-2 * Complex.I * (γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) -
          ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) •
            TauCeti.coordinateDeriv [j] (fun y ↦ b.coefficient (y, ξ)) x := by
  rw [Symbol.coefficient_sharpTerm _ _ 1]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun w ↦ ?_
  have hw : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
  simp only [hw, TauCeti.mixedDeriv_def, TauCeti.coordinateDeriv_nil]
  have heq : (fun η ↦ (divSchrodClassical γ_ext q_ext hγ hq).toSymbol.coefficient (x, η)) =
      fun η ↦ divSchrodDiffSymbol γ_ext q_ext (x, η) := funext fun η ↦ by
    rw [coefficient_toSymbol_divSchrodClassical]
  rw [heq, coordinateDeriv_divSchrodDiffSymbol_xi hγ, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp, smul_smul]
  congr 1
  rw [Equiv.funUnique_apply, Fin.default_eq_zero, Complex.ofReal_mul]
  calc -Complex.I * (((2 * γ_ext x : ℝ) : ℂ) * (⟪ξ, eVec (w 0)⟫_ℝ : ℂ) -
        Complex.I * ((lineDeriv ℝ γ_ext x (eVec (w 0)) : ℝ) : ℂ))
      = -Complex.I * (2 * (γ_ext x : ℂ) * (⟪ξ, eVec (w 0)⟫_ℝ : ℂ)) +
          (Complex.I * Complex.I) * ((lineDeriv ℝ γ_ext x (eVec (w 0)) : ℝ) : ℂ) := by
        push_cast; ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private lemma divSchrod_sharpTerm_two_coeff {n : ℕ} {m : ℝ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (b : Symbol n ℂ ℂ m) (x ξ : CoordinateSpace n) :
    ((divSchrodClassical γ_ext q_ext hγ hq).toSymbol.sharpTerm b 2).coefficient (x, ξ) =
      -(γ_ext x : ℂ) • ∑ j : Fin n,
        TauCeti.coordinateDeriv [j, j] (fun y ↦ b.coefficient (y, ξ)) x := by
  rw [Symbol.coefficient_sharpTerm _ _ 2]
  have hc : (-Complex.I) ^ 2 / (Nat.factorial 2 : ℂ) = -(1 / 2 : ℂ) := by
    norm_num [Complex.I_sq]
  rw [hc]
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    ⟨fun w ↦ (w 0, w 1), fun p ↦ ![p.1, p.2],
      fun w ↦ by ext k; fin_cases k <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e _
    (fun p : Fin n × Fin n ↦ (TauCeti.mixedDeriv [] [p.1, p.2]
      (divSchrodClassical γ_ext q_ext hγ hq).toSymbol.coefficient x ξ).comp
      (TauCeti.mixedDeriv [p.1, p.2] [] b.coefficient x ξ)) fun w ↦ by
        have hw : List.ofFn w = [w 0, w 1] := by simp [List.ofFn_succ]
        rw [hw]; rfl]
  have h2 : ∀ i j : Fin n, TauCeti.mixedDeriv [] [i, j]
      (divSchrodClassical γ_ext q_ext hγ hq).toSymbol.coefficient x ξ =
      (if i = j then ((2 * γ_ext x : ℝ) : ℂ) else 0) • ContinuousLinearMap.id ℂ ℂ := fun i j ↦ by
    rw [TauCeti.mixedDeriv_def, TauCeti.coordinateDeriv_nil]
    have heq : (fun η ↦ (divSchrodClassical γ_ext q_ext hγ hq).toSymbol.coefficient (x, η)) =
        fun η ↦ divSchrodDiffSymbol γ_ext q_ext (x, η) := funext fun η ↦ by
      rw [coefficient_toSymbol_divSchrodClassical]
    have hcd1 : TauCeti.coordinateDeriv [j]
        (fun η ↦ divSchrodDiffSymbol γ_ext q_ext (x, η)) =
        fun η ↦ (((2 * γ_ext x * ⟪η, eVec j⟫_ℝ : ℝ) : ℂ) -
          Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) •
            ContinuousLinearMap.id ℂ ℂ :=
      funext fun η ↦ coordinateDeriv_divSchrodDiffSymbol_xi hγ j x η
    change TauCeti.coordinateDeriv ([i] ++ [j]) _ ξ = _
    rw [heq, TauCeti.coordinateDeriv_append, hcd1]
    let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℂ ℂ)
    let hfun : CoordinateSpace n → ℂ := fun η ↦
      ((2 * γ_ext x * ⟪η, eVec j⟫_ℝ : ℝ) : ℂ) -
        Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)
    have hcd_fun : ContDiff ℝ ∞ hfun :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (contDiff_id.inner ℝ contDiff_const))).sub contDiff_const
    change TauCeti.coordinateDeriv [i] (L ∘ hfun) ξ = _
    rw [L.coordinateDeriv_comp_left [i] (hcd_fun.of_le (by simp)) ξ]
    simp only [L, ContinuousLinearMap.smulRight_apply]
    congr 1
    have hf : HasFDerivAt hfun
        (Complex.ofRealCLM.comp ((2 * γ_ext x : ℝ) • innerSL ℝ (eVec j))) ξ := by
      have hi : HasFDerivAt (fun η : CoordinateSpace n ↦ ⟪η, eVec j⟫_ℝ) (innerSL ℝ (eVec j)) ξ := by
        simpa [real_inner_comm] using (innerSL ℝ (eVec j)).hasFDerivAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp ξ (hi.const_mul (2 * γ_ext x))).sub_const
        (Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ))
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hf.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, PiLp.single_apply, Complex.ofRealCLM_apply]
    split_ifs <;> simp [mul_comm]
  rw [Fintype.sum_prod_type]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (TauCeti.mixedDeriv [] [i, j]
        (divSchrodClassical γ_ext q_ext hγ hq).toSymbol.coefficient x ξ).comp
        (TauCeti.mixedDeriv [i, j] [] b.coefficient x ξ) =
      (2 * (γ_ext x : ℂ)) • ∑ j : Fin n,
        TauCeti.coordinateDeriv [j, j] (fun y ↦ b.coefficient (y, ξ)) x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : ∑ j : Fin n, (TauCeti.mixedDeriv [] [i, j]
          (divSchrodClassical γ_ext q_ext hγ hq).toSymbol.coefficient x ξ).comp
          (TauCeti.mixedDeriv [i, j] [] b.coefficient x ξ) =
        (2 * (γ_ext x : ℂ)) •
          TauCeti.coordinateDeriv [i, i] (fun y ↦ b.coefficient (y, ξ)) x := by
      have hterm : ∀ j : Fin n, (TauCeti.mixedDeriv [] [i, j]
            (divSchrodClassical γ_ext q_ext hγ hq).toSymbol.coefficient x ξ).comp
            (TauCeti.mixedDeriv [i, j] [] b.coefficient x ξ) =
          if i = j then (2 * (γ_ext x : ℂ)) •
            TauCeti.coordinateDeriv [i, i] (fun y ↦ b.coefficient (y, ξ)) x else 0 := fun j ↦ by
        rw [h2 i j]
        split_ifs with heq
        · subst heq
          simp [TauCeti.mixedDeriv_def, ContinuousLinearMap.smul_comp,
            ContinuousLinearMap.id_comp, Complex.ofReal_mul]
        · simp
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    exact hdiag
  rw [hsum, smul_smul]
  congr 1; ring

private lemma quantizeSchwartzValue_sym_add_left {n : ℕ} {m : ℝ}
    (a b : Symbol n ℂ ℂ m) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a + b).coefficient u x =
      quantizeSchwartzValue a.coefficient u x + quantizeSchwartzValue b.coefficient u x :=
  quantizeSchwartzValue_add_left (a.continuous_coefficient_slice x).aestronglyMeasurable
    (a.exists_bound_coefficient_slice x).choose_spec.2
    (b.continuous_coefficient_slice x).aestronglyMeasurable
    (b.exists_bound_coefficient_slice x).choose_spec.2 u

private lemma quantizeSchwartzValue_sym_neg_left {n : ℕ} {m : ℝ}
    (a : Symbol n ℂ ℂ m) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (-a).coefficient u x = -quantizeSchwartzValue a.coefficient u x := by
  have h : (-a).coefficient = (-1 : ℂ) • a.coefficient := funext fun p ↦ by simp
  rw [h, quantizeSchwartzValue_smul_left, neg_one_smul]

private lemma quantizeSchwartzValue_sym_smul_left {n : ℕ} {m : ℝ} (c : ℂ)
    (a : Symbol n ℂ ℂ m) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (c • a).coefficient u x =
      c • quantizeSchwartzValue a.coefficient u x := by
  have h : (c • a).coefficient = c • a.coefficient := funext fun p ↦ by simp
  rw [h, quantizeSchwartzValue_smul_left]

private lemma quantizeSchwartzValue_sym_sum_left {n : ℕ} {m : ℝ} {ι : Type*}
    (s : Finset ι) (a : ι → Symbol n ℂ ℂ m) (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (∑ i ∈ s, a i).coefficient u x =
      ∑ i ∈ s, quantizeSchwartzValue (a i).coefficient u x :=
  Symbol.quantizeSchwartzValue_sum_left s a u x

private lemma secondDerivSymbol_coeff {n : ℕ} {m : ℝ} (b : Symbol n ℂ ℂ m) (j : Fin n)
    (x ξ : CoordinateSpace n) :
    (firstDerivSymbol (firstDerivSymbol b j) j).coefficient (x, ξ) =
      (-((⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2)) • b.coefficient (x, ξ) +
        (2 * Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) •
          TauCeti.coordinateDeriv [j] (fun y ↦ b.coefficient (y, ξ)) x +
        TauCeti.coordinateDeriv [j, j] (fun y ↦ b.coefficient (y, ξ)) x := by
  rw [firstDerivSymbol_coeff, firstDerivSymbol_coeff]
  have hslice : ContDiff ℝ ∞ (fun y ↦ b.coefficient (y, ξ)) :=
    b.contDiff_coefficient.comp (contDiff_id.prodMk contDiff_const)
  have h1 : ContDiff ℝ ∞ fun y ↦ (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • b.coefficient (y, ξ) :=
    hslice.const_smul (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ))
  have h2 : ContDiff ℝ ∞ fun y ↦ TauCeti.coordinateDeriv [j] (fun z ↦ b.coefficient (z, ξ)) y :=
    hslice.coordinateDeriv [j]
  have hfun : (fun y ↦ (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • b.coefficient (y, ξ) +
      TauCeti.coordinateDeriv [j] (fun z ↦ b.coefficient (z, ξ)) y) =
      (fun y ↦ (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • b.coefficient (y, ξ)) +
        fun y ↦ TauCeti.coordinateDeriv [j] (fun z ↦ b.coefficient (z, ξ)) y := rfl
  have hcd : (fun y ↦ (firstDerivSymbol b j).coefficient (y, ξ)) =
      (fun y ↦ (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • b.coefficient (y, ξ) +
        TauCeti.coordinateDeriv [j] (fun z ↦ b.coefficient (z, ξ)) y) :=
    funext fun y ↦ firstDerivSymbol_coeff b j y ξ
  rw [hcd, hfun, TauCeti.coordinateDeriv_add [j] (h1.of_le (by simp)) (h2.of_le (by simp)),
    Pi.add_apply,
    show (fun y ↦ (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • b.coefficient (y, ξ)) =
      (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • fun y ↦ b.coefficient (y, ξ) from rfl,
    TauCeti.coordinateDeriv_const_smul, Pi.smul_apply,
    show TauCeti.coordinateDeriv [j]
        (fun y ↦ TauCeti.coordinateDeriv [j] (fun z ↦ b.coefficient (z, ξ)) y) x =
      TauCeti.coordinateDeriv [j, j] (fun y ↦ b.coefficient (y, ξ)) x from by
      rw [← TauCeti.coordinateDeriv_append [j] [j]]; rfl]
  have hsq : (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) •
      ((Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • b.coefficient (x, ξ)) =
      (-((⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2)) • b.coefficient (x, ξ) := by
    rw [smul_smul]; congr 1
    calc Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ) * (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ))
        = (Complex.I * Complex.I) * (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2 := by ring
      _ = -((⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  rw [smul_add, hsq, add_assoc, ← add_assoc ((Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • _), ← add_smul,
    show Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ) + Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ) =
      2 * Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ) from by ring,
    ← add_assoc]

private def unitFreqSymbol (n : ℕ) : Symbol n ℂ ℂ 0 :=
  Symbol.ofFrequency (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) contDiff_const fun k ↦ by
    cases k with
    | zero =>
      refine ⟨1, fun ξ ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero]
      simp
    | succ k' =>
      refine ⟨0, fun ξ ↦ ?_⟩
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]
      simp

private lemma quantizeSchwartzValue_unitFreqSymbol {n : ℕ} (v : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (unitFreqSymbol n).coefficient v x = v x := by
  rw [quantizeSchwartzValue_def]
  have hcoeff : ∀ ζ : CoordinateSpace n,
      (unitFreqSymbol n).coefficient (x, (2 * π) • ζ) (𝓕 v ζ) = 𝓕 v ζ := fun ζ ↦ by
    rw [unitFreqSymbol, Symbol.coefficient_ofFrequency]
    simp
  simp_rw [hcoeff]
  rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq]

private lemma divSchrodApply_eq_components' {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (v : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (divSchrodDiffSymbol γ_ext q_ext) v x =
      (-∑ j : Fin n,
          (γ_ext x • lineDeriv ℝ (fun y ↦ lineDeriv ℝ (v : _ → ℂ) y (eVec j)) x (eVec j) +
            (lineDeriv ℝ γ_ext x (eVec j) : ℝ) • lineDeriv ℝ (v : _ → ℂ) x (eVec j))) +
        q_ext x • v x := by
  let U0 := unitFreqSymbol n
  let S0 : Symbol n ℂ ℂ 2 := Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 2) U0
  let S1 : Fin n → Symbol n ℂ ℂ 2 := fun j ↦
    Symbol.inclusion (by norm_num : (1 + 0 : ℝ) ≤ 2) ((freqCoordSymbol j).comp U0)
  let S2 : Fin n → Symbol n ℂ ℂ 2 := fun j ↦
    Symbol.inclusion (by norm_num : (1 + (1 + 0) : ℝ) ≤ 2)
      ((freqCoordSymbol j).comp ((freqCoordSymbol j).comp U0))
  let D_x : Symbol n ℂ ℂ 2 :=
    (-∑ j : Fin n,
        ((γ_ext x : ℂ) • S2 j + ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) • S1 j)) +
      (q_ext x : ℂ) • S0
  have hS0 : quantizeSchwartzValue S0.coefficient v x = v x := by
    have hq : quantizeSchwartzValue S0.coefficient v x =
        quantizeSchwartzValue U0.coefficient v x := by
      rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def]
      congr 2; funext ζ; simp [S0, Symbol.coefficient_inclusion]
    exact hq.trans (quantizeSchwartzValue_unitFreqSymbol v x)
  have hS1 : ∀ j : Fin n, quantizeSchwartzValue (S1 j).coefficient v x =
      lineDeriv ℝ (v : _ → ℂ) x (eVec j) := fun j ↦ by
    have hq : quantizeSchwartzValue (S1 j).coefficient v x =
        quantizeSchwartzValue ((freqCoordSymbol j).comp U0).coefficient v x := by
      rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def]
      congr 2; funext ζ; simp [S1, Symbol.coefficient_inclusion]
    rw [hq, ← quantizeSchwartzValue_lineDerivOp_coord,
      quantizeSchwartzValue_unitFreqSymbol, SchwartzMap.lineDerivOp_apply]
  have hS2 : ∀ j : Fin n, quantizeSchwartzValue (S2 j).coefficient v x =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (v : _ → ℂ) y (eVec j)) x (eVec j) := fun j ↦ by
    have hq : quantizeSchwartzValue (S2 j).coefficient v x =
        quantizeSchwartzValue
          ((freqCoordSymbol j).comp ((freqCoordSymbol j).comp U0)).coefficient v x := by
      rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def]
      congr 2; funext ζ; simp [S2, Symbol.coefficient_inclusion]
    have hld : (fun y ↦ lineDeriv ℝ (v : _ → ℂ) y (eVec j)) =
        ((∂_{eVec j} v : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) :=
      funext fun y ↦ (SchwartzMap.lineDerivOp_apply (eVec j) v y).symm
    rw [hq, ← quantizeSchwartzValue_lineDerivOp_coord,
      ← quantizeSchwartzValue_lineDerivOp_coord,
      quantizeSchwartzValue_unitFreqSymbol, hld, SchwartzMap.lineDerivOp_apply]
  have hD_eval : quantizeSchwartzValue D_x.coefficient v x =
      (-∑ j : Fin n,
          (γ_ext x • lineDeriv ℝ (fun y ↦ lineDeriv ℝ (v : _ → ℂ) y (eVec j)) x (eVec j) +
            (lineDeriv ℝ γ_ext x (eVec j) : ℝ) • lineDeriv ℝ (v : _ → ℂ) x (eVec j))) +
        q_ext x • v x := by
    dsimp only [D_x]
    rw [quantizeSchwartzValue_sym_add_left, quantizeSchwartzValue_sym_neg_left,
      quantizeSchwartzValue_sym_sum_left, quantizeSchwartzValue_sym_smul_left,
      smul_eq_mul, Complex.real_smul, hS0]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quantizeSchwartzValue_sym_add_left, quantizeSchwartzValue_sym_smul_left,
      quantizeSchwartzValue_sym_smul_left, smul_eq_mul, smul_eq_mul,
      Complex.real_smul, Complex.real_smul, hS1 j, hS2 j]
  rw [← hD_eval, quantizeSchwartzValue_def, quantizeSchwartzValue_def]
  congr 2; funext ζ; congr 2
  have hcoeff : ∀ ξ : CoordinateSpace n,
      divSchrodDiffSymbol γ_ext q_ext (x, ξ) = D_x.coefficient (x, ξ) := fun ξ ↦ by
    have hc0 : S0.coefficient (x, ξ) = ContinuousLinearMap.id ℂ ℂ := by
      simp [S0, U0, unitFreqSymbol, Symbol.coefficient_inclusion, Symbol.coefficient_ofFrequency]
    have hc1 : ∀ j : Fin n, (S1 j).coefficient (x, ξ) =
        (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ := fun j ↦ by
      simp [S1, Symbol.coefficient_inclusion, coefficient_freqCoordSymbol,
        U0, unitFreqSymbol, Symbol.coefficient_ofFrequency]
    have hc2 : ∀ j : Fin n, (S2 j).coefficient (x, ξ) =
        (-((⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2)) • ContinuousLinearMap.id ℂ ℂ := fun j ↦ by
      simp only [S2, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
        coefficient_freqCoordSymbol, U0, unitFreqSymbol, Symbol.coefficient_ofFrequency,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
        smul_smul]
      congr 1
      calc Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ) * (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ))
          = (Complex.I * Complex.I) * (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2 := by ring
        _ = -((⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
    rw [divSchrodDiffSymbol_apply]
    dsimp only [D_x]
    simp only [Symbol.coefficient_add, Symbol.coefficient_neg, Symbol.coefficient_sum,
      Symbol.coefficient_smul, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      hc0, hc1, hc2, smul_smul]
    simp_rw [← add_smul, ← Finset.sum_smul, ← neg_smul, ← add_smul]
    congr 1
    have hs : ∑ j : Fin n, (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2 = (‖ξ‖ ^ 2 : ℂ) := by
      rw [← Complex.ofReal_pow, ← sum_inner_eVec_sq' ξ, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_pow]
    simp only [Finset.sum_add_distrib, mul_neg]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hs, Finset.mul_sum]
    have hlin :
        ∑ j : Fin n, Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) =
        ∑ j : Fin n, ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) *
          (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul]; ring
    rw [hlin, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  exact hcoeff ((2 * π) • ζ)

/-- Compact spatial support of the Schwartz quantization `quantizeSchwartz b hb u`. -/
theorem hasCompactSupport_quantizeSchwartz {n : ℕ} {m : ℝ} (b : Symbol n ℂ ℂ m)
    (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, ℂ)) :
    HasCompactSupport (quantizeSchwartz b hb u : CoordinateSpace n → ℂ) := by
  have h : (quantizeSchwartz b hb u : CoordinateSpace n → ℂ) =
      quantizeSchwartzValue b.coefficient u := funext (quantizeSchwartz_apply b hb u)
  exact h ▸ hb.hasCompactSupport_quantizeSchwartzValue u

/-- Exact symbolic action of the divergence-Schrödinger differential operator
`divSchrodApplySchwartz γ_ext q_ext` on `Op(b) u` via the first three `sharpTerm`s. -/
theorem divSchrodApplySchwartz_quantizeSchwartzValue_eq {n : ℕ} {m : ℝ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (b : Symbol n ℂ ℂ m) (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    divSchrodApplySchwartz γ_ext q_ext hγ hq (quantizeSchwartz b hb u)
        (hasCompactSupport_quantizeSchwartz b hb u) x =
      quantizeSchwartzValue
        (∑ k ∈ Finset.range 3,
          Symbol.inclusion (sub_le_self (2 + m) (Nat.cast_nonneg k))
            ((divSchrodClassical γ_ext q_ext hγ hq).toSymbol.sharpTerm b k)).coefficient
        u x := by
  let w := quantizeSchwartz b hb u
  rw [divSchrodApplySchwartz_apply, divSchrodApply_eq_components' γ_ext q_ext w x]
  have hw_eq : (w : CoordinateSpace n → ℂ) = quantizeSchwartzValue b.coefficient u :=
    funext fun y ↦ quantizeSchwartz_apply b hb u y
  have h0 : w x = quantizeSchwartzValue b.coefficient u x := quantizeSchwartz_apply b hb u x
  have h1 : ∀ j : Fin n, lineDeriv ℝ (w : CoordinateSpace n → ℂ) x (eVec j) =
      quantizeSchwartzValue (firstDerivSymbol b j).coefficient u x := fun j ↦ by
    rw [hw_eq, lineDeriv_quantizeSchwartzValue_eq b j u x]
  have h2 : ∀ j : Fin n,
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (w : CoordinateSpace n → ℂ) y (eVec j)) x (eVec j) =
      quantizeSchwartzValue (firstDerivSymbol (firstDerivSymbol b j) j).coefficient u x :=
    fun j ↦ by
    have hld : (fun y ↦ lineDeriv ℝ (w : CoordinateSpace n → ℂ) y (eVec j)) =
        quantizeSchwartzValue (firstDerivSymbol b j).coefficient u := funext fun y ↦ by
      rw [hw_eq, lineDeriv_quantizeSchwartzValue_eq b j u y]
    rw [hld, lineDeriv_quantizeSchwartzValue_eq]
  rw [h0]
  simp_rw [h1, h2]
  let a₀ : Fin n → Symbol n ℂ ℂ (2 + m) := fun j ↦
    Symbol.inclusion (by linarith : m + 1 ≤ 2 + m) (firstDerivSymbol b j)
  let a₁ : Fin n → Symbol n ℂ ℂ (2 + m) := fun j ↦
    Symbol.inclusion (by linarith : m + 1 + 1 ≤ 2 + m) (firstDerivSymbol (firstDerivSymbol b j) j)
  let b_inc : Symbol n ℂ ℂ (2 + m) := Symbol.inclusion (by linarith : m ≤ 2 + m) b
  let T_sym : Symbol n ℂ ℂ (2 + m) :=
    (-∑ j : Fin n,
        ((γ_ext x : ℂ) • a₁ j + ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) • a₀ j)) +
      (q_ext x : ℂ) • b_inc
  have hT_quant :
      (-∑ j : Fin n,
          (γ_ext x • quantizeSchwartzValue (firstDerivSymbol (firstDerivSymbol b j) j).coefficient
            u x +
          (lineDeriv ℝ γ_ext x (eVec j) : ℝ) •
            quantizeSchwartzValue (firstDerivSymbol b j).coefficient u x)) +
        q_ext x • quantizeSchwartzValue b.coefficient u x =
      quantizeSchwartzValue T_sym.coefficient u x := by
    dsimp only [T_sym]
    rw [quantizeSchwartzValue_sym_add_left, quantizeSchwartzValue_sym_neg_left,
      quantizeSchwartzValue_sym_sum_left, quantizeSchwartzValue_sym_smul_left,
      smul_eq_mul, Complex.real_smul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [quantizeSchwartzValue_sym_add_left, quantizeSchwartzValue_sym_smul_left,
        quantizeSchwartzValue_sym_smul_left, smul_eq_mul, smul_eq_mul,
        Complex.real_smul, Complex.real_smul]
      simp [a₀, a₁, Symbol.coefficient_inclusion]
    · simp [b_inc, Symbol.coefficient_inclusion]
  rw [hT_quant, quantizeSchwartzValue_def, quantizeSchwartzValue_def]
  congr 2; funext ζ; congr 2
  have hcoeff : ∀ ξ : CoordinateSpace n,
      T_sym.coefficient (x, ξ) =
        (∑ k ∈ Finset.range 3,
          Symbol.inclusion (sub_le_self (2 + m) (Nat.cast_nonneg k))
            ((divSchrodClassical γ_ext q_ext hγ hq).toSymbol.sharpTerm b k)).coefficient (x, ξ) :=
    fun ξ ↦ by
    rw [Symbol.coefficient_sum, Finset.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Symbol.coefficient_inclusion, Symbol.coefficient_inclusion,
      Symbol.coefficient_inclusion, divSchrod_sharpTerm_zero_coeff hγ hq b x ξ,
      divSchrod_sharpTerm_one_coeff hγ hq b x ξ, divSchrod_sharpTerm_two_coeff hγ hq b x ξ]
    dsimp only [T_sym, a₁, a₀, b_inc]
    simp only [Symbol.coefficient_add, Symbol.coefficient_neg, Symbol.coefficient_sum,
      Symbol.coefficient_smul, Symbol.coefficient_inclusion, Pi.add_apply, Pi.neg_apply,
      Finset.sum_apply, Pi.smul_apply]
    have hsplit : ∀ j : Fin n,
        (γ_ext x : ℂ) • (firstDerivSymbol (firstDerivSymbol b j) j).coefficient (x, ξ) +
          ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) • (firstDerivSymbol b j).coefficient (x, ξ) =
        (((-(γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2) +
          Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)) •
            b.coefficient (x, ξ)) +
          ((2 * Complex.I * (γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) +
            ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) •
              TauCeti.coordinateDeriv [j] (fun y ↦ b.coefficient (y, ξ)) x) +
          (γ_ext x : ℂ) • TauCeti.coordinateDeriv [j, j] (fun y ↦ b.coefficient (y, ξ)) x :=
      fun j ↦ by
      rw [secondDerivSymbol_coeff, firstDerivSymbol_coeff]
      simp only [smul_add, smul_smul]
      have hrearr : ∀ x1 y1 z1 x2 y2 : ℂ →L[ℂ] ℂ,
          ((x1 + y1 + z1) + (x2 + y2)) = (x1 + x2) + (y1 + y2) + z1 := fun _ _ _ _ _ ↦ by abel
      rw [hrearr, ← add_smul, ← add_smul]
      congr 2 <;> congr 1 <;> (push_cast; ring)
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, neg_add, neg_add, ← neg_smul,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    have h0' : -(∑ j : Fin n, (-(γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2 +
          Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ))) +
        (q_ext x : ℂ) =
        (((γ_ext x * ‖ξ‖ ^ 2 + q_ext x : ℝ) : ℂ) -
          Complex.I * ∑ j : Fin n,
            ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)) := by
      have hs : ∑ j : Fin n, (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2 = (‖ξ‖ ^ 2 : ℂ) := by
        rw [← Complex.ofReal_pow, ← sum_inner_eVec_sq' ξ, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.ofReal_pow]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    have h1' : ∑ j : Fin n, -((2 * Complex.I * (γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) +
          ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) •
          TauCeti.coordinateDeriv [j] (fun y ↦ b.coefficient (y, ξ)) x) =
        ∑ j : Fin n, (-2 * Complex.I * (γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) -
          ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) •
          TauCeti.coordinateDeriv [j] (fun y ↦ b.coefficient (y, ξ)) x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← neg_smul]; congr 1; ring
    have hrearr :
        (∑ j : Fin n, -((-(γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2 +
          Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)))) •
            b.coefficient (x, ξ) +
          ∑ j : Fin n, -((2 * Complex.I * (γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) +
            ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) •
              TauCeti.coordinateDeriv [j] (fun y ↦ b.coefficient (y, ξ)) x) +
          -∑ j : Fin n, (γ_ext x : ℂ) •
              TauCeti.coordinateDeriv [j, j] (fun y ↦ b.coefficient (y, ξ)) x +
          (q_ext x : ℂ) • b.coefficient (x, ξ) =
        (((-(∑ j : Fin n, (-(γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2 +
          Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)))) +
            (q_ext x : ℂ)) • b.coefficient (x, ξ)) +
          (∑ j : Fin n, -((2 * Complex.I * (γ_ext x : ℂ) * (⟪ξ, eVec j⟫_ℝ : ℂ) +
            ((lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ)) •
              TauCeti.coordinateDeriv [j] (fun y ↦ b.coefficient (y, ξ)) x)) +
          -(γ_ext x : ℂ) • ∑ j : Fin n,
              TauCeti.coordinateDeriv [j, j] (fun y ↦ b.coefficient (y, ξ)) x := by
      rw [Finset.sum_neg_distrib, add_smul, ← Finset.smul_sum]
      simp only [neg_smul]
      abel
    rw [hrearr, h0', h1']
  exact hcoeff ((2 * π) • ζ)

end Papers.arxiv_2605_20004
