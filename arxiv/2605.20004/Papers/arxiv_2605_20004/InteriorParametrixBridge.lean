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

public import Papers.arxiv_2605_20004.BorelWeakExpectation
public import Papers.arxiv_2605_20004.InteriorLocalizedSymbols
public import Papers.arxiv_2605_20004.UniformLeftInverseBound

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Parametrix-to-Interior-Symbol Bridges for Deterministic and Averaged Green's Operators

Cutoff right-sharp localization helpers, divergence-Schrödinger Schwartz action congruence lemmas,
complexified weak-expectation Fubini bridges, uniform conductivity Green's operator norm bounds,
and deterministic/averaged parametrix bridges to `HasInteriorRightSymbol` and
`interiorSymbolCoeff` in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several
inverse problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `interiorSymbolCoeff_cast`, `smoothNonnegPotential_zero_eval`,
  `divSchrodApplySchwartz_congr_of_eventuallyEq`, `divSchrodApplySchwartz_smoothExt_one_left`,
  `divSchrodApplySchwartz_smoothExt_zero_right`: canonical coefficient congruence and local
  differential operator congruences.
* `conductivityGreen_norm_bound`, `inner_operator_integrable_of_bound`: uniform operator-norm
  and weak-integrability helpers.
* `hasInteriorRightSymbol_det_of_cnBoundsOn`, `interiorSymbolCoeff_det_of_cnBoundsOn`:
  deterministic `HasInteriorRightSymbol` and `rightInvExpansion` bridge.
* `hasInteriorRightSymbol_weakExp_of_cnBoundsOn`,
  `integrable_and_interiorSymbolCoeff_weakExp_of_cnBoundsOn`: averaged operator
  `HasInteriorRightSymbol`, coefficient Bochner integrability, and termwise expectation commutation.

## Source correspondence

* `\label{prop:averaged-G-well-defined}`, `\label{prop:conductivity-principal-symbol}`: uniform
  interior parametrix bridge and termwise symbol averaging infrastructure.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory
open Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv Matrix NNReal Real RealInnerProductSpace SchwartzMap

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
private local instance (priority := 2000) instNormedSpaceW1p0Bridge {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} : NormedSpace ℝ (W1p0 volume Ω 2) :=
  W1p0.instInnerProductSpace.toNormedSpace

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Right-Sharp Cutoff Localization and Canonical Coefficient Helpers -/

section CutoffAndCoeffHelpers

private lemma quantizeSobolev_eq_of_symbol_eq_bridge {n : ℕ} {d : ℝ} {a b : Symbol n ℂ ℂ d}
    (h : a = b) (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeSobolev ha s = b.quantizeSobolev hb s := by
  subst h
  rfl

/-- Right sharp composition of a classical symbol of order `-2` with a smooth interior cutoff
`ψ ∈ 𝓓(Ω, ℝ)`. -/
def rightSharpCutoff {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (b : ClassicalSymbol n ℂ ℂ (-2)) (ψ : 𝓓(Ω, ℝ)) : ClassicalSymbol n ℂ ℂ (-2) :=
  ClassicalSymbol.inclusion 0 (by norm_num : (-2 : ℝ) + 0 = -2 - (0 : ℕ))
    (b.sharp (ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC ψ))
      (hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC ψ))

/-- `rightSharpCutoff b ψ` inherits compact spatial support from `b`. -/
theorem hasCompactSpatialSupport_rightSharpCutoff {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (b : ClassicalSymbol n ℂ ℂ (-2)) (hb : b.toSymbol.HasCompactSpatialSupport)
    (ψ : 𝓓(Ω, ℝ)) : (rightSharpCutoff b ψ).toSymbol.HasCompactSpatialSupport := by
  dsimp only [rightSharpCutoff]
  rw [ClassicalSymbol.toSymbol_inclusion]
  exact (hasCompactSpatialSupport_sharp_testToSchwartzC b hb ψ).inclusion _

/-- `rightSharpCutoff b ψ` vanishes spatially outside any set `K` where `b` vanishes. -/
theorem coefficient_rightSharpCutoff_eq_zero_of_notMem {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (b : ClassicalSymbol n ℂ ℂ (-2)) (ψ : 𝓓(Ω, ℝ))
    {K : Set (CoordinateSpace n)} (hbK : ∀ x ∉ K, ∀ ξ, b.toSymbol.coefficient (x, ξ) = 0)
    {x : CoordinateSpace n} (hx : x ∉ K) (ξ : CoordinateSpace n) :
    (rightSharpCutoff b ψ).toSymbol.coefficient (x, ξ) = 0 := by
  dsimp only [rightSharpCutoff]
  rw [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
    ClassicalSymbol.toSymbol_sharp]
  exact coefficient_sharp_eq_zero_of_notMem
    (hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC ψ) hbK hx ξ

/-- Exact quantization identity for `rightSharpCutoff b ψ` on `H⁰`. -/
theorem inclusion_quantizeSobolev_rightSharpCutoff {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (b : ClassicalSymbol n ℂ ℂ (-2))
    (hb : b.toSymbol.HasCompactSpatialSupport) (ψ : 𝓓(Ω, ℝ)) :
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        (rightSharpCutoff b ψ).toSymbol.quantizeSobolev
          (hasCompactSpatialSupport_rightSharpCutoff b hb ψ) 0 =
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        b.toSymbol.quantizeSobolev hb 0) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) := by
  rw [quantizeSobolev_comp_smulLeftCLM_testToSchwartzC' (by norm_num : (-2 : ℝ) ≤ 0) b hb ψ]
  ext u : 1
  simp only [rightSharpCutoff, ContinuousLinearMap.comp_apply]
  rw [quantizeSobolev_eq_of_symbol_eq_bridge (ClassicalSymbol.toSymbol_inclusion 0 _ _)
      (hasCompactSpatialSupport_rightSharpCutoff b hb ψ)
      ((hasCompactSpatialSupport_sharp_testToSchwartzC b hb ψ).inclusion _) 0,
    Symbol.quantizeSobolev_inclusion _ (hasCompactSpatialSupport_sharp_testToSchwartzC b hb ψ)
      ((hasCompactSpatialSupport_sharp_testToSchwartzC b hb ψ).inclusion _) 0,
    ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_inclusion]

/-- Homogeneous terms of `rightSharpCutoff b ψ` agree with those of `b` wherever `ψ = 1` near
`x₀`. -/
theorem term_rightSharpCutoff_eq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (b : ClassicalSymbol n ℂ ℂ (-2)) (ψ : 𝓓(Ω, ℝ))
    {x₀ ξ : CoordinateSpace n} (hξ : ξ ≠ 0) (hψ : ∀ᶠ y in 𝓝 x₀, ψ y = 1) (j : ℕ) :
    ((rightSharpCutoff b ψ).term j).coefficient (x₀, ξ) = (b.term j).coefficient (x₀, ξ) := by
  dsimp only [rightSharpCutoff]
  rw [ClassicalSymbol.term_inclusion]
  split_ifs with h
  · rw [HomogeneousSymbol.coefficient_castDegree, Nat.sub_zero]
    exact quantizeSobolev_sharp_ofSpatialSchwartz_eq_term b ψ
      (hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC ψ) hξ hψ j
  · exact absurd (Nat.zero_le j) h

/-- Congruence of `interiorSymbolCoeff` across operator equalities and order-bound proofs. -/
theorem interiorSymbolCoeff_cast {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm₁ hm₂ : m ≤ 0} (hT : T₁ = T₂)
    (h₁ : HasInteriorRightSymbol Ω T₁ m hm₁) (h₂ : HasInteriorRightSymbol Ω T₂ m hm₂)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff h₁ j x ξ = interiorSymbolCoeff h₂ j x ξ := by
  subst hT
  exact interiorSymbolCoeff_congr h₁ h₂ j x ξ

/-- The zero potential `0 : SmoothNonnegPotential Ω` has identically zero ambient evaluation. -/
theorem smoothNonnegPotential_zero_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)} :
    (0 : SmoothNonnegPotential Ω).eval = (0 : CoordinateSpace n → ℝ) := by
  funext x
  rw [SmoothNonnegPotential.eval_eq_toSmooth_eval]
  by_cases hx : x ∈ closure (Ω : Set (CoordinateSpace n))
  · simp [SmoothOnClosure.eval_of_mem_closure _ hx]
  · exact SmoothOnClosure.eval_of_notMem_closure _ hx

/-- Pull evaluation at `1 : ℂ` inside a list sum of `•`-scaled `PureFreqHomog` operators. -/
theorem list_map_smul_coefficient_sum_apply_one {α : Type*} {n : ℕ} {d : ℝ}
    (c : α → ℂ) (f : α → PureFreqHomog n d) (x ξ : CoordinateSpace n) (l : List α) :
    (l.map fun a ↦ c a • (f a).sym.coefficient (x, ξ)).sum 1 =
      (l.map fun a ↦ c a * (f a).sym.coefficient (x, ξ) 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul, ih]

private lemma sepParamHomogTerm_eval_eq_rightInvExpansion {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (j : ℕ) {x : CoordinateSpace n} (hx_η : η x = 1) (ξ : CoordinateSpace n) :
    (sepParamHomogTerm f η j).coefficient (x, ξ) 1 =
      ((rightInvExpansion n j).map fun pr ↦
        (((f pr.1).eval x : ℝ) : ℂ) * pr.2.sym.coefficient (x, ξ) 1).sum := by
  rw [coefficient_sepParamHomogTerm,
    list_map_smul_coefficient_sum_apply_one (fun pr ↦ (mulSmoothSchwartz (f pr.1) η x : ℂ))
      Prod.snd]
  congr 1
  refine List.map_congr_left fun pr _ ↦ ?_
  simp [mulSmoothSchwartz_apply, hx_η]

end CutoffAndCoeffHelpers

/-! ### 2. Congruence of `divSchrodApplySchwartz` and Weak Complexification -/

section DivSchrodCongruenceAndWeakExp

private def dsOrders (n : ℕ) : DivSchrodIdx n → ℕ
  | Sum.inl _ => 2
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ()) => 0

private def dsDirs {n : ℕ} : ∀ i : DivSchrodIdx n, Fin (dsOrders n i) → CoordinateSpace n
  | Sum.inl j, _ => eVec j
  | Sum.inr (Sum.inl j), _ => eVec j
  | Sum.inr (Sum.inr ()), i => Fin.elim0 i

private def dsCoeffs {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ) :
    DivSchrodIdx n → CoordinateSpace n → ℂ →L[ℂ] ℂ
  | Sum.inl _, x => ((-(γ_ext x) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | Sum.inr (Sum.inl j), x =>
      ((-lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | Sum.inr (Sum.inr ()), x => ((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

private lemma divSchrodDiffSymbol_eq_differentialSymbol {n : ℕ}
    (γ_ext q_ext : CoordinateSpace n → ℝ) :
    divSchrodDiffSymbol γ_ext q_ext =
      differentialSymbol Finset.univ dsDirs (dsCoeffs γ_ext q_ext) := by
  funext ⟨x, ξ⟩
  rw [divSchrodDiffSymbol_apply, differentialSymbol_eq_sum_pow_mul]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have h1 : (∑ j : Fin n,
      (Complex.I ^ dsOrders n (Sum.inl j) * ∏ l, (⟪ξ, dsDirs (Sum.inl j) l⟫_ℝ : ℂ)) •
        dsCoeffs γ_ext q_ext (Sum.inl j) x) =
      ((γ_ext x * ‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    have h1j : ∀ j : Fin n,
        (Complex.I ^ dsOrders n (Sum.inl j) * ∏ l, (⟪ξ, dsDirs (Sum.inl j) l⟫_ℝ : ℂ)) •
          dsCoeffs γ_ext q_ext (Sum.inl j) x =
        ((γ_ext x * ⟪ξ, eVec j⟫_ℝ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := fun j ↦ by
      change (Complex.I ^ 2 * ∏ _l : Fin 2, (⟪ξ, eVec j⟫_ℝ : ℂ)) •
        (((-γ_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) = _
      simp only [Fin.prod_univ_two, Complex.I_sq, smul_smul, Complex.ofReal_neg]
      congr 1; push_cast; ring
    have hsum : ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
      have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner ξ ξ
      simp only [EuclideanSpace.basisFun_apply] at h
      calc ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ ^ 2
          = ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ * ⟪eVec j, ξ⟫_ℝ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (eVec j) ξ, sq]
        _ = ⟪ξ, ξ⟫_ℝ := h
        _ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ
    rw [Finset.sum_congr rfl fun j _ ↦ h1j j, ← Finset.sum_smul]
    congr 1
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, hsum]
  have h2 : (∑ j : Fin n,
      (Complex.I ^ dsOrders n (Sum.inr (Sum.inl j)) *
        ∏ l, (⟪ξ, dsDirs (Sum.inr (Sum.inl j)) l⟫_ℝ : ℂ)) •
        dsCoeffs γ_ext q_ext (Sum.inr (Sum.inl j)) x) =
      (-(Complex.I * ∑ j : Fin n,
          ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ))) •
        ContinuousLinearMap.id ℂ ℂ := by
    have h2j : ∀ j : Fin n,
        (Complex.I ^ dsOrders n (Sum.inr (Sum.inl j)) *
          ∏ l, (⟪ξ, dsDirs (Sum.inr (Sum.inl j)) l⟫_ℝ : ℂ)) •
          dsCoeffs γ_ext q_ext (Sum.inr (Sum.inl j)) x =
        (-(Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ))) •
          ContinuousLinearMap.id ℂ ℂ := fun j ↦ by
      change (Complex.I ^ 1 * ∏ _l : Fin 1, (⟪ξ, eVec j⟫_ℝ : ℂ)) •
        (((-lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) = _
      simp_rw [Fin.prod_univ_one, pow_one, smul_smul, Complex.ofReal_neg, mul_neg]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun j _ ↦ h2j j, ← Finset.sum_smul]
    congr 1
    simp_rw [Finset.sum_neg_distrib, Finset.mul_sum]
  have h3 : (Complex.I ^ dsOrders n (Sum.inr (Sum.inr default)) *
      ∏ l, (⟪ξ, dsDirs (Sum.inr (Sum.inr default)) l⟫_ℝ : ℂ)) •
      dsCoeffs γ_ext q_ext (Sum.inr (Sum.inr default)) x =
      ((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    change (Complex.I ^ 0 * ∏ l : Fin 0, (⟪ξ, Fin.elim0 l⟫_ℝ : ℂ)) •
      (((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) = _
    simp
  rw [h1, h2, h3, ← add_smul, ← add_smul]
  congr 1; push_cast; ring

/-- `divSchrodApplySchwartz` depends only on the germs of `γ_ext` and `q_ext` on `tsupport u`. -/
theorem divSchrodApplySchwartz_congr_of_eventuallyEq {n : ℕ}
    {γ₁ γ₂ q₁ q₂ : CoordinateSpace n → ℝ}
    (hγ₁ : ContDiff ℝ ∞ γ₁) (hγ₂ : ContDiff ℝ ∞ γ₂)
    (hq₁ : ContDiff ℝ ∞ q₁) (hq₂ : ContDiff ℝ ∞ q₂)
    {u : 𝓢(CoordinateSpace n, ℂ)} (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (hγ_ev : ∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), γ₁ =ᶠ[𝓝 x] γ₂)
    (hq_ev : ∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), q₁ =ᶠ[𝓝 x] q₂) :
    divSchrodApplySchwartz γ₁ q₁ hγ₁ hq₁ u hu =
      divSchrodApplySchwartz γ₂ q₂ hγ₂ hq₂ u hu := by
  ext x
  rw [divSchrodApplySchwartz_apply, divSchrodApplySchwartz_apply,
    divSchrodDiffSymbol_eq_differentialSymbol, divSchrodDiffSymbol_eq_differentialSymbol,
    TauCeti.quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv,
    TauCeti.quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ tsupport (u : CoordinateSpace n → ℂ)
  · congr 1
    cases i with
    | inl j => simp [dsCoeffs, (hγ_ev x hx).self_of_nhds]
    | inr i' => cases i' with
      | inl j =>
        have hd1 : DifferentiableAt ℝ γ₁ x := hγ₁.differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ γ₂ x := hγ₂.differentiable (by simp) x
        simp [dsCoeffs, hd1.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv, (hγ_ev x hx).fderiv_eq]
      | inr u' => simp [dsCoeffs, (hq_ev x hx).self_of_nhds]
  · have hzero : (u : CoordinateSpace n → ℂ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfderiv0 : iteratedFDeriv ℝ (dsOrders n i) (u : CoordinateSpace n → ℂ) x = 0 := by
      rw [(hzero.iteratedFDeriv ℝ (dsOrders n i)).self_of_nhds]
      simp
    simp [hfderiv0]

/-- Replace `smoothExtConductivity 1 η_ext` by `fun _ ↦ 1` inside `divSchrodApplySchwartz` for
compactly supported Schwartz functions `u` inside `Ω` with `η_ext = 1` near `tsupport u`. -/
theorem divSchrodApplySchwartz_smoothExt_one_left {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η_ext : 𝓓(Ω, ℝ)) (q_ext : CoordinateSpace n → ℝ) (hq : ContDiff ℝ ∞ q_ext)
    {u : 𝓢(CoordinateSpace n, ℂ)} (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)))
    (hη : ∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η_ext y = 1) :
    divSchrodApplySchwartz (smoothExtConductivity (1 : SmoothPosConductivity Ω) η_ext) q_ext
        (contDiff_smoothExtConductivity 1 η_ext) hq u hu =
      divSchrodApplySchwartz (fun _ ↦ 1) q_ext contDiff_const hq u hu := by
  refine divSchrodApplySchwartz_congr_of_eventuallyEq _ contDiff_const hq hq hu (fun x hx ↦ ?_)
    (fun _ _ ↦ EventuallyEq.rfl)
  filter_upwards [Ω.isOpen.mem_nhds (huΩ hx),
    smoothExtConductivity_eventuallyEq (1 : SmoothPosConductivity Ω) (hη x hx)] with y hyΩ hy_eq
  rw [hy_eq, SmoothPosConductivity.eval_of_mem _ hyΩ, SmoothPosConductivity.one_apply]

/-- Replace `smoothExtPotential 0 η_ext` by `fun _ ↦ 0` inside `divSchrodApplySchwartz` for
compactly supported Schwartz functions `u` inside `Ω` with `η_ext = 1` near `tsupport u`. -/
theorem divSchrodApplySchwartz_smoothExt_zero_right {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ_ext : CoordinateSpace n → ℝ) (hγ : ContDiff ℝ ∞ γ_ext) (η_ext : 𝓓(Ω, ℝ))
    {u : 𝓢(CoordinateSpace n, ℂ)} (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (hη : ∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η_ext y = 1) :
    divSchrodApplySchwartz γ_ext (smoothExtPotential (0 : SmoothNonnegPotential Ω) η_ext)
        hγ (contDiff_smoothExtPotential 0 η_ext) u hu =
      divSchrodApplySchwartz γ_ext (fun _ ↦ 0) hγ contDiff_const u hu := by
  refine divSchrodApplySchwartz_congr_of_eventuallyEq hγ hγ _ contDiff_const hu
    (fun _ _ ↦ EventuallyEq.rfl) fun x hx ↦ ?_
  filter_upwards [smoothExtPotential_eventuallyEq (0 : SmoothNonnegPotential Ω) (hη x hx)] with y hy
  rw [hy, smoothNonnegPotential_zero_eval, Pi.zero_apply]

private lemma inner_extendZeroLp_left {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (f : L2Space Ω) (w : Lp ℝ 2 (volume : Measure (CoordinateSpace n))) :
    ⟪extendZeroLp Ω 2 f, w⟫_ℝ = ⟪f, restrictLp Ω 2 w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun x ↦ ⟪(extendZeroLp Ω 2 f : CoordinateSpace n → ℝ) x, w x⟫_ℝ) =ᵐ[volume]
      (Ω : Set (CoordinateSpace n)).indicator (fun x ↦ ⟪f x, w x⟫_ℝ) := by
    filter_upwards [coeFn_extendZeroLp Ω 2 f] with x hx
    by_cases hxΩ : x ∈ (Ω : Set (CoordinateSpace n)) <;> simp [hx, hxΩ]
  have h2 : (fun x ↦ ⟪f x, w x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set (CoordinateSpace n))]
      (fun x ↦ ⟪f x, (restrictLp Ω 2 w : CoordinateSpace n → ℝ) x⟫_ℝ) := by
    filter_upwards [coeFn_restrictLp Ω 2 w] with x hx
    rw [hx]
  rw [integral_congr_ae h1, MeasureTheory.integral_indicator Ω.isOpen.measurableSet,
    integral_congr_ae h2]

/-- Decomposition of the complex `H⁰` inner product of `extendComplexOp Ω S u` with `v` into real
`L²(Ω)` inner products. -/
theorem inner_extendComplexOp_eq {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (S : L2Space Ω →L[ℝ] L2Space Ω) (u v : H^{0}(CoordinateSpace n, ℂ)) :
    inner ℂ (extendComplexOp Ω S u) v =
      ((⟪S (restrictLp Ω 2 (Complex.reCLM.compLp u.toLp)),
          restrictLp Ω 2 (Complex.reCLM.compLp v.toLp)⟫_ℝ +
        ⟪S (restrictLp Ω 2 (Complex.imCLM.compLp u.toLp)),
          restrictLp Ω 2 (Complex.imCLM.compLp v.toLp)⟫_ℝ : ℝ) : ℂ) +
        Complex.I *
          ((⟪S (restrictLp Ω 2 (Complex.reCLM.compLp u.toLp)),
              restrictLp Ω 2 (Complex.imCLM.compLp v.toLp)⟫_ℝ -
            ⟪S (restrictLp Ω 2 (Complex.imCLM.compLp u.toLp)),
              restrictLp Ω 2 (Complex.reCLM.compLp v.toLp)⟫_ℝ : ℝ) : ℂ) := by
  have hinner : ∀ (a₁ a₂ b₁ b₂ : Lp ℝ 2 (volume : Measure (CoordinateSpace n))),
      inner ℂ (Complex.ofRealCLM.compLp a₁ + Complex.I • Complex.ofRealCLM.compLp a₂)
        (Complex.ofRealCLM.compLp b₁ + Complex.I • Complex.ofRealCLM.compLp b₂) =
        ((⟪a₁, b₁⟫_ℝ + ⟪a₂, b₂⟫_ℝ : ℝ) : ℂ) +
          Complex.I * ((⟪a₁, b₂⟫_ℝ - ⟪a₂, b₁⟫_ℝ : ℝ) : ℂ) := fun a₁ a₂ b₁ b₂ ↦ by
    have hsplit : ∀ (p q : Lp ℝ 2 (volume : Measure (CoordinateSpace n))),
        inner ℂ (Complex.ofRealCLM.compLp p) (Complex.ofRealCLM.compLp q) = (⟪p, q⟫_ℝ : ℂ) :=
      fun p q ↦ by
        rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [Complex.ofRealCLM.coeFn_compLp p,
          Complex.ofRealCLM.coeFn_compLp q] with x hp hq
        simp [hp, hq, mul_comm]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hsplit, hsplit, hsplit, hsplit]
    simp only [Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hv : v.toLp = Complex.ofRealCLM.compLp (Complex.reCLM.compLp v.toLp) +
      Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp v.toLp) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp v.toLp))
      (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp v.toLp)),
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp v.toLp),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp v.toLp)),
      Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp v.toLp),
      Complex.reCLM.coeFn_compLp v.toLp, Complex.imCLM.coeFn_compLp v.toLp] with
        x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, h5, h6]
    apply Complex.ext <;> simp
  rw [← BesselPotentialSpace.inner_toLp_toLp, extendComplexOp_toLp]
  nth_rw 1 [hv]
  rw [hinner, inner_extendZeroLp_left, inner_extendZeroLp_left, inner_extendZeroLp_left,
    inner_extendZeroLp_left]

private lemma integrable_and_bilin_weakExp_aux {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {T : 𝒳 → L2Space Ω →L[ℝ] L2Space Ω} (E : L2Space Ω →L[ℝ] L2Space Ω)
    (hE : ∀ a b : L2Space Ω, ⟪E a, b⟫_ℝ = ∫ s, ⟪T s a, b⟫_ℝ ∂μ)
    (hint : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪T s a, b⟫_ℝ) μ)
    (u₁ u₂ v₁ v₂ : L2Space Ω) :
    Integrable (fun s ↦ ((⟪T s u₁, v₁⟫_ℝ + ⟪T s u₂, v₂⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪T s u₁, v₂⟫_ℝ - ⟪T s u₂, v₁⟫_ℝ : ℝ) : ℂ)) μ ∧
      ((⟪E u₁, v₁⟫_ℝ + ⟪E u₂, v₂⟫_ℝ : ℝ) : ℂ) +
          Complex.I * ((⟪E u₁, v₂⟫_ℝ - ⟪E u₂, v₁⟫_ℝ : ℝ) : ℂ) =
        ∫ s, (((⟪T s u₁, v₁⟫_ℝ + ⟪T s u₂, v₂⟫_ℝ : ℝ) : ℂ) +
          Complex.I * ((⟪T s u₁, v₂⟫_ℝ - ⟪T s u₂, v₁⟫_ℝ : ℝ) : ℂ)) ∂μ := by
  have hi11 : Integrable (fun s ↦ (⟪T s u₁, v₁⟫_ℝ : ℂ)) μ := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp (hint u₁ v₁)
  have hi22 : Integrable (fun s ↦ (⟪T s u₂, v₂⟫_ℝ : ℂ)) μ := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp (hint u₂ v₂)
  have hi12 : Integrable (fun s ↦ (⟪T s u₁, v₂⟫_ℝ : ℂ)) μ := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp (hint u₁ v₂)
  have hi21 : Integrable (fun s ↦ (⟪T s u₂, v₁⟫_ℝ : ℂ)) μ := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp (hint u₂ v₁)
  have hI_re : Integrable (fun s ↦ (⟪T s u₁, v₁⟫_ℝ : ℂ) + (⟪T s u₂, v₂⟫_ℝ : ℂ)) μ :=
    hi11.add hi22
  have hI_im : Integrable
      (fun s ↦ Complex.I * ((⟪T s u₁, v₂⟫_ℝ : ℂ) - (⟪T s u₂, v₁⟫_ℝ : ℂ))) μ :=
    (hi12.sub hi21).const_mul Complex.I
  have hE11 : (⟪E u₁, v₁⟫_ℝ : ℂ) = ∫ s, (⟪T s u₁, v₁⟫_ℝ : ℂ) ∂μ := by
    rw [hE]; simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm (hint u₁ v₁)).symm
  have hE22 : (⟪E u₂, v₂⟫_ℝ : ℂ) = ∫ s, (⟪T s u₂, v₂⟫_ℝ : ℂ) ∂μ := by
    rw [hE]; simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm (hint u₂ v₂)).symm
  have hE12 : (⟪E u₁, v₂⟫_ℝ : ℂ) = ∫ s, (⟪T s u₁, v₂⟫_ℝ : ℂ) ∂μ := by
    rw [hE]; simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm (hint u₁ v₂)).symm
  have hE21 : (⟪E u₂, v₁⟫_ℝ : ℂ) = ∫ s, (⟪T s u₂, v₁⟫_ℝ : ℂ) ∂μ := by
    rw [hE]; simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm (hint u₂ v₁)).symm
  simp only [Complex.ofReal_add, Complex.ofReal_sub]
  refine ⟨hI_re.add hI_im, ?_⟩
  rw [integral_add hI_re hI_im, integral_add hi11 hi22, integral_const_mul, integral_sub hi12 hi21,
    hE11, hE22, hE12, hE21]

/-- Bochner integrability and weak expectation formula for `extendComplexOp Ω` on `H⁰`. -/
theorem integrable_and_inner_extendComplexOp_weakExp {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {T : 𝒳 → L2Space Ω →L[ℝ] L2Space Ω} (hT : HasWeakHilbertExpectation μ T)
    (hint : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪T s a, b⟫_ℝ) μ)
    (u v : H^{0}(CoordinateSpace n, ℂ)) :
    Integrable (fun s ↦ inner ℂ (extendComplexOp Ω (T s) u) v) μ ∧
      inner ℂ (extendComplexOp Ω (weakHilbertExpectation hT) u) v =
        ∫ s, inner ℂ (extendComplexOp Ω (T s) u) v ∂μ := by
  simp_rw [inner_extendComplexOp_eq]
  exact integrable_and_bilin_weakExp_aux (weakHilbertExpectation hT)
    (inner_weakHilbertExpectation hT) hint
    (restrictLp Ω 2 (Complex.reCLM.compLp u.toLp))
    (restrictLp Ω 2 (Complex.imCLM.compLp u.toLp))
    (restrictLp Ω 2 (Complex.reCLM.compLp v.toLp))
    (restrictLp Ω 2 (Complex.imCLM.compLp v.toLp))

private lemma smulLeftCLM_toBesselPotentialSpaceCLM_bridge {n : ℕ} (s : ℝ)
    (φ ψ : 𝓢(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.smulLeftCLM ℂ (φ : CoordinateSpace n → ℂ) ψ) := by
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  exact TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq ψ

/-- Matrix-element Bochner integrability for uniformly norm-bounded measurable `L²(Ω)` operator
families. -/
theorem inner_operator_integrable_of_bound {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    {T : 𝒳 → L2Space Ω →L[ℝ] L2Space Ω} (hT : Measurable T) {C : ℝ} (hbd : ∀ s, ‖T s‖ ≤ C)
    (a b : L2Space Ω) : Integrable (fun s ↦ ⟪T s a, b⟫_ℝ) μ :=
  (integrable_const (C * (‖a‖ * ‖b‖))).mono'
    (((continuous_inner (E := L2Space Ω)).comp
      (((ContinuousLinearMap.apply ℝ (L2Space Ω) a).continuous).prodMk
        continuous_const)).measurable.comp hT).aestronglyMeasurable
    (.of_forall fun s ↦ (norm_inner_le_norm _ _).trans <|
      ((mul_le_mul_of_nonneg_right ((T s).le_opNorm a) (norm_nonneg b)).trans_eq
        (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_right (hbd s) (by positivity)))

private lemma zeroDrift_coercive_bridge {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {R : ℝ}
    (hR : (Ω : Set (CoordinateSpace n)) ⊆ Metric.ball 0 R)
    (γ : SmoothPosConductivity Ω) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hγ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (CoordinateSpace n)), c₀ ≤ γ.eval x) :
    let P : ℝ := (2 * R) ^ 2 + 1
    ∀ w : W1p0 volume Ω 2, (c₀ / P) * ‖w‖ ^ 2 ≤
      energyFormH1 (fun x ↦ γ.eval x • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
  intro P w
  have hP : 0 < P := by positivity
  have hp : ‖W1p.value (w : W1p volume Ω 2)‖ ≤ (2 * R) * ‖W1p.gradient (w : W1p volume Ω 2)‖ := by
    cases n with
    | zero => exact False.elim (‹NeZero 0›.out rfl)
    | succ d => exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR w.2
  have hlo : ∀ᵐ x ∂volume.restrict (Ω : Set (CoordinateSpace n)), ∀ ξ : CoordinateSpace n,
      c₀ * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ ((γ.eval x • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ.ofLp) :=
    hγ_ae.mono fun _ hx ξ ↦
      ((mul_le_mul_of_nonneg_right hx (sq_nonneg ‖ξ‖)).trans_eq
        (TauCeti.PDE.toQuadraticForm'_smul_one _ ξ).symm).trans_eq
        (Matrix.toQuadraticForm'_apply _ ξ.ofLp)
  have hmem : MemLp (fun x ↦ energyIntegrand (γ.eval x • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0) ⊤
      (volume.restrict (Ω : Set (CoordinateSpace n))) := by
    have htop := γ.memLp_top_eval_of_isBounded hΩ volume
    have htop_ess :
        eLpNormEssSup γ.eval (volume.restrict (Ω : Set (CoordinateSpace n))) ≠ ⊤ := by
      simpa only [eLpNorm_exponent_top htop.aestronglyMeasurable] using htop.eLpNorm_ne_top
    have hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (CoordinateSpace n)),
        ‖γ.eval x‖ ≤ (eLpNorm γ.eval ⊤ (volume.restrict (Ω : Set (CoordinateSpace n)))).toReal :=
      (ae_le_eLpNormEssSup (f := γ.eval) (μ := volume.restrict (Ω : Set _))).mono fun x hx ↦ by
        rw [← toReal_eNorm, eLpNorm_exponent_top htop.aestronglyMeasurable]
        exact (ENNReal.toReal_le_toReal eNorm_ne_top htop_ess).2 hx
    refine memLp_top_of_bound (aestronglyMeasurable_energyIntegrand
      (htop.aestronglyMeasurable.smul_const _) aestronglyMeasurable_const
      aestronglyMeasurable_const)
      ((eLpNorm γ.eval ⊤ (volume.restrict (Ω : Set _))).toReal + 0 + 0) ?_
    filter_upwards [hbound] with x hx
    exact opNorm_energyIntegrand_le_of_bounds ENNReal.toReal_nonneg
      (abs_dotProduct_smul_one_mulVec_le_of_abs_le (by simpa [Real.norm_eq_abs] using hx))
      (by simp) (by simp)
  have key := integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self
    (μ := volume.restrict (Ω : Set _)) (a := fun x ↦ γ.eval x • 1) (c := 0)
    (U := jetField (w : W1p volume Ω 2)) hlo (Eventually.of_forall fun _ ↦ le_rfl)
    ((integrable_norm_jetField_snd_sq _).const_mul c₀)
    (integrable_energyIntegrand_jetField hmem _ _)
  rw [energyFormIntegral_def, ← energyFormH1_def, integral_const_mul,
    integral_norm_jetField_snd_sq_eq_norm_gradient_sq] at key
  have hsq : ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
      (2 * R) ^ 2 * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hp]
  have hwn : ‖w‖ ^ 2 =
      ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 + ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
    rw [← Submodule.norm_coe w, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  refine le_trans ?_ key
  rw [div_mul_eq_mul_div, div_le_iff₀ hP, hwn]
  nlinarith [hc₀, hsq]

/-- Uniform operator-norm bound for `γ.greenOp hΩ` over all `γ` bounded below by `c₀ > 0`. -/
theorem conductivityGreen_norm_bound {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ γ : SmoothPosConductivity Ω,
      (∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ x) → ‖γ.greenOp hΩ‖ ≤ C := by
  let R := (hΩ.subset_ball_lt 0 (0 : CoordinateSpace n)).choose
  have hR : (Ω : Set (CoordinateSpace n)) ⊆ Metric.ball 0 R :=
    (hΩ.subset_ball_lt 0 (0 : CoordinateSpace n)).choose_spec.2
  let P : ℝ := (2 * R) ^ 2 + 1
  have hP : 0 < P := by positivity
  refine ⟨P / c₀, div_pos hP hc₀, fun γ hγ_lo ↦ ?_⟩
  have hγ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (CoordinateSpace n)), c₀ ≤ γ.eval x :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      simpa [SmoothPosConductivity.eval_of_mem _ hx] using hγ_lo ⟨x, subset_closure hx⟩
  have hcoer := zeroDrift_coercive_bridge hΩ hR γ hc₀ hγ_ae
  refine ContinuousLinearMap.opNorm_le_bound _ (div_pos hP hc₀).le fun f ↦ ?_
  have hγ_mem := γ.memLp_top_eval_of_isBounded hΩ volume
  have hγ_pos : ∃ c > (0 : ℝ), ∀ᵐ x ∂volume.restrict (Ω : Set _), c ≤ γ.eval x := ⟨c₀, hc₀, hγ_ae⟩
  have hu := norm_le_of_isWeakSolutionDirichlet (div_pos hc₀ hP) hcoer
    (isWeakSolutionDirichlet_conductivityGreenW1p0 hΩ hγ_mem hγ_pos f)
  have hval : ‖γ.greenOp hΩ f‖ ≤ ‖conductivityGreenW1p0 hΩ hγ_mem hγ_pos f‖ := by
    rw [γ.greenOp_eq_conductivityGreen hΩ hc₀ hγ_ae, conductivityGreen_apply,
      W1p0.valueL_apply (p := 2)]
    exact (W1p.norm_value_le _).trans (Submodule.norm_coe _).le
  refine hval.trans (hu.trans_eq ?_)
  rw [div_div_eq_mul_div]
  ring

end DivSchrodCongruenceAndWeakExp

/-! ### 3. Deterministic and Averaged Parametrix Bridges to `HasInteriorRightSymbol` -/

section ParametrixBridges

/-- Construct a nested interior cutoff chain `ψ ≺ η ≺ η_ext` inside `Ω` with `0 ≤ η_ext ≤ 1`. -/
theorem exists_cutoff_chain_of_test {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (ψ : 𝓓(Ω, ℝ)) :
    ∃ (η η_ext : 𝓓(Ω, ℝ)),
      tsupport (ψ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1} ∧
      tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1} ∧
      ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨η, hη_one, -⟩ :=
    exists_interior_cutoff_of_compact ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  have hψ_sub : tsupport (ψ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1} :=
    fun x hx ↦ mem_interior_iff_mem_nhds.mpr (hη_one x hx)
  obtain ⟨η_ext, hη_ext_one, hη_ext_rng⟩ :=
    exists_interior_cutoff_of_compact η.hasCompactSupport.isCompact η.tsupport_subset
  have hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1} :=
    fun x hx ↦ mem_interior_iff_mem_nhds.mpr (hη_ext_one x hx)
  exact ⟨η, η_ext, hψ_sub, hη_sub, hη_ext_rng⟩

/-- Any bounded operator `T : L²(Ω) →L[ℝ] L²(Ω)` acting as a left inverse to `-∇·(γ_ext ∇) + q_ext`
on compactly supported interior Schwartz functions under `CNBoundsOn` admits a localized interior
classical symbol of order `-2`. -/
theorem hasInteriorRightSymbol_det_of_cnBoundsOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hCN : CNBoundsOn hΩ γ q c₀ G Q) (T : L2Space Ω →L[ℝ] L2Space Ω)
    (hPDE : ∀ (η_ext : 𝓓(Ω, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ))
      (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
      tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)) →
      (∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η_ext y = 1) →
      extendComplexOp Ω T
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
            (contDiff_smoothExtConductivity γ η_ext)
            (contDiff_smoothExtPotential q η_ext) u hu)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) :
    HasInteriorRightSymbol Ω T (-2) (by norm_num) := by
  rw [hasInteriorRightSymbol_iff]
  let B := coeffBoundTable (n := n) c₀ G Q
  let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  let χ₀ : FrequencyCutoff (CoordinateSpace n) := default
  let χ_b : FrequencyCutoff (CoordinateSpace n) := default
  intro ψ
  obtain ⟨η, η_ext, hψ_sub, hη_sub, hη_ext_rng⟩ := exists_cutoff_chain_of_test ψ
  let hSat := satisfiesBoundTable_evalSOC hΩ hCN
  let b_cl := borelSepParamClassical η χ₀ χ_b B hB hSat
  have hb_cl : b_cl.toSymbol.HasCompactSpatialSupport := by
    rw [toSymbol_borelSepParamClassical]
    exact hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB hSat
  let b := rightSharpCutoff b_cl ψ
  have hb := hasCompactSpatialSupport_rightSharpCutoff b_cl hb_cl ψ
  refine ⟨tsupport (η : CoordinateSpace n → ℝ), b, hb, η.hasCompactSupport.isCompact,
    η.tsupport_subset, fun x hx ξ ↦ ?_, (isRightSmoothingH0Op_iff _).mpr fun M ↦ ?_⟩
  · refine coefficient_rightSharpCutoff_eq_zero_of_notMem b_cl ψ (fun y hy ζ ↦ ?_) hx ξ
    rw [toSymbol_borelSepParamClassical, borelSepParamSymbol_eq_inclusion_remainder_zero,
      Symbol.coefficient_inclusion]
    exact coefficient_borelSepParamRemainder_eq_zero_of_notMem η χ₀ χ_b B hB hSat 0 hy ζ
  · obtain ⟨_, _, _, _, hUnif⟩ :=
      exists_uniform_divSchrod_leftInverse_remainder_bound hΩ hη_sub hη_ext_rng hψ_sub χ₀ χ_b hc₀ hG
        hQ M
    obtain ⟨R_M, hR_M, -⟩ := hUnif hCN T fun u hu hu_sub ↦
      hPDE η_ext u hu (hu_sub.trans η.tsupport_subset) fun x hx ↦
        mem_interior_iff_mem_nhds.mp (hη_sub (hu_sub hx))
    refine ⟨R_M, ?_⟩
    rw [inclusion_quantizeSobolev_rightSharpCutoff b_cl hb_cl ψ]
    simpa only [b_cl, toSymbol_borelSepParamClassical] using hR_M

/-- Explicit `rightInvExpansion` representation of the canonical interior symbol coefficients of
a deterministic left-inverse operator `T`. -/
theorem interiorSymbolCoeff_det_of_cnBoundsOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hCN : CNBoundsOn hΩ γ q c₀ G Q) (T : L2Space Ω →L[ℝ] L2Space Ω)
    (hSym : HasInteriorRightSymbol Ω T (-2) (by norm_num))
    (hPDE : ∀ (η_ext : 𝓓(Ω, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ))
      (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
      tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)) →
      (∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η_ext y = 1) →
      extendComplexOp Ω T
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
            (contDiff_smoothExtConductivity γ η_ext)
            (contDiff_smoothExtPotential q η_ext) u hu)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)
    (j : ℕ) {x₀ ξ : CoordinateSpace n} (hx₀ : x₀ ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff hSym j x₀ ξ =
      ((rightInvExpansion n j).map fun pr ↦
        (((pr.1.evalSOC γ q).eval x₀ : ℝ) : ℂ) * pr.2.sym.coefficient (x₀, ξ) 1).sum := by
  let B := coeffBoundTable (n := n) c₀ G Q
  let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  let χ₀ : FrequencyCutoff (CoordinateSpace n) := default
  let χ_b : FrequencyCutoff (CoordinateSpace n) := default
  obtain ⟨ψ, hψ_one, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx₀)
  obtain ⟨η, η_ext, hψ_sub, hη_sub, hη_ext_rng⟩ := exists_cutoff_chain_of_test ψ
  let hSat := satisfiesBoundTable_evalSOC hΩ hCN
  let b_cl := borelSepParamClassical η χ₀ χ_b B hB hSat
  have hb_cl : b_cl.toSymbol.HasCompactSpatialSupport := by
    rw [toSymbol_borelSepParamClassical]
    exact hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB hSat
  let b := rightSharpCutoff b_cl ψ
  have hb := hasCompactSpatialSupport_rightSharpCutoff b_cl hb_cl ψ
  have hSm : IsRightSmoothingH0Op
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.toSymbol.quantizeSobolev hb 0) := (isRightSmoothingH0Op_iff _).mpr fun M ↦ by
    obtain ⟨_, _, _, _, hUnif⟩ :=
      exists_uniform_divSchrod_leftInverse_remainder_bound hΩ hη_sub hη_ext_rng hψ_sub χ₀ χ_b hc₀ hG
        hQ M
    obtain ⟨R_M, hR_M, -⟩ := hUnif hCN T fun u hu hu_sub ↦
      hPDE η_ext u hu (hu_sub.trans η.tsupport_subset) fun x hx ↦
        mem_interior_iff_mem_nhds.mp (hη_sub (hu_sub hx))
    refine ⟨R_M, ?_⟩
    rw [inclusion_quantizeSobolev_rightSharpCutoff b_cl hb_cl ψ]
    simpa only [b_cl, toSymbol_borelSepParamClassical] using hR_M
  have hxψ : ∀ᶠ y in 𝓝 x₀, ψ y = 1 := hψ_one x₀ rfl
  have hxη : η x₀ = 1 := interior_subset (hψ_sub (subset_tsupport _ (by simp [hxψ.self_of_nhds])))
  rw [interiorSymbolCoeff_eq_term hSym j hx₀ hξ hxψ hb hSm,
    term_rightSharpCutoff_eq b_cl ψ hξ hxψ j,
    term_borelSepParamClassical,
    sepParamHomogTerm_eval_eq_rightInvExpansion _ η j hxη ξ]

/-- Termwise-averaged Borel-Ritt parametrix classical symbol under uniform `CNBoundsOn`. -/
def avgBorelSepParamClassical {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hAll : ∀ s, CNBoundsOn hΩ (γ s) (q s) c₀ G Q) (η : 𝓓(Ω, ℝ)) :
    ClassicalSymbol n ℂ ℂ (-2) :=
  borelSepParamClassical η default default (coeffBoundTable (n := n) c₀ G Q)
    (coeffBoundTable_nonneg (n := n) hc₀ hG hQ)
    (satisfiesBoundTable_meanEvalSOC hΩ hγ hq hG hQ (.of_forall hAll))

/-- Compact spatial support of `avgBorelSepParamClassical`. -/
theorem hasCompactSpatialSupport_avgBorelSepParamClassical {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hAll : ∀ s, CNBoundsOn hΩ (γ s) (q s) c₀ G Q) (η : 𝓓(Ω, ℝ)) :
    (avgBorelSepParamClassical hΩ hγ hq hc₀ hG hQ hAll η).toSymbol.HasCompactSpatialSupport := by
  unfold avgBorelSepParamClassical
  rw [toSymbol_borelSepParamClassical]
  exact hasCompactSpatialSupport_borelSepParamSymbol η default default _ _ _

private lemma isRightSmoothing_weakExp_cutoff {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hAll : ∀ s, CNBoundsOn hΩ (γ s) (q s) c₀ G Q)
    {T : 𝒳 → L2Space Ω →L[ℝ] L2Space Ω} (hT_exp : HasWeakHilbertExpectation μ T)
    (hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪T s a, b⟫_ℝ) μ)
    {C_T : ℝ} (hT_bd : ∀ s, ‖T s‖ ≤ C_T)
    (hPDE : ∀ (s : 𝒳) (η_ext : 𝓓(Ω, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ))
      (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
      tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)) →
      (∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η_ext y = 1) →
      extendComplexOp Ω (T s)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity (γ s) η_ext)
            (smoothExtPotential (q s) η_ext)
            (contDiff_smoothExtConductivity (γ s) η_ext)
            (contDiff_smoothExtPotential (q s) η_ext) u hu)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)
    (ψ η η_ext : 𝓓(Ω, ℝ))
    (hψ_sub : tsupport (ψ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (hη_ext_rng : ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1) :
    let b_avg_cl := avgBorelSepParamClassical hΩ hγ hq hc₀ hG hQ hAll η
    let hb_avg := hasCompactSpatialSupport_avgBorelSepParamClassical hΩ hγ hq hc₀ hG hQ hAll η
    let b := rightSharpCutoff b_avg_cl ψ
    let hb := hasCompactSpatialSupport_rightSharpCutoff b_avg_cl hb_avg ψ
    IsRightSmoothingH0Op
      (extendComplexOp Ω (weakHilbertExpectation hT_exp) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.toSymbol.quantizeSobolev hb 0) := by
  intro b_avg_cl hb_avg b hb
  let B := coeffBoundTable (n := n) c₀ G Q
  let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  let χ₀ : FrequencyCutoff (CoordinateSpace n) := default
  let χ_b : FrequencyCutoff (CoordinateSpace n) := default
  let b_s_cl : 𝒳 → ClassicalSymbol n ℂ ℂ (-2) := fun s ↦
    borelSepParamClassical η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ (hAll s))
  have hb_s : ∀ s, (b_s_cl s).toSymbol.HasCompactSpatialSupport := fun s ↦ by
    rw [toSymbol_borelSepParamClassical]
    exact hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB _
  rw [inclusion_quantizeSobolev_rightSharpCutoff b_avg_cl hb_avg ψ]
  let R : 𝒳 → H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) := fun s ↦
    extendComplexOp Ω (T s) ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        (b_s_cl s).toSymbol.quantizeSobolev (hb_s s) 0) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ)
  let RBar : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    extendComplexOp Ω (weakHilbertExpectation hT_exp) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        b_avg_cl.toSymbol.quantizeSobolev hb_avg 0) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ)
  refine isRightSmoothingH0Op_of_uniform_weak_expectation_schwartz (μ := μ) R RBar ?_ ?_
  · intro φ χ
    let uψ : 𝓢(CoordinateSpace n, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (testToSchwartzC ψ : CoordinateSpace n → ℂ) φ
    have h1 := integrable_and_inner_extendComplexOp_weakExp hT_exp hT_int
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 uψ)
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ)
    have h2 := inner_quantizeSobolev_borelSepParam_expectation hΩ hγ hq η χ₀ χ_b hc₀ hG hQ
      hAll uψ χ
    have h1_int : Integrable (fun s ↦ inner ℂ
        ((extendComplexOp Ω (T s) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ)) μ := by
      simpa only [ContinuousLinearMap.comp_apply,
        smulLeftCLM_toBesselPotentialSpaceCLM_bridge 0 (testToSchwartzC ψ) φ] using h1.1
    have h1_eq : inner ℂ
        ((extendComplexOp Ω (weakHilbertExpectation hT_exp) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ) =
        ∫ s, inner ℂ
          ((extendComplexOp Ω (T s) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ) ∂μ := by
      simpa only [ContinuousLinearMap.comp_apply,
        smulLeftCLM_toBesselPotentialSpaceCLM_bridge 0 (testToSchwartzC ψ) φ] using h1.2
    have h2_int : Integrable (fun s ↦ inner ℂ
        (((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          (b_s_cl s).toSymbol.quantizeSobolev (hb_s s) 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ)) μ := by
      simpa only [b_s_cl, ContinuousLinearMap.comp_apply,
        smulLeftCLM_toBesselPotentialSpaceCLM_bridge 0 (testToSchwartzC ψ) φ,
        toSymbol_borelSepParamClassical] using h2.1
    have h2_eq : inner ℂ
        (((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b_avg_cl.toSymbol.quantizeSobolev hb_avg 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ) =
        ∫ s, inner ℂ
          (((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
            (b_s_cl s).toSymbol.quantizeSobolev (hb_s s) 0) ∘L
              BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
                (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ) ∂μ := by
      simpa only [b_s_cl, b_avg_cl, avgBorelSepParamClassical, ContinuousLinearMap.comp_apply,
        smulLeftCLM_toBesselPotentialSpaceCLM_bridge 0 (testToSchwartzC ψ) φ,
        toSymbol_borelSepParamClassical] using h2.2
    refine ⟨(h1_int.sub h2_int).congr (.of_forall fun s ↦ by simp [R, inner_sub_left]), ?_⟩
    simp only [RBar, R, sub_apply, inner_sub_left]
    rw [h1_eq, h2_eq, ← integral_sub h1_int h2_int]
  · intro M
    obtain ⟨C₁, C₂, hC₁0, hC₂0, hUnif⟩ :=
      exists_uniform_divSchrod_leftInverse_remainder_bound hΩ hη_sub hη_ext_rng hψ_sub χ₀ χ_b hc₀ hG
        hQ M
    refine ⟨max 0 C_T * C₁ + C₂, add_nonneg (mul_nonneg (le_max_left 0 C_T) hC₁0) hC₂0,
      .of_forall fun s ↦ ?_⟩
    obtain ⟨R_M, hR_M_eq, hR_M_bd⟩ := hUnif (hAll s) (T s) fun u hu hu_sub ↦
      hPDE s η_ext u hu (hu_sub.trans η.tsupport_subset) fun x hx ↦
        mem_interior_iff_mem_nhds.mp (hη_sub (hu_sub hx))
    refine ⟨R_M, ?_, hR_M_bd.trans (add_le_add
      (mul_le_mul_of_nonneg_right ((hT_bd s).trans (le_max_right 0 C_T)) hC₁0) le_rfl)⟩
    simpa only [R, b_s_cl, toSymbol_borelSepParamClassical] using hR_M_eq

/-- Weak expectation of a uniformly norm-bounded family of left inverses `T s` under uniform
`CNBoundsOn` admits a localized interior classical symbol of order `-2`. -/
theorem hasInteriorRightSymbol_weakExp_of_cnBoundsOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hAll : ∀ s, CNBoundsOn hΩ (γ s) (q s) c₀ G Q)
    {T : 𝒳 → L2Space Ω →L[ℝ] L2Space Ω} (hT_exp : HasWeakHilbertExpectation μ T)
    (hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪T s a, b⟫_ℝ) μ)
    {C_T : ℝ} (hT_bd : ∀ s, ‖T s‖ ≤ C_T)
    (hPDE : ∀ (s : 𝒳) (η_ext : 𝓓(Ω, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ))
      (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
      tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)) →
      (∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η_ext y = 1) →
      extendComplexOp Ω (T s)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity (γ s) η_ext)
            (smoothExtPotential (q s) η_ext)
            (contDiff_smoothExtConductivity (γ s) η_ext)
            (contDiff_smoothExtPotential (q s) η_ext) u hu)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) :
    HasInteriorRightSymbol Ω (weakHilbertExpectation hT_exp) (-2) (by norm_num) := by
  rw [hasInteriorRightSymbol_iff]
  intro ψ
  obtain ⟨η, η_ext, hψ_sub, hη_sub, hη_ext_rng⟩ := exists_cutoff_chain_of_test ψ
  let b_avg_cl := avgBorelSepParamClassical hΩ hγ hq hc₀ hG hQ hAll η
  let hb_avg := hasCompactSpatialSupport_avgBorelSepParamClassical hΩ hγ hq hc₀ hG hQ hAll η
  let b := rightSharpCutoff b_avg_cl ψ
  have hb := hasCompactSpatialSupport_rightSharpCutoff b_avg_cl hb_avg ψ
  refine ⟨tsupport (η : CoordinateSpace n → ℝ), b, hb, η.hasCompactSupport.isCompact,
    η.tsupport_subset, fun x hx ξ ↦ ?_,
    isRightSmoothing_weakExp_cutoff hΩ hγ hq hc₀ hG hQ hAll hT_exp hT_int hT_bd hPDE ψ η η_ext
      hψ_sub hη_sub hη_ext_rng⟩
  refine coefficient_rightSharpCutoff_eq_zero_of_notMem b_avg_cl ψ (fun y hy ζ ↦ ?_) hx ξ
  dsimp only [b_avg_cl, avgBorelSepParamClassical]
  rw [toSymbol_borelSepParamClassical, borelSepParamSymbol_eq_inclusion_remainder_zero,
    Symbol.coefficient_inclusion]
  exact coefficient_borelSepParamRemainder_eq_zero_of_notMem η default default _ _ _ 0 hy ζ

/-- Bochner integrability and termwise expectation formula for `interiorSymbolCoeff` of a weak
Hilbert expectation under uniform `CNBoundsOn`. -/
theorem integrable_and_interiorSymbolCoeff_weakExp_of_cnBoundsOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hAll : ∀ s, CNBoundsOn hΩ (γ s) (q s) c₀ G Q)
    {T : 𝒳 → L2Space Ω →L[ℝ] L2Space Ω} (hT_exp : HasWeakHilbertExpectation μ T)
    (hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪T s a, b⟫_ℝ) μ)
    {C_T : ℝ} (hT_bd : ∀ s, ‖T s‖ ≤ C_T)
    (hSymBar : HasInteriorRightSymbol Ω (weakHilbertExpectation hT_exp) (-2) (by norm_num))
    (hSymDet : ∀ s, HasInteriorRightSymbol Ω (T s) (-2) (by norm_num))
    (hPDE : ∀ (s : 𝒳) (η_ext : 𝓓(Ω, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ))
      (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
      tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)) →
      (∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η_ext y = 1) →
      extendComplexOp Ω (T s)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity (γ s) η_ext)
            (smoothExtPotential (q s) η_ext)
            (contDiff_smoothExtConductivity (γ s) η_ext)
            (contDiff_smoothExtPotential (q s) η_ext) u hu)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)
    (j : ℕ) (x₀ ξ : CoordinateSpace n) :
    Integrable (fun s ↦ interiorSymbolCoeff (hSymDet s) j x₀ ξ) μ ∧
      interiorSymbolCoeff hSymBar j x₀ ξ =
        ∫ s, interiorSymbolCoeff (hSymDet s) j x₀ ξ ∂μ := by
  by_cases hx : x₀ ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨hx₀, hξ⟩ := hx
    obtain ⟨ψ, hψ_one, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx₀)
    obtain ⟨η, η_ext, hψ_sub, hη_sub, hη_ext_rng⟩ := exists_cutoff_chain_of_test ψ
    let b_avg_cl := avgBorelSepParamClassical hΩ hγ hq hc₀ hG hQ hAll η
    let hb_avg := hasCompactSpatialSupport_avgBorelSepParamClassical hΩ hγ hq hc₀ hG hQ hAll η
    let b := rightSharpCutoff b_avg_cl ψ
    have hb := hasCompactSpatialSupport_rightSharpCutoff b_avg_cl hb_avg ψ
    have hSm := isRightSmoothing_weakExp_cutoff hΩ hγ hq hc₀ hG hQ hAll hT_exp hT_int hT_bd hPDE
      ψ η η_ext hψ_sub hη_sub hη_ext_rng
    have hxψ : ∀ᶠ y in 𝓝 x₀, ψ y = 1 := hψ_one x₀ rfl
    have hxη : η x₀ = 1 :=
      interior_subset (hψ_sub (subset_tsupport _ (by simp [hxψ.self_of_nhds])))
    have hbar_eq : interiorSymbolCoeff hSymBar j x₀ ξ =
        ((rightInvExpansion n j).map fun pr ↦
          (((meanSmoothOnClosure hΩ (CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq pr.1)).eval
            x₀ : ℝ) : ℂ) * pr.2.sym.coefficient (x₀, ξ) 1).sum := by
      rw [interiorSymbolCoeff_eq_term hSymBar j hx₀ hξ hxψ hb hSm,
        term_rightSharpCutoff_eq b_avg_cl ψ hξ hxψ j]
      dsimp only [b_avg_cl, avgBorelSepParamClassical]
      rw [term_borelSepParamClassical,
        sepParamHomogTerm_eval_eq_rightInvExpansion _ η j hxη ξ]
    have hdet_eq : ∀ s, interiorSymbolCoeff (hSymDet s) j x₀ ξ =
        ((rightInvExpansion n j).map fun pr ↦
          (((pr.1.evalSOC (γ s) (q s)).eval x₀ : ℝ) : ℂ) * pr.2.sym.coefficient (x₀, ξ) 1).sum :=
      fun s ↦ interiorSymbolCoeff_det_of_cnBoundsOn hΩ (γ s) (q s) hc₀ hG hQ (hAll s) (T s)
        (hSymDet s) (hPDE s) j hx₀ hξ
    have heval_int : ∀ e : CoeffExpr n,
        Integrable (fun s ↦ (((e.evalSOC (γ s) (q s)).eval x₀ : ℝ) : ℂ)) μ ∧
        (((meanSmoothOnClosure hΩ (CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq e)).eval x₀ :
          ℝ) : ℂ) =
          ∫ s, (((e.evalSOC (γ s) (q s)).eval x₀ : ℝ) : ℂ) ∂μ := fun e ↦ by
      have hucn := CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq e
      obtain ⟨B₀, hB₀⟩ := hucn.2 0
      have hint_real : Integrable (fun s ↦ (e.evalSOC (γ s) (q s)).eval x₀) μ :=
        (integrable_const (max 0 B₀)).mono'
          ((SmoothOnClosure.continuous_eval_pt x₀).measurable.comp hucn.1).aestronglyMeasurable
          (hB₀.mono fun s hs ↦ by
            rw [Real.norm_eq_abs, SmoothOnClosure.eval_of_mem _ hx₀]
            exact ((e.evalSOC (γ s) (q s)).abs_apply_le_cNorm hΩ 0 ⟨x₀, subset_closure hx₀⟩).trans
              (hs.trans (le_max_right 0 B₀)))
      refine ⟨Complex.ofRealCLM.integrable_comp hint_real, ?_⟩
      rw [meanSmoothOnClosure_eval]
      exact (Complex.ofRealCLM.integral_comp_comm hint_real).symm
    have hlist_int : ∀ l : List (CoeffExpr n × PureFreqHomog n (-2 - j)),
        Integrable (fun s ↦
          (l.map fun pr ↦
            (((pr.1.evalSOC (γ s) (q s)).eval x₀ : ℝ) : ℂ) *
              pr.2.sym.coefficient (x₀, ξ) 1).sum) μ ∧
        (l.map fun pr ↦
          (((meanSmoothOnClosure hΩ (CoeffExpr.isUniformlyCNBounded_evalSOC hΩ hγ hq pr.1)).eval
            x₀ : ℝ) : ℂ) * pr.2.sym.coefficient (x₀, ξ) 1).sum =
          ∫ s, (l.map fun pr ↦
            (((pr.1.evalSOC (γ s) (q s)).eval x₀ : ℝ) : ℂ) *
              pr.2.sym.coefficient (x₀, ξ) 1).sum ∂μ := fun l ↦ by
      induction l with
      | nil => simp
      | cons pr l ih =>
        simp only [List.map_cons, List.sum_cons]
        obtain ⟨hI, hE⟩ := heval_int pr.1
        have hI' : Integrable (fun s ↦
            (((pr.1.evalSOC (γ s) (q s)).eval x₀ : ℝ) : ℂ) *
              pr.2.sym.coefficient (x₀, ξ) 1) μ := hI.mul_const _
        refine ⟨hI'.add ih.1, ?_⟩
        rw [integral_add hI' ih.1, ← ih.2, integral_mul_const, ← hE]
    obtain ⟨hIl, hEl⟩ := hlist_int (rightInvExpansion n j)
    refine ⟨hIl.congr (.of_forall fun s ↦ (hdet_eq s).symm), ?_⟩
    rw [hbar_eq, hEl]
    exact integral_congr_ae (.of_forall fun s ↦ (hdet_eq s).symm)
  · have hnot : x₀ ∉ Ω ∨ ξ = 0 := (not_and_or.mp hx).imp_right not_ne_iff.mp
    have h0_bar : interiorSymbolCoeff hSymBar j x₀ ξ = 0 :=
      interiorSymbolCoeff_eq_zero_of_notMem_or_zero hSymBar j hnot
    have h0_det : ∀ s, interiorSymbolCoeff (hSymDet s) j x₀ ξ = 0 := fun s ↦
      interiorSymbolCoeff_eq_zero_of_notMem_or_zero (hSymDet s) j hnot
    simp [h0_bar, h0_det]

end ParametrixBridges

/-! ### 4. Pointwise Integrability Helpers for Random Coefficients and Derivatives -/

section CoefficientIntegrability

/-- Pointwise Bochner integrability of `s ↦ (q s).eval x` at `x ∈ Ω` under
`IsUniformlyCNBoundedPotential`. -/
theorem integrable_smoothNonnegPotential_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : IsUniformlyCNBoundedPotential hΩ μ q) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    Integrable (fun s ↦ (q s).eval x) μ := by
  obtain ⟨C₀, hC₀⟩ := hq.2 0
  have heq : (fun s ↦ (q s).eval x) = fun s ↦ (q s).toSmooth.eval x :=
    funext fun s ↦ congrFun (SmoothNonnegPotential.eval_eq_toSmooth_eval _) x
  have hmeas : Measurable fun s ↦ (q s).eval x := by
    rw [heq]
    exact (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      (SmoothNonnegPotential.continuous_toSmooth.measurable.comp hq.1)
  refine (integrable_const (max 0 C₀)).mono' hmeas.aestronglyMeasurable
    (hC₀.mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, SmoothNonnegPotential.eval_eq_toSmooth_eval,
    SmoothOnClosure.eval_of_mem _ hx]
  exact ((q s).toSmooth.abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩).trans
    (hs.trans (le_max_right 0 C₀))

/-- Pointwise Bochner integrability of `s ↦ ((γ s).invOfIsBounded hΩ).eval x` at `x ∈ Ω` under
`IsUniformlyBoundedConductivity`. -/
theorem integrable_smoothPosConductivity_inv_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    Integrable (fun s ↦ ((γ s).invOfIsBounded hΩ).eval x) μ := by
  have hinv := hγ.invOfIsBounded
  obtain ⟨C₀, hC₀⟩ := hinv.2.1 0
  have heq : (fun s ↦ ((γ s).invOfIsBounded hΩ).eval x) =
      fun s ↦ ((γ s).invOfIsBounded hΩ).toSmooth.eval x :=
    funext fun s ↦ ((γ s).invOfIsBounded hΩ).eval_eq_toSmooth_eval_on (subset_closure hx)
  have hmeas : Measurable fun s ↦ ((γ s).invOfIsBounded hΩ).eval x := by
    rw [heq]
    exact (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      (SmoothPosConductivity.continuous_toSmooth.measurable.comp hinv.1)
  refine (integrable_const (max 0 C₀)).mono' hmeas.aestronglyMeasurable
    (hC₀.mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, SmoothPosConductivity.eval_of_mem _ hx,
    ← SmoothPosConductivity.toSmooth_apply]
  exact (((γ s).invOfIsBounded hΩ).toSmooth.abs_apply_le_cNorm hΩ 0
    ⟨x, subset_closure hx⟩).trans (hs.trans (le_max_right 0 C₀))

/-- Pointwise Bochner integrability of `s ↦ coordinateDeriv w ((γ s).invOfIsBounded hΩ).eval x`
at `x ∈ Ω` under `IsUniformlyBoundedConductivity`. -/
theorem integrable_smoothPosConductivity_inv_coordDeriv_eval {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    (w : List (Fin n)) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    Integrable (fun s ↦ TauCeti.coordinateDeriv w ((γ s).invOfIsBounded hΩ).eval x) μ := by
  have hinv := hγ.invOfIsBounded
  obtain ⟨Cw, hCw⟩ := hinv.2.1 w.length
  have hev_eq : ∀ s, ((γ s).invOfIsBounded hΩ).eval =ᶠ[𝓝 x]
      ((γ s).invOfIsBounded hΩ).toSmooth.eval := fun s ↦
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦
      ((γ s).invOfIsBounded hΩ).eval_eq_toSmooth_eval_on (subset_closure hy)
  have hmeas : Measurable fun s ↦
      TauCeti.coordinateDeriv w ((γ s).invOfIsBounded hΩ).eval x := by
    have heq : (fun s ↦ TauCeti.coordinateDeriv w ((γ s).invOfIsBounded hΩ).eval x) =
        fun s ↦ (((γ s).invOfIsBounded hΩ).toSmooth.iteratedCoordDeriv w).eval x :=
      funext fun s ↦ by
        rw [((hev_eq s).coordinateDeriv w).self_of_nhds,
          ← SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w _ hx]
    rw [heq]
    exact (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      ((SmoothOnClosure.continuous_iteratedCoordDeriv w).measurable.comp
        (SmoothPosConductivity.continuous_toSmooth.measurable.comp hinv.1))
  refine (integrable_const (max 0 Cw)).mono' hmeas.aestronglyMeasurable
    (hCw.mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, ((hev_eq s).coordinateDeriv w).self_of_nhds,
    ← SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w _ hx,
    SmoothOnClosure.eval_of_mem _ hx]
  have hle := (((γ s).invOfIsBounded hΩ).toSmooth.iteratedCoordDeriv w).abs_apply_le_cNorm hΩ 0
    ⟨x, subset_closure hx⟩
  have hcd_le := ((γ s).invOfIsBounded hΩ).toSmooth.cNorm_iteratedCoordDeriv_le hΩ 0 w
  rw [zero_add] at hcd_le
  exact (hle.trans hcd_le).trans (hs.trans (le_max_right 0 Cw))

end CoefficientIntegrability

end Papers.arxiv_2605_20004
