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

public import Papers.arxiv_2605_20004.DeterministicGreenSymbols
public import Papers.arxiv_2605_20004.GreenOperators
public import Papers.arxiv_2605_20004.InteriorLocalizedSymbols
public import Papers.arxiv_2605_20004.InteriorTwoSidedSmoothing

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2605_20004.InteriorParametrixBridge
import Papers.arxiv_2605_20004.UniformTwoSidedParametrix
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Localized Interior Classical Pseudodifferential Calculus for Averaged Green's Operators

Rigorous bridge from the deterministic and weak-operator averaged Green's operators
$G_q$, $\overline{G} = \mathbb{E} G_q$, $R_\gamma$, and $\overline{R} = \mathbb{E} R_\gamma$ to
both the full two-sided localized interior classical pseudodifferential operator predicate
`IsInteriorClassicalPsiDO` (for all $\chi, \psi \in C_c^\infty(\Omega)$ with $\psi = 1$ near
$\operatorname{supp} \chi$, modulo two-sided $H^{-M} \to H^N$ smoothing remainders) and the
canonical symbol coefficient calculus `HasInteriorRightSymbol` / `interiorSymbolCoeff`, together
with termwise expectation commutation and explicit order `-2, -3, -4` homogeneous symbol components
in Lean with standard Lean axioms for Cătălin I. Cârstea, *"A note on several inverse problems with
generally random coefficients"* (`arXiv:2605.20004`).

## Main results

* `isInteriorClassicalPsiDO_det_of_cnBoundsOn`, `isInteriorClassicalPsiDO_weakExp_of_cnBoundsOn`:
  general deterministic and weak-expectation bridges from uniform `CNBoundsOn` to full two-sided
  `IsInteriorClassicalPsiDO Ω _ (-2)`.
* `isInteriorClassicalPsiDO_schrodingerGreen`, `isInteriorClassicalPsiDO_averagedSchrodingerGreen`,
  `term_eq_integral_of_isInteriorClassicalPsiDO_averagedSchrodingerGreen`,
  `hasInteriorRightSymbol_averagedSchrodingerGreen`,
  `integrable_interiorSymbolCoeff_schrodingerGreen`,
  `interiorSymbolCoeff_averagedSchrodingerGreen`,
  `interiorSymbolCoeff_averagedSchrodingerGreen_zero`, `_one`, `_two`: full two-sided classical
  $\Psi$DO property and termwise expectation for $\overline{G} = \mathbb{E} G_q$.
* `isInteriorClassicalPsiDO_conductivityGreen`,
  `isInteriorClassicalPsiDO_averagedConductivityGreen`,
  `term_eq_integral_of_isInteriorClassicalPsiDO_averagedConductivityGreen`,
  `hasInteriorRightSymbol_averagedConductivityGreen`,
  `integrable_interiorSymbolCoeff_conductivityGreen`,
  `interiorSymbolCoeff_averagedConductivityGreen`,
  `interiorSymbolCoeff_averagedConductivityGreen_zero`, `_one`, `_two`: full two-sided classical
  $\Psi$DO property and termwise expectation for $\overline{R} = \mathbb{E} R_\gamma$.
* `integrable_inv_mul_sum_sq_lineDeriv_eval`,
  `integrable_inv_mul_sum_inner_sq_lineDeriv_eval`: pointwise Bochner integrability of the
  order-`-4` quadratic gradient invariants of $a = \gamma^{-1}$.

## References

* Cătălin I. Cârstea, *"A note on several inverse problems with generally random coefficients"*,
  `arXiv:2605.20004`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory
open Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions NNReal Real RealInnerProductSpace
open scoped SchwartzMap

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Almost-Everywhere Uniformly Bounded Truncations -/

section TruncationHelpers

private lemma hasInteriorRightSymbol_cast {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0} (hT : T₁ = T₂)
    (h₁ : HasInteriorRightSymbol Ω T₁ m hm) : HasInteriorRightSymbol Ω T₂ m hm :=
  hT ▸ h₁

private lemma truncatedSchrodingerFamily {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : IsUniformlyCNBoundedPotential hΩ μ q) :
    ∃ (q' : 𝒳 → SmoothNonnegPotential Ω) (Q : ℕ → ℝ),
      (∀ N, 0 ≤ Q N) ∧ Measurable q' ∧ (q' =ᵐ[μ] q) ∧
      (∀ s N, (q' s).toSmooth.cNorm hΩ N ≤ Q N) := by
  choose Q₀ hQ₀ using hq.2
  let Q : ℕ → ℝ := fun N ↦ max 0 (Q₀ N)
  let S : Set 𝒳 := ⋂ N : ℕ, {s | (q s).toSmooth.cNorm hΩ N ≤ Q N}
  have hS_meas : MeasurableSet S := MeasurableSet.iInter fun N ↦
    (isClosed_Iic.preimage ((SmoothOnClosure.continuous_cNorm hΩ N).comp
      SmoothNonnegPotential.continuous_toSmooth)).measurableSet.preimage hq.1
  have hS_ae : ∀ᵐ s ∂μ, s ∈ S := by
    have hall : ∀ᵐ s ∂μ, ∀ N : ℕ, (q s).toSmooth.cNorm hΩ N ≤ Q N :=
      ae_all_iff.mpr fun N ↦ (hQ₀ N).mono fun s hs ↦ hs.trans (le_max_right 0 _)
    exact hall.mono fun s hs ↦ Set.mem_iInter.mpr hs
  classical
  let q' : 𝒳 → SmoothNonnegPotential Ω := fun s ↦ if s ∈ S then q s else 0
  have hq'_meas : Measurable q' := Measurable.ite hS_meas hq.1 measurable_const
  have hq'_ae : q' =ᵐ[μ] q := hS_ae.mono fun s hs ↦ by simp only [q', hs, ↓reduceIte]
  have hq'_bd : ∀ s N, (q' s).toSmooth.cNorm hΩ N ≤ Q N := fun s N ↦ by
    by_cases hs : s ∈ S
    · simp only [q', hs, ↓reduceIte]
      exact Set.mem_iInter.mp hs N
    · simp only [q', hs, ↓reduceIte, SmoothNonnegPotential.zero_toSmooth]
      have h0 : (0 : SmoothOnClosure Ω).cNorm hΩ N = 0 := by
        simpa using SmoothOnClosure.cNorm_smul hΩ N 0 0
      rw [h0]
      exact le_max_left 0 (Q₀ N)
  exact ⟨q', Q, fun N ↦ le_max_left 0 (Q₀ N), hq'_meas, hq'_ae, hq'_bd⟩

private lemma truncatedConductivityFamily {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) :
    ∃ (γ' : 𝒳 → SmoothPosConductivity Ω) (c₀ : ℝ) (G : ℕ → ℝ),
      0 < c₀ ∧ (∀ N, 0 ≤ G N) ∧ Measurable γ' ∧ (γ' =ᵐ[μ] γ) ∧
      (∀ s x, c₀ ≤ γ' s x) ∧ (∀ s N, (γ' s).toSmooth.cNorm hΩ N ≤ G N) := by
  obtain ⟨c₀, hc₀, hlo⟩ := hγ.2.2
  choose G₀ hG₀ using hγ.2.1
  let G₁ : ℕ → ℝ := fun N ↦ max 0 (G₀ N)
  let S_lo : Set 𝒳 := {s | ∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ s x}
  let S_hi : Set 𝒳 := ⋂ N : ℕ, {s | (γ s).toSmooth.cNorm hΩ N ≤ G₁ N}
  let S : Set 𝒳 := S_lo ∩ S_hi
  have hS_lo_meas : MeasurableSet S_lo := by
    have hclosed : IsClosed
        {a : SmoothPosConductivity Ω | ∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ a x} := by
      rw [show {a : SmoothPosConductivity Ω |
            ∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ a x} =
          ⋂ x, (fun a : SmoothPosConductivity Ω ↦ a x) ⁻¹' Set.Ici c₀ by ext a; simp]
      exact isClosed_iInter fun x ↦ isClosed_Ici.preimage
        ((SmoothOnClosure.continuous_apply_pt x).comp SmoothPosConductivity.continuous_toSmooth)
    exact hclosed.measurableSet.preimage hγ.1
  have hS_hi_meas : MeasurableSet S_hi := MeasurableSet.iInter fun N ↦
    (isClosed_Iic.preimage ((SmoothOnClosure.continuous_cNorm hΩ N).comp
      SmoothPosConductivity.continuous_toSmooth)).measurableSet.preimage hγ.1
  have hS_ae : ∀ᵐ s ∂μ, s ∈ S := by
    have hhi : ∀ᵐ s ∂μ, ∀ N : ℕ, (γ s).toSmooth.cNorm hΩ N ≤ G₁ N :=
      ae_all_iff.mpr fun N ↦ (hG₀ N).mono fun s hs ↦ hs.trans (le_max_right 0 _)
    filter_upwards [hlo, hhi] with s hs_lo hs_hi
    exact ⟨hs_lo, Set.mem_iInter.mpr hs_hi⟩
  classical
  let γ' : 𝒳 → SmoothPosConductivity Ω := fun s ↦ if s ∈ S then γ s else 1
  let c₀' : ℝ := min 1 c₀
  let G : ℕ → ℝ := fun N ↦ max (G₁ N) ((1 : SmoothPosConductivity Ω).toSmooth.cNorm hΩ N)
  refine ⟨γ', c₀', G, lt_min one_pos hc₀,
    fun N ↦ (le_max_left 0 (G₀ N)).trans (le_max_left _ _),
    Measurable.ite (hS_lo_meas.inter hS_hi_meas) hγ.1 measurable_const,
    hS_ae.mono fun s hs ↦ by simp only [γ', hs, ↓reduceIte],
    fun s x ↦ ?_, fun s N ↦ ?_⟩
  · by_cases hs : s ∈ S
    · simp only [γ', hs, ↓reduceIte]
      exact (min_le_right 1 c₀).trans (hs.1 x)
    · simp only [γ', hs, ↓reduceIte, SmoothPosConductivity.one_apply]
      exact min_le_left 1 c₀
  · by_cases hs : s ∈ S
    · simp only [γ', hs, ↓reduceIte]
      exact (Set.mem_iInter.mp hs.2 N).trans (le_max_left _ _)
    · simp only [γ', hs, ↓reduceIte]
      exact le_max_right _ _

end TruncationHelpers

/-! ### 2. Averaged Schrödinger Green's Operator Symbols -/

section AveragedSchrodingerSymbols

private lemma schrodingerGreen_weakExp_heq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q q' : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (hq'_meas : Measurable q') (hq'_ae : q' =ᵐ[μ] q) :
    weakHilbertExpectation (hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq'_meas) =
      averagedSchrodingerGreen hΩ hq := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [inner_weakHilbertExpectation, inner_averagedSchrodingerGreen]
  exact integral_congr_ae (hq'_ae.mono fun s hs ↦ by dsimp only; rw [hs])

private lemma schrodinger_hPDE {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} (q' : 𝒳 → SmoothNonnegPotential Ω)
    (γ' : 𝒳 → SmoothPosConductivity Ω) (hγ' : ∀ s, γ' s = 1) :
    ∀ (s : 𝒳) (η_ext : 𝓓(Ω, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ))
      (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
      tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)) →
      (∀ y ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ z in 𝓝 y, η_ext z = 1) →
      extendComplexOp Ω ((q' s).greenOp hΩ)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity (γ' s) η_ext)
            (smoothExtPotential (q' s) η_ext)
            (contDiff_smoothExtConductivity (γ' s) η_ext)
            (contDiff_smoothExtPotential (q' s) η_ext) u hu)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u := by
  intro s η_ext u hu huΩ hη
  rw [hγ' s, divSchrodApplySchwartz_smoothExt_one_left η_ext _ _ hu huΩ hη]
  exact extendComplexOp_schrodingerGreen_divSchrodDiff hΩ (q' s) hu huΩ hη

private lemma schrodinger_hT_bd {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} (q' : 𝒳 → SmoothNonnegPotential Ω) :
    ∃ C_T > 0, ∀ s, ‖(q' s).greenOp hΩ‖ ≤ C_T := by
  obtain ⟨C_T, hC_pos, hC_T⟩ := exists_schrodingerGreen_norm_bound hΩ
  refine ⟨C_T, hC_pos, fun s ↦ ?_⟩
  rw [SmoothNonnegPotential.greenOp_def]
  exact (hC_T _ _).2

private lemma schrodingerGreen_weakExp_hasSymbol_gen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ' : 𝒳 → SmoothPosConductivity Ω} {q' : 𝒳 → SmoothNonnegPotential Ω}
    (hγ' : IsUniformlyBoundedConductivity hΩ μ γ') (hq' : IsUniformlyCNBoundedPotential hΩ μ q')
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG0 : ∀ N, 0 ≤ G N) (hQ0 : ∀ N, 0 ≤ Q N)
    (hAll : ∀ s, CNBoundsOn hΩ (γ' s) (q' s) c₀ G Q)
    (hγ_one : ∀ s, γ' s = 1) (hq'_meas : Measurable q')
    (hT_exp : HasWeakHilbertExpectation μ (fun s ↦ (q' s).greenOp hΩ)) :
    HasInteriorRightSymbol Ω (weakHilbertExpectation hT_exp) (-2) (by norm_num) := by
  obtain ⟨C_T, -, hT_bd⟩ := schrodinger_hT_bd hΩ q'
  have hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪(q' s).greenOp hΩ a, b⟫_ℝ) μ :=
    inner_operator_integrable_of_bound
      ((SmoothNonnegPotential.continuous_greenOp hΩ).measurable.comp hq'_meas) hT_bd
  exact hasInteriorRightSymbol_weakExp_of_cnBoundsOn hΩ hγ' hq' hc₀ hG0 hQ0 hAll
    hT_exp hT_int hT_bd (schrodinger_hPDE hΩ q' γ' hγ_one)

private lemma schrodingerGreen_weakExp_hasSymbol {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q' : 𝒳 → SmoothNonnegPotential Ω} (hq'_meas : Measurable q')
    {Q : ℕ → ℝ} (hQ0 : ∀ N, 0 ≤ Q N) (hq'_bd : ∀ s N, (q' s).toSmooth.cNorm hΩ N ≤ Q N) :
    HasInteriorRightSymbol Ω
      (weakHilbertExpectation (hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq'_meas))
      (-2) (by norm_num) := by
  have hq' : IsUniformlyCNBoundedPotential hΩ μ q' :=
    ⟨hq'_meas, fun N ↦ ⟨Q N, .of_forall fun s ↦ hq'_bd s N⟩⟩
  let γ' : 𝒳 → SmoothPosConductivity Ω := fun _ ↦ 1
  have hγ' : IsUniformlyBoundedConductivity hΩ μ γ' := .const hΩ μ 1
  obtain ⟨G, hG0, hG_bd⟩ : ∃ G : ℕ → ℝ,
      (∀ N, 0 ≤ G N) ∧ ∀ N, (1 : SmoothPosConductivity Ω).toSmooth.cNorm hΩ N ≤ G N :=
    ⟨_, fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _, fun _ ↦ le_rfl⟩
  have hAll : ∀ s, CNBoundsOn hΩ (γ' s) (q' s) 1 G Q := fun s ↦
    CNBoundsOn.mk one_pos (fun x ↦ by simp [γ']) hG_bd fun N ↦ hq'_bd s N
  exact schrodingerGreen_weakExp_hasSymbol_gen hΩ hγ' hq' one_pos hG0 hQ0 hAll
    (fun _ ↦ rfl) hq'_meas (hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq'_meas)

/-- Right-smoothing interior symbol companion for $\overline{G} = \mathbb{E} G_q$, used to
define canonical homogeneous symbol coefficients
`interiorSymbolCoeff`. See `isInteriorClassicalPsiDO_averagedSchrodingerGreen` for the full
two-sided localized classical pseudodifferential operator property ($\chi \overline{G} \psi$ modulo
$H^{-M} \to H^N$ smoothing for all $M, N \in \mathbb{N}$). -/
theorem hasInteriorRightSymbol_averagedSchrodingerGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q) :
    HasInteriorRightSymbol Ω (averagedSchrodingerGreen hΩ hq) (-2) (by norm_num) := by
  obtain ⟨q', Q, hQ0, hq'_meas, hq'_ae, hq'_bd⟩ := truncatedSchrodingerFamily hΩ hq
  exact hasInteriorRightSymbol_cast
    (schrodingerGreen_weakExp_heq hΩ hq hq'_meas hq'_ae)
    (schrodingerGreen_weakExp_hasSymbol hΩ hq'_meas hQ0 hq'_bd)

private lemma averagedSchrodingerSymbol_int_and_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    Integrable (fun s ↦
        interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (q s)) j x ξ) μ ∧
      interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq) j x ξ =
        ∫ s, interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (q s)) j x ξ ∂μ := by
  obtain ⟨q', Q, hQ0, hq'_meas, hq'_ae, hq'_bd⟩ := truncatedSchrodingerFamily hΩ hq
  have hq' : IsUniformlyCNBoundedPotential hΩ μ q' :=
    ⟨hq'_meas, fun N ↦ ⟨Q N, .of_forall fun s ↦ hq'_bd s N⟩⟩
  let γ' : 𝒳 → SmoothPosConductivity Ω := fun _ ↦ 1
  have hγ' : IsUniformlyBoundedConductivity hΩ μ γ' := .const hΩ μ 1
  obtain ⟨G, hG0, hG_bd⟩ : ∃ G : ℕ → ℝ,
      (∀ N, 0 ≤ G N) ∧ ∀ N, (1 : SmoothPosConductivity Ω).toSmooth.cNorm hΩ N ≤ G N :=
    ⟨_, fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _, fun _ ↦ le_rfl⟩
  have hAll : ∀ s, CNBoundsOn hΩ (γ' s) (q' s) 1 G Q := fun s ↦
    CNBoundsOn.mk one_pos (fun x ↦ by simp [γ']) hG_bd fun N ↦ hq'_bd s N
  obtain ⟨C_T, -, hT_bd⟩ := schrodinger_hT_bd hΩ q'
  have hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪(q' s).greenOp hΩ a, b⟫_ℝ) μ :=
    inner_operator_integrable_of_bound
      ((SmoothNonnegPotential.continuous_greenOp hΩ).measurable.comp hq'_meas) hT_bd
  have hT_exp := hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq'_meas
  have hSym' := schrodingerGreen_weakExp_hasSymbol (μ := μ) hΩ hq'_meas hQ0 hq'_bd
  obtain ⟨hI', hEq'⟩ := integrable_and_interiorSymbolCoeff_weakExp_of_cnBoundsOn hΩ hγ' hq' one_pos
    hG0 hQ0 hAll hT_exp hT_int hT_bd hSym'
    (fun s ↦ hasInteriorRightSymbol_schrodingerGreen hΩ (q' s))
    (schrodinger_hPDE hΩ q' γ' (fun _ ↦ rfl)) j x ξ
  have hae : (fun s ↦ interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (q' s)) j x ξ)
      =ᵐ[μ] fun s ↦
        interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (q s)) j x ξ :=
    hq'_ae.mono fun s hs ↦
      interiorSymbolCoeff_cast (congrArg (fun p : SmoothNonnegPotential Ω ↦ p.greenOp hΩ) hs)
        _ _ j x ξ
  have hlhs : interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq) j x ξ =
      interiorSymbolCoeff hSym' j x ξ :=
    interiorSymbolCoeff_cast (schrodingerGreen_weakExp_heq hΩ hq hq'_meas hq'_ae).symm _ _ j x ξ
  exact ⟨hI'.congr hae, hlhs.trans (hEq'.trans (integral_congr_ae hae))⟩

/-- Measurability and Bochner integrability of each realization's canonical `j`-th interior symbol
coefficient `s ↦ interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (q s)) j x ξ`.
-/
theorem integrable_interiorSymbolCoeff_schrodingerGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    Integrable (fun s ↦
      interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (q s)) j x ξ) μ :=
  (averagedSchrodingerSymbol_int_and_eq hΩ hq j x ξ).1

/-- **Termwise symbol averaging for $\overline{G} = \mathbb{E} G_q$**: the canonical `j`-th
interior symbol coefficient of
`averagedSchrodingerGreen hΩ hq` equals the expectation of the `j`-th interior symbol coefficients
of `(q s).greenOp hΩ`. -/
theorem interiorSymbolCoeff_averagedSchrodingerGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq) j x ξ =
      ∫ s, interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (q s)) j x ξ ∂μ :=
  (averagedSchrodingerSymbol_int_and_eq hΩ hq j x ξ).2

/-- Principal interior symbol (`j = 0`) of `averagedSchrodingerGreen hΩ hq`: `|ξ|⁻²`. -/
theorem interiorSymbolCoeff_averagedSchrodingerGreen_zero {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq) 0 x ξ =
      ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  rw [interiorSymbolCoeff_averagedSchrodingerGreen hΩ hq 0 x ξ]
  simp_rw [interiorSymbolCoeff_schrodingerGreen_zero hΩ _ hx hξ]
  simp

/-- Order-`-3` interior symbol (`j = 1`) of `averagedSchrodingerGreen hΩ hq`: identically `0`. -/
theorem interiorSymbolCoeff_averagedSchrodingerGreen_one {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq) 1 x ξ = 0 := by
  rw [interiorSymbolCoeff_averagedSchrodingerGreen hΩ hq 1 x ξ]
  simp_rw [interiorSymbolCoeff_schrodingerGreen_one hΩ _ x ξ]
  simp

/-- Order-`-4` interior symbol (`j = 2`) of `averagedSchrodingerGreen hΩ hq`:
`-(E q)(x) |ξ|⁻⁴`. -/
theorem interiorSymbolCoeff_averagedSchrodingerGreen_two {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq) 2 x ξ =
      ((-(meanSmoothNonnegPotential hΩ hq).eval x * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
  rw [interiorSymbolCoeff_averagedSchrodingerGreen hΩ hq 2 x ξ]
  simp_rw [interiorSymbolCoeff_schrodingerGreen_two hΩ _ hx hξ]
  have hint := integrable_smoothNonnegPotential_eval hΩ hq hx
  have hcast : (fun s ↦ ((-(q s).eval x * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) =
      fun s ↦ Complex.ofRealCLM ((q s).eval x) * ((-‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
    funext s; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hint_eq : ∫ s, Complex.ofRealCLM ((q s).eval x) ∂μ =
      ((meanSmoothNonnegPotential hΩ hq).eval x : ℂ) := by
    rw [Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply,
      meanSmoothNonnegPotential_eval]
  rw [hcast, integral_mul_const, hint_eq]
  push_cast; ring

end AveragedSchrodingerSymbols

/-! ### 3. Averaged Conductivity Green's Operator Symbols -/

section AveragedConductivitySymbols

/-- Right-smoothing interior symbol companion for $\overline{R} = \mathbb{E} R_\gamma$, used to
define canonical homogeneous symbol
coefficients `interiorSymbolCoeff`. See `isInteriorClassicalPsiDO_averagedConductivityGreen` for
the full two-sided localized classical pseudodifferential operator property
($\chi \overline{R} \psi$ modulo $H^{-M} \to H^N$ smoothing for all $M, N \in \mathbb{N}$). -/
theorem hasInteriorRightSymbol_averagedConductivityGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ) :
    HasInteriorRightSymbol Ω (averagedConductivityGreen hΩ hγ) (-2) (by norm_num) := by
  obtain ⟨γ', c₀, G, hc₀, hG0, hγ'_meas, hγ'_ae, hγ'_lo, hγ'_bd⟩ :=
    truncatedConductivityFamily hΩ hγ
  have hγ' : IsUniformlyBoundedConductivity hΩ μ γ' :=
    ⟨hγ'_meas, fun N ↦ ⟨G N, .of_forall fun s ↦ hγ'_bd s N⟩, c₀, hc₀,
      .of_forall fun s x ↦ hγ'_lo s x⟩
  let q' : 𝒳 → SmoothNonnegPotential Ω := fun _ ↦ 0
  have hq' : IsUniformlyCNBoundedPotential hΩ μ q' := .const hΩ μ 0
  have hAll : ∀ s, CNBoundsOn hΩ (γ' s) (q' s) c₀ G (fun _ ↦ 0) := fun s ↦
    CNBoundsOn.mk hc₀ (hγ'_lo s) (hγ'_bd s) fun N ↦ by
      dsimp only [q']
      rw [SmoothNonnegPotential.zero_toSmooth]
      simpa using (SmoothOnClosure.cNorm_smul hΩ N 0 0).le
  obtain ⟨C_T, -, hC_T⟩ := conductivityGreen_norm_bound hΩ hc₀
  have hT_bd : ∀ s, ‖(γ' s).greenOp hΩ‖ ≤ C_T := fun s ↦ hC_T (γ' s) (hγ'_lo s)
  have hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪(γ' s).greenOp hΩ a, b⟫_ℝ) μ :=
    inner_operator_integrable_of_bound
      ((SmoothPosConductivity.continuous_greenOp hΩ).measurable.comp hγ'_meas) hT_bd
  have hT_exp : HasWeakHilbertExpectation μ (fun s ↦ (γ' s).greenOp hΩ) :=
    hasWeakHilbertExpectation_conductivityGreen hΩ hγ'
  have hSym' := hasInteriorRightSymbol_weakExp_of_cnBoundsOn hΩ hγ' hq' hc₀ hG0 (fun _ ↦ le_rfl)
    hAll hT_exp hT_int hT_bd fun s η_ext u hu huΩ hη ↦ by
      rw [show q' s = 0 from rfl, divSchrodApplySchwartz_smoothExt_zero_right _ _ η_ext hu hη]
      exact extendComplexOp_conductivityGreen_divSchrodDiff hΩ (γ' s) hu huΩ hη
  have heq : weakHilbertExpectation hT_exp = averagedConductivityGreen hΩ hγ := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [inner_weakHilbertExpectation, inner_averagedConductivityGreen hΩ hγ]
    exact integral_congr_ae (hγ'_ae.mono fun s hs ↦ by dsimp only; rw [hs])
  exact hasInteriorRightSymbol_cast heq hSym'

private lemma averagedConductivitySymbol_int_and_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    Integrable (fun s ↦
        interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ (γ s)) j x ξ) μ ∧
      interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) j x ξ =
        ∫ s, interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ (γ s)) j x ξ ∂μ := by
  obtain ⟨γ', c₀, G, hc₀, hG0, hγ'_meas, hγ'_ae, hγ'_lo, hγ'_bd⟩ :=
    truncatedConductivityFamily hΩ hγ
  have hγ' : IsUniformlyBoundedConductivity hΩ μ γ' :=
    ⟨hγ'_meas, fun N ↦ ⟨G N, .of_forall fun s ↦ hγ'_bd s N⟩, c₀, hc₀,
      .of_forall fun s x ↦ hγ'_lo s x⟩
  let q' : 𝒳 → SmoothNonnegPotential Ω := fun _ ↦ 0
  have hq' : IsUniformlyCNBoundedPotential hΩ μ q' := .const hΩ μ 0
  have hAll : ∀ s, CNBoundsOn hΩ (γ' s) (q' s) c₀ G (fun _ ↦ 0) := fun s ↦
    CNBoundsOn.mk hc₀ (hγ'_lo s) (hγ'_bd s) fun N ↦ by
      dsimp only [q']
      rw [SmoothNonnegPotential.zero_toSmooth]
      simpa using (SmoothOnClosure.cNorm_smul hΩ N 0 0).le
  obtain ⟨C_T, -, hC_T⟩ := conductivityGreen_norm_bound hΩ hc₀
  have hT_bd : ∀ s, ‖(γ' s).greenOp hΩ‖ ≤ C_T := fun s ↦ hC_T (γ' s) (hγ'_lo s)
  have hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪(γ' s).greenOp hΩ a, b⟫_ℝ) μ :=
    inner_operator_integrable_of_bound
      ((SmoothPosConductivity.continuous_greenOp hΩ).measurable.comp hγ'_meas) hT_bd
  have hT_exp : HasWeakHilbertExpectation μ (fun s ↦ (γ' s).greenOp hΩ) :=
    hasWeakHilbertExpectation_conductivityGreen hΩ hγ'
  have hPDE : ∀ (s : 𝒳) (η_ext : 𝓓(Ω, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ))
      (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
      tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)) →
      (∀ y ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ z in 𝓝 y, η_ext z = 1) →
      extendComplexOp Ω ((γ' s).greenOp hΩ)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity (γ' s) η_ext)
            (smoothExtPotential (q' s) η_ext)
            (contDiff_smoothExtConductivity (γ' s) η_ext)
            (contDiff_smoothExtPotential (q' s) η_ext) u hu)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u := fun s η_ext u hu huΩ hη ↦ by
    rw [show q' s = 0 from rfl, divSchrodApplySchwartz_smoothExt_zero_right _ _ η_ext hu hη]
    exact extendComplexOp_conductivityGreen_divSchrodDiff hΩ (γ' s) hu huΩ hη
  have hSym' := hasInteriorRightSymbol_weakExp_of_cnBoundsOn hΩ hγ' hq' hc₀ hG0 (fun _ ↦ le_rfl)
    hAll hT_exp hT_int hT_bd hPDE
  obtain ⟨hI', hEq'⟩ := integrable_and_interiorSymbolCoeff_weakExp_of_cnBoundsOn hΩ hγ' hq' hc₀ hG0
    (fun _ ↦ le_rfl) hAll hT_exp hT_int hT_bd hSym'
    (fun s ↦ hasInteriorRightSymbol_conductivityGreen hΩ (γ' s)) hPDE j x ξ
  have heq : averagedConductivityGreen hΩ hγ = weakHilbertExpectation hT_exp := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [inner_averagedConductivityGreen hΩ hγ, inner_weakHilbertExpectation]
    exact integral_congr_ae (hγ'_ae.mono fun s hs ↦ by dsimp only; rw [hs])
  have hae :
      (fun s ↦ interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ (γ' s)) j x ξ)
      =ᵐ[μ] fun s ↦
        interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ (γ s)) j x ξ :=
    hγ'_ae.mono fun s hs ↦
      interiorSymbolCoeff_cast (congrArg (fun p : SmoothPosConductivity Ω ↦ p.greenOp hΩ) hs)
        _ _ j x ξ
  have hlhs : interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) j x ξ =
      interiorSymbolCoeff hSym' j x ξ :=
    interiorSymbolCoeff_cast heq _ _ j x ξ
  exact ⟨hI'.congr hae, hlhs.trans (hEq'.trans (integral_congr_ae hae))⟩

/-- Measurability and Bochner integrability of each realization's canonical `j`-th interior symbol
coefficient `s ↦ interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ (γ s)) j x ξ`.
-/
theorem integrable_interiorSymbolCoeff_conductivityGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    Integrable (fun s ↦
      interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ (γ s)) j x ξ) μ :=
  (averagedConductivitySymbol_int_and_eq hΩ hγ j x ξ).1

/-- **Termwise symbol averaging for $\overline{R} = \mathbb{E} R_\gamma$**: the canonical `j`-th
interior symbol coefficient of
`averagedConductivityGreen hΩ hγ` equals the expectation of the `j`-th interior symbol coefficients
of `(γ s).greenOp hΩ`. -/
theorem interiorSymbolCoeff_averagedConductivityGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) j x ξ =
      ∫ s, interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ (γ s)) j x ξ ∂μ :=
  (averagedConductivitySymbol_int_and_eq hΩ hγ j x ξ).2

/-- Principal interior symbol (`j = 0`) of `averagedConductivityGreen hΩ hγ`: `m(x) |ξ|⁻²` where
`m = E(γ⁻¹)`. -/
theorem interiorSymbolCoeff_averagedConductivityGreen_zero {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) 0 x ξ =
      (((meanInvConductivity hΩ hγ).eval x * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  rw [interiorSymbolCoeff_averagedConductivityGreen hΩ hγ 0 x ξ]
  simp_rw [interiorSymbolCoeff_conductivityGreen_zero hΩ _ hx hξ]
  have hint := integrable_smoothPosConductivity_inv_eval hΩ hγ hx
  have hcast : (fun s ↦ ((((γ s).invOfIsBounded hΩ).eval x * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) =
      fun s ↦ Complex.ofRealCLM (((γ s).invOfIsBounded hΩ).eval x) *
        ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
    funext s; simp only [Complex.ofRealCLM_apply]; push_cast; rfl
  have hm : (meanInvConductivity hΩ hγ).eval x = ∫ s, ((γ s).invOfIsBounded hΩ).eval x ∂μ := by
    rw [meanInvConductivity_eval_of_mem hΩ hγ hx]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [SmoothPosConductivity.eval_of_mem (γ s) hx, SmoothPosConductivity.eval_of_mem _ hx,
      SmoothPosConductivity.invOfIsBounded_apply]
  have hint_eq : ∫ s, Complex.ofRealCLM (((γ s).invOfIsBounded hΩ).eval x) ∂μ =
      ((meanInvConductivity hΩ hγ).eval x : ℂ) := by
    rw [Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, hm]
  rw [hcast, integral_mul_const, hint_eq]
  push_cast; rfl

/-- Order-`-3` interior symbol (`j = 1`) of `averagedConductivityGreen hΩ hγ`: `i (∇m(x) · ξ)
|ξ|⁻⁴` where `m = E(γ⁻¹)`. -/
theorem interiorSymbolCoeff_averagedConductivityGreen_one {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) 1 x ξ =
      Complex.I *
        ∑ j : Fin n,
          ((lineDeriv ℝ (meanInvConductivity hΩ hγ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
            ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
  rw [interiorSymbolCoeff_averagedConductivityGreen hΩ hγ 1 x ξ]
  simp_rw [interiorSymbolCoeff_conductivityGreen_one hΩ _ hx hξ]
  have hld_eq : ∀ (a : SmoothPosConductivity Ω) (j : Fin n),
      lineDeriv ℝ a.eval x (eVec j) = TauCeti.coordinateDeriv [j] a.eval x := fun a j ↦ by
    have hd : DifferentiableAt ℝ a.eval x :=
      (a.contDiffOn_eval.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hd.lineDeriv_eq_fderiv]
  have hterm_int : ∀ j : Fin n, Integrable (fun s ↦
      ((TauCeti.coordinateDeriv [j] ((γ s).invOfIsBounded hΩ).eval x * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
        ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) μ := fun j ↦ by
    have hcast : (fun s ↦
        ((TauCeti.coordinateDeriv [j] ((γ s).invOfIsBounded hΩ).eval x * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
          ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) =
        fun s ↦ Complex.ofRealCLM (TauCeti.coordinateDeriv [j] ((γ s).invOfIsBounded hΩ).eval x) *
          ((⟪ξ, eVec j⟫_ℝ * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
      funext s; simp only [Complex.ofRealCLM_apply]; push_cast; ring
    rw [hcast]
    exact (Complex.ofRealCLM.integrable_comp
      (integrable_smoothPosConductivity_inv_coordDeriv_eval hΩ hγ [j] hx)).mul_const _
  simp_rw [hld_eq _ _]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hterm_int j]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : (fun s ↦
      ((TauCeti.coordinateDeriv [j] ((γ s).invOfIsBounded hΩ).eval x * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
        ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) =
      fun s ↦ Complex.ofRealCLM (TauCeti.coordinateDeriv [j] ((γ s).invOfIsBounded hΩ).eval x) *
        ((⟪ξ, eVec j⟫_ℝ * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
    funext s; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hint_j := integrable_smoothPosConductivity_inv_coordDeriv_eval hΩ hγ [j] hx
  have hint_eq : ∫ s, Complex.ofRealCLM
      (TauCeti.coordinateDeriv [j] ((γ s).invOfIsBounded hΩ).eval x) ∂μ =
      ((TauCeti.coordinateDeriv [j] (meanInvConductivity hΩ hγ).eval x : ℝ) : ℂ) := by
    rw [Complex.ofRealCLM.integral_comp_comm hint_j, Complex.ofRealCLM_apply,
      coordinateDeriv_meanInvConductivity_eval hΩ hγ [j] hx]
  rw [hcast, integral_mul_const, hint_eq]
  push_cast; ring

private lemma coordinateDeriv2_eq_fderiv2_of_contDiffOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {f : CoordinateSpace n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {x : CoordinateSpace n} (hx : x ∈ Ω) (i j : Fin n) :
    TauCeti.coordinateDeriv [i, j] f x = fderiv ℝ (fderiv ℝ f) x (eVec i) (eVec j) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen Ω.isOpen (m := 1) (by simp)).contDiffAt
      (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  let ev : (CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eVec j)
  have hhas : HasFDerivAt (fun y ↦ fderiv ℝ f y (eVec j))
      (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x hfd.hasFDerivAt
  have hfun : TauCeti.coordinateDeriv [j] f = fun y ↦ fderiv ℝ f y (eVec j) :=
    funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [TauCeti.coordinateDeriv_cons, hfun, hhas.fderiv]
  rfl

private lemma laplacian_eq_sum_coordinateDeriv_of_contDiffOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {f : CoordinateSpace n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {x : CoordinateSpace n} (hx : x ∈ Ω) :
    Δ f x = ∑ j : Fin n, TauCeti.coordinateDeriv [j, j] f x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen Ω.isOpen (m := 1) (by simp)).contDiffAt
      (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hfd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply]
  rw [TauCeti.coordinateDeriv_cons,
    show TauCeti.coordinateDeriv [j] f = fun y ↦ fderiv ℝ f y (eVec j) from
      funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]]

private lemma iteratedFDeriv_two_eq_sum_coordinateDeriv_of_contDiffOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {f : CoordinateSpace n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {x : CoordinateSpace n} (hx : x ∈ Ω) (ξ : CoordinateSpace n) :
    iteratedFDeriv ℝ 2 f x ![ξ, ξ] =
      ∑ i : Fin n, ∑ j : Fin n,
        ⟪ξ, eVec i⟫_ℝ * ⟪ξ, eVec j⟫_ℝ * TauCeti.coordinateDeriv [i, j] f x := by
  have hbas : ξ = ∑ i : Fin n, ⟪ξ, eVec i⟫_ℝ • eVec i := by
    have h0 := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' ξ).symm
    simp only [EuclideanSpace.basisFun_apply] at h0
    simpa only [real_inner_comm (eVec _)] using h0
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := congrArg (fun v ↦ fderiv ℝ (fderiv ℝ f) x v ξ) hbas
  have h2 := congrArg (fderiv ℝ (fderiv ℝ f) x (∑ i : Fin n, ⟪ξ, eVec i⟫_ℝ • eVec i)) hbas
  rw [h1, h2]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hf2 : ContDiffAt ℝ (2 : WithTop ℕ∞) f x :=
    (hf.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp)
  have hsym := (hf2.isSymmSndFDerivAt (by simp) (x := x)).eq
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordinateDeriv2_eq_fderiv2_of_contDiffOn hf hx i j, hsym (eVec j) (eVec i)]
  ring

private lemma meas_and_bound_inv_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      Measurable (fun s ↦ (((γ s).invOfIsBounded hΩ).eval x)⁻¹) ∧
      ∀ᵐ s ∂μ, |(((γ s).invOfIsBounded hΩ).eval x)⁻¹| ≤ B₀ := by
  obtain ⟨C₀, hC₀⟩ := hγ.2.1 0
  have heq : (fun s ↦ (((γ s).invOfIsBounded hΩ).eval x)⁻¹) = fun s ↦ (γ s).toSmooth.eval x := by
    funext s
    rw [SmoothPosConductivity.eval_of_mem _ hx, SmoothPosConductivity.invOfIsBounded_apply,
      inv_inv, ← SmoothPosConductivity.toSmooth_apply, SmoothOnClosure.eval_of_mem _ hx]
  refine ⟨max 0 C₀, le_max_left 0 C₀, ?_, ?_⟩
  · rw [heq]
    exact (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      (SmoothPosConductivity.continuous_toSmooth.measurable.comp hγ.1)
  · filter_upwards [hC₀] with s hs
    rw [congrFun heq s, SmoothOnClosure.eval_of_mem _ hx]
    exact ((γ s).toSmooth.abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩).trans
      (hs.trans (le_max_right 0 C₀))

private lemma meas_and_bound_inv_lineDeriv {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (j : Fin n) {x : CoordinateSpace n}
    (hx : x ∈ Ω) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧
      Measurable (fun s ↦ lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j)) ∧
      ∀ᵐ s ∂μ, |lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j)| ≤ B₁ := by
  have hinv := hγ.invOfIsBounded
  obtain ⟨C₁, hC₁⟩ := hinv.2.1 1
  have heq : (fun s ↦ lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j)) =
      fun s ↦ (((γ s).invOfIsBounded hΩ).toSmooth.iteratedCoordDeriv [j]).eval x := by
    funext s
    have hd : DifferentiableAt ℝ ((γ s).invOfIsBounded hΩ).eval x :=
      (((γ s).invOfIsBounded hΩ).contDiffOn_eval.contDiffAt
        (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hev : ((γ s).invOfIsBounded hΩ).eval =ᶠ[𝓝 x]
        ((γ s).invOfIsBounded hΩ).toSmooth.eval :=
      Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦
        ((γ s).invOfIsBounded hΩ).eval_eq_toSmooth_eval_on (subset_closure hy)
    rw [hd.lineDeriv_eq_fderiv, ← TauCeti.coordinateDeriv_nil (((γ s).invOfIsBounded hΩ).eval),
      ← TauCeti.coordinateDeriv_cons j [], (hev.coordinateDeriv [j]).self_of_nhds,
      ← SmoothOnClosure.iteratedCoordDeriv_eval_of_mem [j] _ hx]
  refine ⟨max 0 C₁, le_max_left 0 C₁, ?_, ?_⟩
  · rw [heq]
    exact (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      ((SmoothOnClosure.continuous_iteratedCoordDeriv [j]).measurable.comp
        (SmoothPosConductivity.continuous_toSmooth.measurable.comp hinv.1))
  · filter_upwards [hC₁] with s hs
    rw [congrFun heq s, SmoothOnClosure.eval_of_mem _ hx]
    have hle := (((γ s).invOfIsBounded hΩ).toSmooth.iteratedCoordDeriv [j]).abs_apply_le_cNorm hΩ
      0 ⟨x, subset_closure hx⟩
    have hcd := ((γ s).invOfIsBounded hΩ).toSmooth.cNorm_iteratedCoordDeriv_le hΩ 0 [j]
    rw [zero_add, List.length_singleton] at hcd
    exact (hle.trans hcd).trans (hs.trans (le_max_right 0 C₁))

/-- Bochner integrability of `s ↦ (a_s(x))⁻¹ * |∇a_s(x)|²` at `x ∈ Ω` under
`IsUniformlyBoundedConductivity`. -/
theorem integrable_inv_mul_sum_sq_lineDeriv_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    Integrable (fun s ↦ (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
      ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2) μ := by
  obtain ⟨B₀, hB₀, hm₀, hbd₀⟩ := meas_and_bound_inv_eval hΩ hγ hx
  have hterm : ∀ j : Fin n, Integrable (fun s ↦ (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
      lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2) μ := fun j ↦ by
    obtain ⟨B₁, hB₁, hm₁, hbd₁⟩ := meas_and_bound_inv_lineDeriv hΩ hγ j hx
    refine (integrable_const (B₀ * B₁ ^ 2)).mono'
      (hm₀.mul (hm₁.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hbd₀, hbd₁] with s hs0 hs1
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul hs0 (pow_le_pow_left₀ (abs_nonneg _) hs1 2) (by positivity) hB₀
  have hsum : (fun s ↦ (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
      ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2) =
      fun s ↦ ∑ j : Fin n, (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
        lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2 := by
    funext s; rw [Finset.mul_sum]
  rw [hsum]
  exact integrable_finsetSum _ fun j _ ↦ hterm j

/-- Bochner integrability of `s ↦ (a_s(x))⁻¹ * (∇a_s(x) · ξ)²` at `x ∈ Ω` under
`IsUniformlyBoundedConductivity`. -/
theorem integrable_inv_mul_sum_inner_sq_lineDeriv_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (ξ : CoordinateSpace n) :
    Integrable (fun s ↦ (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
      (∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2)
      μ := by
  obtain ⟨B₀, hB₀, hm₀, hbd₀⟩ := meas_and_bound_inv_eval hΩ hγ hx
  choose B₁ hB₁ using fun j : Fin n ↦ meas_and_bound_inv_lineDeriv hΩ hγ j hx
  have hm_sum : Measurable (fun s ↦
      ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) :=
    Finset.measurable_sum _ fun j _ ↦ (hB₁ j).2.1.mul measurable_const
  let M : ℝ := ∑ j : Fin n, B₁ j * |⟪ξ, eVec j⟫_ℝ|
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB₁ j).1 (abs_nonneg _)
  have hae_sum : ∀ᵐ s ∂μ,
      |∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ| ≤
        M := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hB₁ j).2.2] with s hs
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hs j) (abs_nonneg _)
  refine (integrable_const (B₀ * M ^ 2)).mono'
    (hm₀.mul (hm_sum.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [hbd₀, hae_sum] with s hs0 hs1
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul hs0 (pow_le_pow_left₀ (abs_nonneg _) hs1 2) (by positivity) hB₀

/-- Order-`-4` interior symbol (`j = 2`) of `averagedConductivityGreen hΩ hγ` in terms of
`m = E(γ⁻¹)` and the pointwise averaged gradient quadratics of `a = γ⁻¹`. -/
theorem interiorSymbolCoeff_averagedConductivityGreen_two {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    let m := meanInvConductivity hΩ hγ
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) 2 x ξ =
      ((((Δ m.eval x - ∫ s, (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
            ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2 ∂μ) *
          ‖ξ‖ ^ (-4 : ℝ) +
        (-2 * iteratedFDeriv ℝ 2 m.eval x ![ξ, ξ] +
          ∫ s, (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
            (∑ j : Fin n,
              lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2 ∂μ) *
          ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) := by
  intro m
  rw [interiorSymbolCoeff_averagedConductivityGreen hΩ hγ 2 x ξ]
  simp_rw [interiorSymbolCoeff_conductivityGreen_two hΩ _ hx hξ]
  have hint_lap : Integrable (fun s ↦ Δ ((γ s).invOfIsBounded hΩ).eval x) μ := by
    have heq : (fun s ↦ Δ ((γ s).invOfIsBounded hΩ).eval x) =
        fun s ↦ ∑ j : Fin n, TauCeti.coordinateDeriv [j, j] ((γ s).invOfIsBounded hΩ).eval x :=
      funext fun s ↦ laplacian_eq_sum_coordinateDeriv_of_contDiffOn
        ((γ s).invOfIsBounded hΩ).contDiffOn_eval hx
    rw [heq]
    exact integrable_finsetSum _ fun j _ ↦
      integrable_smoothPosConductivity_inv_coordDeriv_eval hΩ hγ [j, j] hx
  have hmean_lap : Δ m.eval x = ∫ s, Δ ((γ s).invOfIsBounded hΩ).eval x ∂μ := by
    rw [laplacian_eq_sum_coordinateDeriv_of_contDiffOn m.contDiffOn_eval hx]
    dsimp only [m]
    simp_rw [coordinateDeriv_meanInvConductivity_eval hΩ hγ _ hx]
    rw [← integral_finsetSum _ fun j _ ↦
      integrable_smoothPosConductivity_inv_coordDeriv_eval hΩ hγ [j, j] hx]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    exact (laplacian_eq_sum_coordinateDeriv_of_contDiffOn
      ((γ s).invOfIsBounded hΩ).contDiffOn_eval hx).symm
  have hint_f2 : Integrable
      (fun s ↦ iteratedFDeriv ℝ 2 ((γ s).invOfIsBounded hΩ).eval x ![ξ, ξ]) μ := by
    have heq : (fun s ↦ iteratedFDeriv ℝ 2 ((γ s).invOfIsBounded hΩ).eval x ![ξ, ξ]) =
        fun s ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ, eVec i⟫_ℝ * ⟪ξ, eVec j⟫_ℝ *
          TauCeti.coordinateDeriv [i, j] ((γ s).invOfIsBounded hΩ).eval x :=
      funext fun s ↦ iteratedFDeriv_two_eq_sum_coordinateDeriv_of_contDiffOn
        ((γ s).invOfIsBounded hΩ).contDiffOn_eval hx ξ
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_smoothPosConductivity_inv_coordDeriv_eval hΩ hγ [i, j] hx).const_mul _
  have hmean_f2 : iteratedFDeriv ℝ 2 m.eval x ![ξ, ξ] =
      ∫ s, iteratedFDeriv ℝ 2 ((γ s).invOfIsBounded hΩ).eval x ![ξ, ξ] ∂μ := by
    rw [iteratedFDeriv_two_eq_sum_coordinateDeriv_of_contDiffOn m.contDiffOn_eval hx ξ]
    dsimp only [m]
    simp_rw [coordinateDeriv_meanInvConductivity_eval hΩ hγ _ hx, ← integral_const_mul]
    have hsum_in : ∀ i : Fin n,
        ∑ j : Fin n, ∫ s, ⟪ξ, eVec i⟫_ℝ * ⟪ξ, eVec j⟫_ℝ *
            TauCeti.coordinateDeriv [i, j] ((γ s).invOfIsBounded hΩ).eval x ∂μ =
          ∫ s, ∑ j : Fin n, ⟪ξ, eVec i⟫_ℝ * ⟪ξ, eVec j⟫_ℝ *
            TauCeti.coordinateDeriv [i, j] ((γ s).invOfIsBounded hΩ).eval x ∂μ := fun i ↦
      (integral_finsetSum _ fun j _ ↦
        (integrable_smoothPosConductivity_inv_coordDeriv_eval hΩ hγ [i, j] hx).const_mul _).symm
    simp_rw [hsum_in]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_smoothPosConductivity_inv_coordDeriv_eval hΩ hγ [i, j] hx).const_mul _]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    exact (iteratedFDeriv_two_eq_sum_coordinateDeriv_of_contDiffOn
      ((γ s).invOfIsBounded hΩ).contDiffOn_eval hx ξ).symm
  have hint_sq := integrable_inv_mul_sum_sq_lineDeriv_eval hΩ hγ hx
  have hint_in := integrable_inv_mul_sum_inner_sq_lineDeriv_eval hΩ hγ hx ξ
  have hint_sub : Integrable (fun s ↦
      Δ ((γ s).invOfIsBounded hΩ).eval x - (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
        ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2) μ :=
    hint_lap.sub hint_sq
  have hint_add2 : Integrable (fun s ↦
      -2 * iteratedFDeriv ℝ 2 ((γ s).invOfIsBounded hΩ).eval x ![ξ, ξ] +
        (((γ s).invOfIsBounded hΩ).eval x)⁻¹ * (∑ j : Fin n,
          lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2) μ :=
    (hint_f2.const_mul (-2)).add hint_in
  have hint_A : Integrable (fun s ↦
      (Δ ((γ s).invOfIsBounded hΩ).eval x - (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
        ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2) *
        ‖ξ‖ ^ (-4 : ℝ)) μ := hint_sub.mul_const _
  have hint_B : Integrable (fun s ↦
      (-2 * iteratedFDeriv ℝ 2 ((γ s).invOfIsBounded hΩ).eval x ![ξ, ξ] +
        (((γ s).invOfIsBounded hΩ).eval x)⁻¹ * (∑ j : Fin n,
          lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2) *
        ‖ξ‖ ^ (-6 : ℝ)) μ := hint_add2.mul_const _
  have hint_real : Integrable (fun s ↦
      (Δ ((γ s).invOfIsBounded hΩ).eval x - (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
        ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2) *
        ‖ξ‖ ^ (-4 : ℝ) +
      (-2 * iteratedFDeriv ℝ 2 ((γ s).invOfIsBounded hΩ).eval x ![ξ, ξ] +
        (((γ s).invOfIsBounded hΩ).eval x)⁻¹ * (∑ j : Fin n,
          lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2) *
        ‖ξ‖ ^ (-6 : ℝ)) μ := hint_A.add hint_B
  have hfun : (fun s ↦
      ((((Δ ((γ s).invOfIsBounded hΩ).eval x - (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
        ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2) *
        ‖ξ‖ ^ (-4 : ℝ) +
      (-2 * iteratedFDeriv ℝ 2 ((γ s).invOfIsBounded hΩ).eval x ![ξ, ξ] +
        (((γ s).invOfIsBounded hΩ).eval x)⁻¹ * (∑ j : Fin n,
          lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2) *
        ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ))) =
      fun s ↦ Complex.ofRealCLM (
        (Δ ((γ s).invOfIsBounded hΩ).eval x - (((γ s).invOfIsBounded hΩ).eval x)⁻¹ *
          ∑ j : Fin n, lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) ^ 2) *
          ‖ξ‖ ^ (-4 : ℝ) +
        (-2 * iteratedFDeriv ℝ 2 ((γ s).invOfIsBounded hΩ).eval x ![ξ, ξ] +
          (((γ s).invOfIsBounded hΩ).eval x)⁻¹ * (∑ j : Fin n,
            lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2) *
          ‖ξ‖ ^ (-6 : ℝ)) := rfl
  rw [hfun, Complex.ofRealCLM.integral_comp_comm hint_real, Complex.ofRealCLM_apply]
  congr 1
  rw [integral_add hint_A hint_B, integral_mul_const, integral_mul_const,
    integral_sub hint_lap hint_sq, integral_add (hint_f2.const_mul (-2)) hint_in,
    integral_const_mul, ← hmean_lap, ← hmean_f2]

end AveragedConductivitySymbols

/-! ### 4. Two-Sided Bridges to `IsInteriorClassicalPsiDO` -/

section TwoSidedBridges

/-- Any symmetric bounded operator `T : L²(Ω) →L[ℝ] L²(Ω)` acting as a left inverse to
`-∇·(γ_ext ∇) + q_ext` on compactly supported interior Schwartz functions under `CNBoundsOn` is a
two-sided interior classical pseudodifferential operator of order `-2`. -/
theorem isInteriorClassicalPsiDO_det_of_cnBoundsOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hCN : CNBoundsOn hΩ γ q c₀ G Q) (T : L2Space Ω →L[ℝ] L2Space Ω)
    (hT_symm : ∀ a b : L2Space Ω, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ)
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
    IsInteriorClassicalPsiDO Ω T (-2) (by norm_num) := by
  rw [isInteriorClassicalPsiDO_iff]
  let B := coeffBoundTable (n := n) c₀ G Q
  let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  let χ₀ : FrequencyCutoff (CoordinateSpace n) := default
  let χ_b : FrequencyCutoff (CoordinateSpace n) := default
  intro χ ψ hχψ
  obtain ⟨η, η_ext, hψ_sub, hη_sub, hη_ext_rng⟩ := exists_cutoff_chain_of_test ψ
  let hSat := satisfiesBoundTable_evalSOC hΩ hCN
  let b_cl := borelSepParamClassical η χ₀ χ_b B hB hSat
  have hb_cl : b_cl.toSymbol.HasCompactSpatialSupport := by
    rw [toSymbol_borelSepParamClassical]
    exact hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB hSat
  let b_r := rightSharpCutoff b_cl ψ
  have hb_r := hasCompactSpatialSupport_rightSharpCutoff b_cl hb_cl ψ
  let b := leftSpatialMulClassical χ b_r
  have hb := hasCompactSpatialSupport_leftSpatialMulClassical χ b_r
  refine ⟨tsupport (χ : CoordinateSpace n → ℝ), b, hb, χ.hasCompactSupport.isCompact,
    χ.tsupport_subset,
    fun x hx ξ ↦ coefficient_toSymbol_leftSpatialMulClassical_eq_zero_of_notMem χ b_r hx ξ,
    (isSmoothingH0Op_iff _).mpr fun M N ↦ ?_⟩
  obtain ⟨_, _, _, _, hUnif⟩ :=
    exists_uniform_divSchrod_twoSided_remainder_bound hΩ hχψ hψ_sub hη_sub hη_ext_rng χ₀ χ_b hc₀ hG
      hQ M N
  obtain ⟨R_MN, hR_MN, -⟩ := hUnif hCN T hT_symm fun u hu hu_sub ↦
    hPDE η_ext u hu (hu_sub.trans η.tsupport_subset) fun x hx ↦
      mem_interior_iff_mem_nhds.mp (hη_sub (hu_sub hx))
  refine ⟨R_MN, ?_⟩
  rw [← smulLeftCLM_comp_quantizeSobolev_eq_leftSpatialMulClassical (by norm_num : (-2 : ℝ) ≤ 0)
      χ b_r hb_r,
    inclusion_quantizeSobolev_rightSharpCutoff b_cl hb_cl ψ,
    ← ContinuousLinearMap.comp_sub]
  simpa only [b_cl, toSymbol_borelSepParamClassical] using hR_MN

/-- Weak expectation of a uniformly norm-bounded family of symmetric left inverses `T s` under
uniform `CNBoundsOn` is a two-sided interior classical pseudodifferential operator of order `-2`. -/
theorem isInteriorClassicalPsiDO_weakExp_of_cnBoundsOn {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (hAll : ∀ s, CNBoundsOn hΩ (γ s) (q s) c₀ G Q)
    {T : 𝒳 → L2Space Ω →L[ℝ] L2Space Ω} (hT_exp : HasWeakHilbertExpectation μ T)
    (hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪T s a, b⟫_ℝ) μ)
    {C_T : ℝ} (hT_bd : ∀ s, ‖T s‖ ≤ C_T)
    (hT_symm : ∀ (s : 𝒳) (a b : L2Space Ω), ⟪T s a, b⟫_ℝ = ⟪a, T s b⟫_ℝ)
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
    IsInteriorClassicalPsiDO Ω (weakHilbertExpectation hT_exp) (-2) (by norm_num) := by
  rw [isInteriorClassicalPsiDO_iff]
  let B := coeffBoundTable (n := n) c₀ G Q
  let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  let χ₀ : FrequencyCutoff (CoordinateSpace n) := default
  let χ_b : FrequencyCutoff (CoordinateSpace n) := default
  intro χ ψ hχψ
  obtain ⟨η, η_ext, hψ_sub, hη_sub, hη_ext_rng⟩ := exists_cutoff_chain_of_test ψ
  let hMean := satisfiesBoundTable_meanEvalSOC hΩ hγ hq hG hQ (.of_forall hAll)
  let b_avg_cl := borelSepParamClassical η χ₀ χ_b B hB hMean
  have hb_avg : b_avg_cl.toSymbol.HasCompactSpatialSupport := by
    rw [toSymbol_borelSepParamClassical]
    exact hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB hMean
  let b_r := rightSharpCutoff b_avg_cl ψ
  have hb_r := hasCompactSpatialSupport_rightSharpCutoff b_avg_cl hb_avg ψ
  let b := leftSpatialMulClassical χ b_r
  have hb := hasCompactSpatialSupport_leftSpatialMulClassical χ b_r
  refine ⟨tsupport (χ : CoordinateSpace n → ℝ), b, hb, χ.hasCompactSupport.isCompact,
    χ.tsupport_subset,
    fun x hx ξ ↦ coefficient_toSymbol_leftSpatialMulClassical_eq_zero_of_notMem χ b_r hx ξ, ?_⟩
  rw [← smulLeftCLM_comp_quantizeSobolev_eq_leftSpatialMulClassical (by norm_num : (-2 : ℝ) ≤ 0)
      χ b_r hb_r,
    inclusion_quantizeSobolev_rightSharpCutoff b_avg_cl hb_avg ψ,
    ← ContinuousLinearMap.comp_sub]
  let b_s : 𝒳 → Symbol n ℂ ℂ (-2) := fun s ↦
    borelSepParamSymbol η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ (hAll s))
  let hb_s : ∀ s, (b_s s).HasCompactSpatialSupport := fun s ↦
    hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB _
  let R : 𝒳 → H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) := fun s ↦
    BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L
      (extendComplexOp Ω (T s) ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          (b_s s).quantizeSobolev (hb_s s) 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
  let RBar : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L
      (extendComplexOp Ω (weakHilbertExpectation hT_exp) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b_avg_cl.toSymbol.quantizeSobolev hb_avg 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
  refine isSmoothingH0Op_of_uniform_weak_expectation_schwartz (μ := μ) R RBar ?_ ?_
  · intro φ₁ φ₂
    let uψ : 𝓢(CoordinateSpace n, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (testToSchwartzC ψ : CoordinateSpace n → ℂ) φ₁
    let vχ : 𝓢(CoordinateSpace n, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (testToSchwartzC χ : CoordinateSpace n → ℂ) φ₂
    have h1 := integrable_and_inner_extendComplexOp_weakExp hT_exp hT_int
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 uψ)
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 vχ)
    have h2 := inner_quantizeSobolev_borelSepParam_expectation hΩ hγ hq η χ₀ χ_b hc₀ hG hQ
      hAll uψ vχ
    have hR_eq : ∀ s,
        inner ℂ (R s (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ₁))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ₂) =
        inner ℂ (extendComplexOp Ω (T s) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 uψ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 vχ) -
        inner ℂ ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
            (b_s s).quantizeSobolev (hb_s s) 0)
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 uψ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 vχ) := fun s ↦ by
      dsimp only [R]
      rw [ContinuousLinearMap.comp_apply, inner_smulLeftCLM_testToSchwartzC_symm χ,
        smulLeftCLM_toBesselPotentialSpaceCLM' 0 (testToSchwartzC χ) φ₂, sub_apply,
        inner_sub_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        smulLeftCLM_toBesselPotentialSpaceCLM' 0 (testToSchwartzC ψ) φ₁]
    have hRBar_eq :
        inner ℂ (RBar (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ₁))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ₂) =
        inner ℂ (extendComplexOp Ω (weakHilbertExpectation hT_exp)
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 uψ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 vχ) -
        inner ℂ ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
            b_avg_cl.toSymbol.quantizeSobolev hb_avg 0)
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 uψ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 vχ) := by
      dsimp only [RBar]
      rw [ContinuousLinearMap.comp_apply, inner_smulLeftCLM_testToSchwartzC_symm χ,
        smulLeftCLM_toBesselPotentialSpaceCLM' 0 (testToSchwartzC χ) φ₂, sub_apply,
        inner_sub_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        smulLeftCLM_toBesselPotentialSpaceCLM' 0 (testToSchwartzC ψ) φ₁]
    have h2_avg :
        inner ℂ ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
            b_avg_cl.toSymbol.quantizeSobolev hb_avg 0)
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 uψ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 vχ) =
        ∫ s, inner ℂ ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
            (b_s s).quantizeSobolev (hb_s s) 0)
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 uψ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 vχ) ∂μ := by
      simpa only [b_avg_cl, b_s, hb_s, toSymbol_borelSepParamClassical] using h2.2
    refine ⟨(h1.1.sub h2.1).congr (.of_forall fun s ↦ (hR_eq s).symm), ?_⟩
    rw [hRBar_eq, h1.2, h2_avg, ← integral_sub h1.1 h2.1]
    exact integral_congr_ae (.of_forall fun s ↦ (hR_eq s).symm)
  · intro M N
    obtain ⟨C₁, C₂, hC₁0, hC₂0, hUnif⟩ :=
      exists_uniform_divSchrod_twoSided_remainder_bound hΩ hχψ hψ_sub hη_sub hη_ext_rng χ₀ χ_b hc₀
        hG hQ M N
    refine ⟨max 0 C_T * C₁ + C₂, add_nonneg (mul_nonneg (le_max_left 0 C_T) hC₁0) hC₂0,
      .of_forall fun s ↦ ?_⟩
    obtain ⟨R_MN, hR_MN_eq, hR_MN_bd⟩ := hUnif (hAll s) (T s) (hT_symm s) fun u hu hu_sub ↦
      hPDE s η_ext u hu (hu_sub.trans η.tsupport_subset) fun x hx ↦
        mem_interior_iff_mem_nhds.mp (hη_sub (hu_sub hx))
    exact ⟨R_MN, hR_MN_eq, hR_MN_bd.trans (add_le_add
      (mul_le_mul_of_nonneg_right ((hT_bd s).trans (le_max_right 0 C_T)) hC₁0) le_rfl)⟩

end TwoSidedBridges

/-! ### 5. Full Two-Sided Classical $\Psi$DO Theorems for Green's Operators -/

section TwoSidedGreenPsiDO

/-- Every deterministic Schrödinger Green's operator `q.greenOp hΩ` is a two-sided interior
classical pseudodifferential operator of order `-2` on `Ω`. -/
theorem isInteriorClassicalPsiDO_schrodingerGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q : SmoothNonnegPotential Ω) :
    IsInteriorClassicalPsiDO Ω (q.greenOp hΩ) (-2) (by norm_num) := by
  let G : ℕ → ℝ := fun N ↦ (1 : SmoothPosConductivity Ω).toSmooth.cNorm hΩ N
  let Q : ℕ → ℝ := fun N ↦ q.toSmooth.cNorm hΩ N
  have hCN : CNBoundsOn hΩ (1 : SmoothPosConductivity Ω) q 1 G Q :=
    CNBoundsOn.mk one_pos (fun x ↦ by simp) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  refine isInteriorClassicalPsiDO_det_of_cnBoundsOn hΩ 1 q one_pos
    (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _) (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _)
    hCN (q.greenOp hΩ) (q.inner_greenOp_left hΩ) fun η_ext u hu huΩ hη ↦ ?_
  rw [divSchrodApplySchwartz_smoothExt_one_left η_ext _ _ hu huΩ hη]
  exact extendComplexOp_schrodingerGreen_divSchrodDiff hΩ q hu huΩ hη

/-- **Averaged Schrödinger Green's operator is a classical $\Psi$DO of order $-2$**
(`\label{prop:averaged-G-well-defined}`, Proposition 5.1): for every
$\chi, \psi \in C_c^\infty(\Omega)$ with $\psi = 1$ near $\operatorname{supp} \chi$, the localized
operator $\chi \overline{G} \psi$ agrees with $\mathrm{Op}_0(b)$ for a compactly supported
classical symbol $b \in S_{\mathrm{cl}}^{-2}$ modulo a two-sided smoothing operator $R$ factoring
continuously through $H^{-M} \to H^N$ for all $M, N \in \mathbb{N}$ (hence mapping
$H^s \to H^{s+2}$ and $C_c^\infty \to C^\infty$). -/
theorem isInteriorClassicalPsiDO_averagedSchrodingerGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q) :
    IsInteriorClassicalPsiDO Ω (averagedSchrodingerGreen hΩ hq) (-2) (by norm_num) := by
  obtain ⟨q', Q, hQ0, hq'_meas, hq'_ae, hq'_bd⟩ := truncatedSchrodingerFamily hΩ hq
  have hq' : IsUniformlyCNBoundedPotential hΩ μ q' :=
    ⟨hq'_meas, fun N ↦ ⟨Q N, .of_forall fun s ↦ hq'_bd s N⟩⟩
  let γ' : 𝒳 → SmoothPosConductivity Ω := fun _ ↦ 1
  have hγ' : IsUniformlyBoundedConductivity hΩ μ γ' := .const hΩ μ 1
  obtain ⟨G, hG0, hG_bd⟩ : ∃ G : ℕ → ℝ,
      (∀ N, 0 ≤ G N) ∧ ∀ N, (1 : SmoothPosConductivity Ω).toSmooth.cNorm hΩ N ≤ G N :=
    ⟨_, fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _, fun _ ↦ le_rfl⟩
  have hAll : ∀ s, CNBoundsOn hΩ (γ' s) (q' s) 1 G Q := fun s ↦
    CNBoundsOn.mk one_pos (fun x ↦ by simp [γ']) hG_bd fun N ↦ hq'_bd s N
  obtain ⟨C_T, -, hT_bd⟩ := schrodinger_hT_bd hΩ q'
  have hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪(q' s).greenOp hΩ a, b⟫_ℝ) μ :=
    inner_operator_integrable_of_bound
      ((SmoothNonnegPotential.continuous_greenOp hΩ).measurable.comp hq'_meas) hT_bd
  have hT_exp := hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq'_meas
  have hPsi' := isInteriorClassicalPsiDO_weakExp_of_cnBoundsOn hΩ hγ' hq' one_pos hG0 hQ0 hAll
    hT_exp hT_int hT_bd (fun s ↦ (q' s).inner_greenOp_left hΩ)
    (schrodinger_hPDE hΩ q' γ' (fun _ ↦ rfl))
  exact isInteriorClassicalPsiDO_cast (schrodingerGreen_weakExp_heq hΩ hq hq'_meas hq'_ae) hPsi'

/-- **Termwise symbol averaging for the two-sided localized operator $\chi \overline{G} \psi$**
(`\label{prop:averaged-G-well-defined}`, Proposition 5.1): any classical symbol `b` representing
`M_χ ∘ extendComplexOp Ω (averagedSchrodingerGreen hΩ hq) ∘ M_ψ` modulo `IsSmoothingH0Op` has
homogeneous expansion terms equal to the expectation of the localized interior symbol terms of
`M_χ ∘ extendComplexOp Ω ((q s).greenOp hΩ) ∘ M_ψ`. -/
theorem term_eq_integral_of_isInteriorClassicalPsiDO_averagedSchrodingerGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    {χ ψ : 𝓓(Ω, ℝ)} (hχψ : tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | ψ z = 1})
    {b : ClassicalSymbol n ℂ ℂ (-2)} (hb : b.toSymbol.HasCompactSpatialSupport)
    (hSm : IsSmoothingH0Op
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L
          extendComplexOp Ω (averagedSchrodingerGreen hΩ hq) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.toSymbol.quantizeSobolev hb 0))
    (j : ℕ) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    (b.term j).coefficient (x, ξ) 1 =
      ∫ s, ((χ x : ℝ) : ℂ) *
        interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (q s)) j x ξ ∂μ := by
  rw [term_eq_of_isInteriorClassicalPsiDO (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq)
      hχψ hb hSm j hx hξ,
    interiorSymbolCoeff_averagedSchrodingerGreen hΩ hq j x ξ, integral_const_mul]

/-- Every deterministic conductivity Green's operator `γ.greenOp hΩ` is a two-sided interior
classical pseudodifferential operator of order `-2` on `Ω`. -/
theorem isInteriorClassicalPsiDO_conductivityGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) :
    IsInteriorClassicalPsiDO Ω (γ.greenOp hΩ) (-2) (by norm_num) := by
  obtain ⟨c₀, hc₀, hlo⟩ := γ.exists_pos_lower
  let G : ℕ → ℝ := fun N ↦ γ.toSmooth.cNorm hΩ N
  have hCN : CNBoundsOn hΩ γ (0 : SmoothNonnegPotential Ω) c₀ G (fun _ ↦ 0) :=
    CNBoundsOn.mk hc₀ hlo (fun _ ↦ le_rfl) fun N ↦ by
      rw [SmoothNonnegPotential.zero_toSmooth]
      simpa using (SmoothOnClosure.cNorm_smul hΩ N 0 0).le
  refine isInteriorClassicalPsiDO_det_of_cnBoundsOn hΩ γ 0 hc₀
    (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _) (fun _ ↦ le_rfl)
    hCN (γ.greenOp hΩ) (γ.inner_greenOp_left hΩ) fun η_ext u hu huΩ hη ↦ ?_
  rw [divSchrodApplySchwartz_smoothExt_zero_right _ _ η_ext hu hη]
  exact extendComplexOp_conductivityGreen_divSchrodDiff hΩ γ hu huΩ hη

/-- **Averaged conductivity Green's operator is a classical $\Psi$DO of order $-2$**
(`\label{prop:conductivity-principal-symbol}`, Proposition B.1): for every
$\chi, \psi \in C_c^\infty(\Omega)$ with $\psi = 1$ near $\operatorname{supp} \chi$, the localized
operator $\chi \overline{R} \psi$ agrees with $\mathrm{Op}_0(b)$ for a compactly supported
classical symbol $b \in S_{\mathrm{cl}}^{-2}$ modulo a two-sided smoothing operator $R$ factoring
continuously through $H^{-M} \to H^N$ for all $M, N \in \mathbb{N}$ (hence mapping
$H^s \to H^{s+2}$ and $C_c^\infty \to C^\infty$). -/
theorem isInteriorClassicalPsiDO_averagedConductivityGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ) :
    IsInteriorClassicalPsiDO Ω (averagedConductivityGreen hΩ hγ) (-2) (by norm_num) := by
  obtain ⟨γ', c₀, G, hc₀, hG0, hγ'_meas, hγ'_ae, hγ'_lo, hγ'_bd⟩ :=
    truncatedConductivityFamily hΩ hγ
  have hγ' : IsUniformlyBoundedConductivity hΩ μ γ' :=
    ⟨hγ'_meas, fun N ↦ ⟨G N, .of_forall fun s ↦ hγ'_bd s N⟩, c₀, hc₀,
      .of_forall fun s x ↦ hγ'_lo s x⟩
  let q' : 𝒳 → SmoothNonnegPotential Ω := fun _ ↦ 0
  have hq' : IsUniformlyCNBoundedPotential hΩ μ q' := .const hΩ μ 0
  have hAll : ∀ s, CNBoundsOn hΩ (γ' s) (q' s) c₀ G (fun _ ↦ 0) := fun s ↦
    CNBoundsOn.mk hc₀ (hγ'_lo s) (hγ'_bd s) fun N ↦ by
      dsimp only [q']
      rw [SmoothNonnegPotential.zero_toSmooth]
      simpa using (SmoothOnClosure.cNorm_smul hΩ N 0 0).le
  obtain ⟨C_T, -, hC_T⟩ := conductivityGreen_norm_bound hΩ hc₀
  have hT_bd : ∀ s, ‖(γ' s).greenOp hΩ‖ ≤ C_T := fun s ↦ hC_T (γ' s) (hγ'_lo s)
  have hT_int : ∀ a b : L2Space Ω, Integrable (fun s ↦ ⟪(γ' s).greenOp hΩ a, b⟫_ℝ) μ :=
    inner_operator_integrable_of_bound
      ((SmoothPosConductivity.continuous_greenOp hΩ).measurable.comp hγ'_meas) hT_bd
  have hT_exp : HasWeakHilbertExpectation μ (fun s ↦ (γ' s).greenOp hΩ) :=
    hasWeakHilbertExpectation_conductivityGreen hΩ hγ'
  have hPsi' := isInteriorClassicalPsiDO_weakExp_of_cnBoundsOn hΩ hγ' hq' hc₀ hG0 (fun _ ↦ le_rfl)
    hAll hT_exp hT_int hT_bd (fun s ↦ (γ' s).inner_greenOp_left hΩ)
    fun s η_ext u hu huΩ hη ↦ by
      rw [show q' s = 0 from rfl, divSchrodApplySchwartz_smoothExt_zero_right _ _ η_ext hu hη]
      exact extendComplexOp_conductivityGreen_divSchrodDiff hΩ (γ' s) hu huΩ hη
  have heq : weakHilbertExpectation hT_exp = averagedConductivityGreen hΩ hγ := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [inner_weakHilbertExpectation, inner_averagedConductivityGreen hΩ hγ]
    exact integral_congr_ae (hγ'_ae.mono fun s hs ↦ by dsimp only; rw [hs])
  exact isInteriorClassicalPsiDO_cast heq hPsi'

/-- **Termwise symbol averaging for the two-sided localized operator $\chi \overline{R} \psi$**
(`\label{prop:conductivity-principal-symbol}`, Proposition B.1): any classical symbol `b`
representing `M_χ ∘ extendComplexOp Ω (averagedConductivityGreen hΩ hγ) ∘ M_ψ` modulo
`IsSmoothingH0Op` has homogeneous expansion terms equal to the expectation of the localized interior
symbol terms of `M_χ ∘ extendComplexOp Ω ((γ s).greenOp hΩ) ∘ M_ψ`. -/
theorem term_eq_integral_of_isInteriorClassicalPsiDO_averagedConductivityGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {χ ψ : 𝓓(Ω, ℝ)} (hχψ : tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | ψ z = 1})
    {b : ClassicalSymbol n ℂ ℂ (-2)} (hb : b.toSymbol.HasCompactSpatialSupport)
    (hSm : IsSmoothingH0Op
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L
          extendComplexOp Ω (averagedConductivityGreen hΩ hγ) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.toSymbol.quantizeSobolev hb 0))
    (j : ℕ) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    (b.term j).coefficient (x, ξ) 1 =
      ∫ s, ((χ x : ℝ) : ℂ) *
        interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ (γ s)) j x ξ ∂μ := by
  rw [term_eq_of_isInteriorClassicalPsiDO (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ)
      hχψ hb hSm j hx hξ,
    interiorSymbolCoeff_averagedConductivityGreen hΩ hγ j x ξ, integral_const_mul]

end TwoSidedGreenPsiDO

end Papers.arxiv_2605_20004
