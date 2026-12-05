module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isonormal potentials in
   one degree of freedom", arXiv:2608.24624, https://arxiv.org/abs/2608.24624. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24624.AreaInvariant
public import Papers.arxiv_2608_24624.FlowSymplectic
public import Papers.arxiv_2608_24624.FormalSeries
public import Papers.arxiv_2608_24624.NormalizingHomotopy
public import Papers.arxiv_2608_24624.QuadratureIsochronicity

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Isonormality Criterion, Corollaries, and Non-Vacuity Witnesses

This module assembles the main results from Section 1 of Treschev (*Isonormal potentials in one
degree of freedom*, `arXiv:2608.24624v1`) under standard Lean axioms, combining the symplectic
sublevel-area necessity proof (`AreaInvariant`), the quadrature–period bridge
(`QuadratureIsochronicity`), the formal involution/factorization theory (`FormalSeries`), and the
normalizing homotopy + symplectic time-`1` flow sufficiency proof (`NormalizingHomotopy`,
`FlowSymplectic`):

1. **Theorem 1 (`\label{theo:iso}`, `\eqref{vvvv}`)**:
   `theorem1_isonormal_iff_odd_inverse_eq`, `theorem1_isonormal_iff_oddInversePart_eq`,
   `theorem1_isonormal_iff`, and `theorem1_isonormal_iff_periodOfEnergy_eventuallyEq` —
   two normalized potentials `V₀ = v₀^2 / 2` and `V₁ = v₁^2 / 2` are isonormal iff the odd parts
   of `v₀⁻¹` and `v₁⁻¹` coincide near `0` (equivalently `oddInversePart` agrees, equivalently their
   energy-period functions `periodOfEnergy` agree for small `E > 0`).
2. **Corollary 1.1 (`corollary1_1_canonicalOddCoord`, `corollary1_1_even_potential`)**:
   every potential `V = v^2 / 2` is isonormal to an even potential `V_e = v_e^2 / 2` whose odd
   normalized coordinate `v_e` satisfies `v_e⁻¹(z) = (v⁻¹(z) - v⁻¹(-z)) / 2` near `0`.
3. **Corollary 1.2 (`corollary1_2_formal`, `corollary1_2_realAnalytic`)**:
   `V₀ = v₀^2 / 2` and `V₁ = v₁^2 / 2` are isonormal iff there exist an odd coordinate `ψ` and
   two involutions `h₀, h₁` with `v₀(x) = ψ⁻¹(x - h₀(x))` and `v₁(x) = ψ⁻¹(x - h₁(x))` (both in
   convergent formal coordinates and in local real-analytic functions).
4. **Isochronicity (`theorem1_iso_iff_isLocalIsochronous`) & Concrete Witnesses**:
   - Positive non-even witness `cayleyIsoCoord x = x (1 + x) / (1 + 2 x)` with Cayley involution
     `cayleyInvolution x = -x / (1 + 2 x)`: non-even potential yet isonormal to `x^2 / 2` and
     locally isochronous.
   - Negative witness `cubicCoord x = x + x ^ 3`: normalized coordinate that is neither isonormal
     to `x^2 / 2` nor locally isochronous.

## Main declarations

* `Papers.arxiv_2608_24624.theorem1_isonormal_iff_odd_inverse_eq`
* `Papers.arxiv_2608_24624.theorem1_isonormal_iff_oddInversePart_eq`
* `Papers.arxiv_2608_24624.theorem1_isonormal_iff`
* `Papers.arxiv_2608_24624.theorem1_isonormal_iff_periodOfEnergy_eventuallyEq`
* `Papers.arxiv_2608_24624.corollary1_1_canonicalOddCoord`
* `Papers.arxiv_2608_24624.corollary1_1_even_potential`
* `Papers.arxiv_2608_24624.corollary1_2_formal`
* `Papers.arxiv_2608_24624.corollary1_2_realAnalytic`
* `Papers.arxiv_2608_24624.theorem1_iso_iff_isLocalIsochronous`
* `Papers.arxiv_2608_24624.cayleyIsoCoord`, `isIsonormal_id_cayleyIsoCoord`,
  `cayleyPotential_not_even`
* `Papers.arxiv_2608_24624.cubicCoord`, `not_isIsonormal_id_cubicCoord`,
  `not_isLocalIsochronous_cubicCoord`

## Source correspondence

* `isonormal_01.tex`, Section 1, L205–264 (`\label{theo:iso}`,
  `\eqref{vvvv}`, Corollary 1.1, Corollary 1.2, and isochronicity remarks).

## Formalization Notes

None in Theorem 1 or Corollaries 1.1–1.2.
-/

public section

open Filter Metric PowerSeries Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24624

section TheoremOne

/-- **Theorem 1 (`\label{theo:iso}`, `\eqref{vvvv}`, explicit local-inverse form)**:
for normalized real-analytic coordinates `v₀, v₁` and real-analytic local right-inverses `w₀, w₁`
at `0`, the potentials `V₀ = v₀^2 / 2` and `V₁ = v₁^2 / 2` are isonormal if and only if
`w₀(z) - w₀(-z) = w₁(z) - w₁(-z)` for all `z` near `0`. -/
theorem theorem1_isonormal_iff_odd_inverse_eq {v₀ v₁ w₀ w₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁)
    (hw₀an : AnalyticAt ℝ w₀ 0) (hw₀0 : w₀ 0 = 0) (hvw₀ : ∀ᶠ z in 𝓝 (0 : ℝ), v₀ (w₀ z) = z)
    (hw₁an : AnalyticAt ℝ w₁ 0) (hw₁0 : w₁ 0 = 0) (hvw₁ : ∀ᶠ z in 𝓝 (0 : ℝ), v₁ (w₁ z) = z) :
    IsIsonormal (potentialFromCoord v₀) (potentialFromCoord v₁) ↔
      ∀ᶠ z in 𝓝 (0 : ℝ), w₀ z - w₀ (-z) = w₁ z - w₁ (-z) :=
  ⟨fun h ↦ isonormal_implies_oddInversePart_eq hv₀ hv₁ h hw₀an hw₀0 hvw₀ hw₁an hw₁0 hvw₁,
   odd_inverse_eq_implies_isIsonormal hv₀ hv₁ hw₀an hw₀0 hvw₀ hw₁an hw₁0 hvw₁⟩

/-- **Theorem 1 (`\label{theo:iso}`, formal-series form)**:
for normalized real-analytic coordinates `v₀, v₁`, the potentials `V₀ = v₀^2 / 2` and
`V₁ = v₁^2 / 2` are isonormal if and only if the formal odd inverse parts
`oddInversePart (complexCoordOfNormalized v₀ hv₀)` and
`oddInversePart (complexCoordOfNormalized v₁ hv₁)` coincide. -/
theorem theorem1_isonormal_iff_oddInversePart_eq {v₀ v₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁) :
    IsIsonormal (potentialFromCoord v₀) (potentialFromCoord v₁) ↔
      oddInversePart (complexCoordOfNormalized v₀ hv₀) =
        oddInversePart (complexCoordOfNormalized v₁ hv₁) :=
  ⟨isonormal_implies_formal_oddInversePart_eq hv₀ hv₁,
   oddInversePart_eq_implies_isIsonormal hv₀ hv₁⟩

/-- **Theorem 1 (`\label{theo:iso}`, inverse-free existential form)**:
`V₀ = v₀^2 / 2` and `V₁ = v₁^2 / 2` are isonormal iff there exist real-analytic local inverses
`w₀, w₁` of `v₀, v₁` at `0` satisfying `w₀(z) - w₀(-z) = w₁(z) - w₁(-z)` near `0`. -/
theorem theorem1_isonormal_iff {v₀ v₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁) :
    IsIsonormal (potentialFromCoord v₀) (potentialFromCoord v₁) ↔
      ∃ w₀ w₁ : ℝ → ℝ,
        AnalyticAt ℝ w₀ 0 ∧ w₀ 0 = 0 ∧ (∀ᶠ z in 𝓝 (0 : ℝ), v₀ (w₀ z) = z) ∧
        AnalyticAt ℝ w₁ 0 ∧ w₁ 0 = 0 ∧ (∀ᶠ z in 𝓝 (0 : ℝ), v₁ (w₁ z) = z) ∧
        ∀ᶠ z in 𝓝 (0 : ℝ), w₀ z - w₀ (-z) = w₁ z - w₁ (-z) := by
  constructor
  · intro hiso
    obtain ⟨Θ₀, hΘ₀_coe, -, h0_tgt₀, hsymm₀0, -, hΘ₀_an, -, -, -⟩ := hv₀.exists_local_inverse
    obtain ⟨Θ₁, hΘ₁_coe, -, h0_tgt₁, hsymm₁0, -, hΘ₁_an, -, -, -⟩ := hv₁.exists_local_inverse
    have hrt₀ : ∀ᶠ z in 𝓝 (0 : ℝ), v₀ (Θ₀.symm z) = z := by
      filter_upwards [Θ₀.open_target.mem_nhds h0_tgt₀] with z hz
      simpa [hΘ₀_coe] using Θ₀.right_inv hz
    have hrt₁ : ∀ᶠ z in 𝓝 (0 : ℝ), v₁ (Θ₁.symm z) = z := by
      filter_upwards [Θ₁.open_target.mem_nhds h0_tgt₁] with z hz
      simpa [hΘ₁_coe] using Θ₁.right_inv hz
    refine ⟨Θ₀.symm, Θ₁.symm, hΘ₀_an 0 h0_tgt₀, hsymm₀0, hrt₀, hΘ₁_an 0 h0_tgt₁, hsymm₁0, hrt₁,
      ?_⟩
    exact isonormal_implies_oddInversePart_eq hv₀ hv₁ hiso
      (hΘ₀_an 0 h0_tgt₀) hsymm₀0 hrt₀ (hΘ₁_an 0 h0_tgt₁) hsymm₁0 hrt₁
  · rintro ⟨w₀, w₁, hw₀an, hw₀0, hvw₀, hw₁an, hw₁0, hvw₁, heq⟩
    exact odd_inverse_eq_implies_isIsonormal hv₀ hv₁ hw₀an hw₀0 hvw₀ hw₁an hw₁0 hvw₁ heq

/-- **Quadrature–period characterization of isonormality (`isonormal_01.tex:245-263`)**:
`V₀ = v₀^2 / 2` and `V₁ = v₁^2 / 2` are isonormal if and only if their energy-period functions
`periodOfEnergy v₀ hv₀` and `periodOfEnergy v₁ hv₁` agree for all sufficiently small `E > 0`. -/
theorem theorem1_isonormal_iff_periodOfEnergy_eventuallyEq {v₀ v₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁) :
    IsIsonormal (potentialFromCoord v₀) (potentialFromCoord v₁) ↔
      periodOfEnergy v₀ hv₀ =ᶠ[𝓝[>] (0 : ℝ)] periodOfEnergy v₁ hv₁ := by
  refine ⟨isonormal_periodOfEnergy_eventuallyEq hv₀ hv₁, fun hT ↦ ?_⟩
  exact (theorem1_isonormal_iff_oddInversePart_eq hv₀ hv₁).mpr
    (formal_oddInversePart_eq_of_periodOfEnergy_eventuallyEq hv₀ hv₁ hT)

end TheoremOne

section CorollaryOneOne

private lemma odd_local_inverse_of_odd_coord {v w : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hv_odd : ∀ᶠ x in 𝓝 (0 : ℝ), v (-x) = -v x)
    (hw_an : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) :
    ∀ᶠ z in 𝓝 (0 : ℝ), w (-z) = -w z := by
  let w' : ℝ → ℝ := fun z ↦ -w (-z)
  have hw'_cont : ContinuousAt w' 0 :=
    (hw_an.continuousAt.comp_of_eq continuous_neg.continuousAt neg_zero).neg
  have hw'0 : w' 0 = 0 := by simp [w', hw0]
  have hnt : Tendsto (fun z : ℝ ↦ -z) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg (G := ℝ)).continuousAt.tendsto (x := (0 : ℝ))
  have hvw' : ∀ᶠ z in 𝓝 (0 : ℝ), v (w' z) = z := by
    have ht : Tendsto (fun z : ℝ ↦ w (-z)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hw_t : Tendsto w (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa [hw0] using hw_an.continuousAt.tendsto
      exact hw_t.comp hnt
    filter_upwards [hnt.eventually hvw, ht.eventually hv_odd] with z hvwz hvneg
    dsimp [w']
    rw [hvneg, hvwz, neg_neg]
  have heq : w =ᶠ[𝓝 (0 : ℝ)] w' :=
    hv.local_inverse_unique hw_an.continuousAt hw0 hvw hw'_cont hw'0 hvw'
  filter_upwards [hnt.eventually heq] with z hz
  dsimp [w'] at hz
  rw [neg_neg] at hz
  exact hz

/-- **Corollary 1.1 (`isonormal_01.tex:220-225`), constructive `canonicalOddCoord` form**:
for any normalized coordinate `v` with local inverse `w`, `v_e := canonicalOddCoord v hv` is an odd
normalized coordinate generating an even potential `V_e(x) = v_e(x)^2 / 2` isonormal to
`V(x) = v(x)^2 / 2`, and any local inverse `w_e` of `v_e` satisfies
`w_e(z) = (w(z) - w(-z)) / 2` near `0`. -/
theorem corollary1_1_canonicalOddCoord {v w w_e : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hw_an : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z)
    (hwe_an : AnalyticAt ℝ w_e 0) (hwe0 : w_e 0 = 0)
    (hvwe : ∀ᶠ z in 𝓝 (0 : ℝ), canonicalOddCoord v hv (w_e z) = z) :
    (∀ x : ℝ, canonicalOddCoord v hv (-x) = -canonicalOddCoord v hv x) ∧
    (∀ x : ℝ,
      potentialFromCoord (canonicalOddCoord v hv) (-x) =
        potentialFromCoord (canonicalOddCoord v hv) x) ∧
    (∀ᶠ z in 𝓝 (0 : ℝ), w_e z = (w z - w (-z)) / 2) ∧
    IsIsonormal (potentialFromCoord v) (potentialFromCoord (canonicalOddCoord v hv)) := by
  have hv_e := isNormalizedCoord_canonicalOddCoord v hv
  have hodd_neg : ∀ x : ℝ, canonicalOddCoord v hv (-x) = -canonicalOddCoord v hv x :=
    canonicalOddCoord_neg v hv
  have heven_pot : ∀ x : ℝ,
      potentialFromCoord (canonicalOddCoord v hv) (-x) =
        potentialFromCoord (canonicalOddCoord v hv) x := fun x ↦ by
    simp [potentialFromCoord_apply, hodd_neg x]
  have hwe_odd : ∀ᶠ z in 𝓝 (0 : ℝ), w_e (-z) = -w_e z :=
    odd_local_inverse_of_odd_coord hv_e (Eventually.of_forall hodd_neg) hwe_an hwe0 hvwe
  have hodd_eq : ∀ᶠ z in 𝓝 (0 : ℝ), w_e z - w_e (-z) = w z - w (-z) := by
    rw [← oddInversePart_complexCoord_eq_iff hv_e hv hwe_an hwe0 hvwe hw_an hw0 hvw]
    exact oddInversePart_canonicalOddCoord v hv
  have hwe_half : ∀ᶠ z in 𝓝 (0 : ℝ), w_e z = (w z - w (-z)) / 2 := by
    filter_upwards [hwe_odd, hodd_eq] with z h1 h2
    linarith
  exact ⟨hodd_neg, heven_pot, hwe_half, isIsonormal_canonicalOddCoord hv⟩

/-- **Corollary 1.1 (`isonormal_01.tex:220-225`), existential form**:
any potential `V = v^2 / 2` is isonormal to an even potential `V_e = v_e^2 / 2` generated by an
odd normalized coordinate `v_e` whose inverse near `0` is `v_e⁻¹(z) = (v⁻¹(z) - v⁻¹(-z)) / 2`. -/
theorem corollary1_1_even_potential {v w : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hw_an : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) :
    ∃ v_e w_e : ℝ → ℝ,
      IsNormalizedCoord v_e ∧
      (∀ x : ℝ, v_e (-x) = -v_e x) ∧
      (∀ x : ℝ, potentialFromCoord v_e (-x) = potentialFromCoord v_e x) ∧
      AnalyticAt ℝ w_e 0 ∧ w_e 0 = 0 ∧ (∀ᶠ z in 𝓝 (0 : ℝ), v_e (w_e z) = z) ∧
      (∀ᶠ z in 𝓝 (0 : ℝ), w_e z = (w z - w (-z)) / 2) ∧
      IsIsonormal (potentialFromCoord v) (potentialFromCoord v_e) := by
  have hv_e := isNormalizedCoord_canonicalOddCoord v hv
  obtain ⟨Θ_e, hΘe_coe, -, h0_tgt, hwe0, -, hΘe_an, -, -, -⟩ := hv_e.exists_local_inverse
  have hvwe : ∀ᶠ z in 𝓝 (0 : ℝ), canonicalOddCoord v hv (Θ_e.symm z) = z := by
    filter_upwards [Θ_e.open_target.mem_nhds h0_tgt] with z hz
    simpa [hΘe_coe] using Θ_e.right_inv hz
  obtain ⟨hodd, heven, hhalf, hiso⟩ :=
    corollary1_1_canonicalOddCoord hv hw_an hw0 hvw (hΘe_an 0 h0_tgt) hwe0 hvwe
  exact ⟨canonicalOddCoord v hv, Θ_e.symm, hv_e, hodd, heven, hΘe_an 0 h0_tgt, hwe0, hvwe,
    hhalf, hiso⟩

end CorollaryOneOne

section CorollaryOneTwo

open TauCeti

private lemma isOddSeries_taylorSeries_map_of_odd {f : ℝ → ℝ} (hf_an : AnalyticAt ℝ f 0)
    (hf_odd : ∀ᶠ x in 𝓝 (0 : ℝ), f (-x) = -f x) :
    IsOddSeries (PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries f 0)) := by
  obtain ⟨F, hF, hFeq⟩ := exists_complexification_1d hf_an
  have hneg_an : AnalyticAt ℝ (fun x : ℝ ↦ f (-x)) 0 :=
    hf_an.comp_of_eq analyticAt_id.neg neg_zero
  have hF_neg_eq : ∀ᶠ x : ℝ in 𝓝 0, (F ∘ (-id : ℂ → ℂ)) (x : ℂ) = ((f (-x) : ℝ) : ℂ) := by
    have hnt : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).continuousAt.tendsto (x := (0 : ℝ))
    filter_upwards [hnt.eventually hFeq] with x hx
    simpa using hx
  have hnegF_eq : ∀ᶠ x : ℝ in 𝓝 0, (-F) (x : ℂ) = (((-f) x : ℝ) : ℂ) := by
    filter_upwards [hFeq] with x hx
    simp [hx]
  have hts_F : PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries f 0) = taylorSeries F 0 :=
    (taylorSeries_complexification_eq_map hf_an hF hFeq).symm
  have hts_comp :
      PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries (fun x : ℝ ↦ f (-x)) 0) =
        (taylorSeries F 0).subst (-X : ℂ⟦X⟧) := by
    have hFc : AnalyticAt ℂ (F ∘ (-id : ℂ → ℂ)) 0 := hF.comp_of_eq analyticAt_id.neg neg_zero
    rw [← taylorSeries_complexification_eq_map hneg_an hFc hF_neg_eq]
    have hnegX : taylorSeries (-id : ℂ → ℂ) 0 = -X := by
      have hid : taylorSeries (id : ℂ → ℂ) 0 = X := by
        have hid_fn : (id : ℂ → ℂ) = fun z ↦ z := rfl
        rw [hid_fn]
        simpa using (taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
      rw [TauCeti.taylorSeries_neg, hid]
    rw [taylorSeries_comp_zero hF analyticAt_id.neg neg_zero, hnegX]
  have hts_neg :
      PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries (-f) 0) = -taylorSeries F 0 := by
    have hfn : AnalyticAt ℝ (-f) 0 := hf_an.neg
    have hFn : AnalyticAt ℂ (-F) 0 := hF.neg
    rw [← taylorSeries_complexification_eq_map hfn hFn hnegF_eq, TauCeti.taylorSeries_neg]
  have hts_real : taylorSeries (fun x : ℝ ↦ f (-x)) 0 = taylorSeries (-f) 0 :=
    taylorSeries_congr hf_odd
  rw [isOddSeries_def, hts_F, ← hts_comp, hts_real, hts_neg]

private noncomputable def coordOfRealAnalytic (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hf' : deriv f 0 ≠ 0) : FormalCoordinate ℂ where
  toPowerSeries := PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries f 0)
  constantCoeff_toPowerSeries := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_taylorSeries,
      Function.iterate_zero_apply, hf0, map_zero]
  isUnit_coeff_one := by
    rw [PowerSeries.coeff_map, coeff_taylorSeries, Function.iterate_one]
    dsimp [Function.swap]
    rw [dslope_same]
    exact (Complex.ofReal_ne_zero.mpr hf').isUnit

@[simp]
private lemma toPowerSeries_coordOfRealAnalytic (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hf' : deriv f 0 ≠ 0) :
    (coordOfRealAnalytic f hf0 hf').toPowerSeries =
      PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries f 0) :=
  rfl

private lemma isConvergent_coordOfRealAnalytic {f : ℝ → ℝ} (hf_an : AnalyticAt ℝ f 0)
    (hf0 : f 0 = 0) (hf' : deriv f 0 ≠ 0) :
    IsConvergentCoord (coordOfRealAnalytic f hf0 hf') := by
  rw [isConvergentCoord_def, toPowerSeries_coordOfRealAnalytic, radius_pos_iff_exists_analyticAt]
  obtain ⟨F, hF, hFeq⟩ := exists_complexification_1d hf_an
  exact ⟨F, hF, taylorSeries_complexification_eq_map hf_an hF hFeq⟩

private lemma subst_coordOfRealAnalytic_eq {f g k : ℝ → ℝ}
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hk_an : AnalyticAt ℝ k 0)
    (hg0 : g 0 = 0) (hfg : ∀ᶠ x in 𝓝 (0 : ℝ), f (g x) = k x) :
    (PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries f 0)).subst
        (PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries g 0)) =
      PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries k 0) := by
  obtain ⟨F, hF, hFeq⟩ := exists_complexification_1d hf_an
  obtain ⟨G, hG, hGeq⟩ := exists_complexification_1d hg_an
  obtain ⟨K, hK, hKeq⟩ := exists_complexification_1d hk_an
  have hG0 : G 0 = 0 := by simpa [hg0] using hGeq.self_of_nhds
  have hFG_eq : ∀ᶠ x : ℝ in 𝓝 0, (F ∘ G) (x : ℂ) = (((f ∘ g) x : ℝ) : ℂ) := by
    have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg_an.continuousAt.tendsto
    filter_upwards [hGeq, hgt.eventually hFeq] with x hxg hxf
    rw [Function.comp_apply, Function.comp_apply, hxg, hxf]
  have hfg_an : AnalyticAt ℝ (f ∘ g) 0 := hf_an.comp_of_eq hg_an hg0
  have hFG_an : AnalyticAt ℂ (F ∘ G) 0 := hF.comp_of_eq hG hG0
  have hts_fg :
      PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries (f ∘ g) 0) =
        (taylorSeries F 0).subst (taylorSeries G 0) := by
    rw [← taylorSeries_complexification_eq_map hfg_an hFG_an hFG_eq,
      taylorSeries_comp_zero hF hG hG0]
  have hfg' : (f ∘ g) =ᶠ[𝓝 (0 : ℝ)] k := hfg
  rw [← taylorSeries_complexification_eq_map hf_an hF hFeq,
    ← taylorSeries_complexification_eq_map hg_an hG hGeq, ← hts_fg, taylorSeries_congr hfg']

/-- **Corollary 1.2 (`isonormal_01.tex:229-236`), formal-series form**:
`V₀ = v₀^2 / 2` and `V₁ = v₁^2 / 2` are isonormal if and only if there exist a convergent odd
formal coordinate `ψ` and convergent formal involutions `h₀, h₁` such that
`v₀ = ψ⁻¹ ∘ (id - h₀)` and `v₁ = ψ⁻¹ ∘ (id - h₁)`. -/
theorem corollary1_2_formal {v₀ v₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁) :
    IsIsonormal (potentialFromCoord v₀) (potentialFromCoord v₁) ↔
      ∃ (ψ h₀ h₁ : FormalCoordinate ℂ),
        IsConvergentCoord ψ ∧ IsOddSeries ψ.toPowerSeries ∧
        IsConvergentCoord h₀ ∧ IsInvolution h₀ ∧
        IsConvergentCoord h₁ ∧ IsInvolution h₁ ∧
        (complexCoordOfNormalized v₀ hv₀).toPowerSeries =
          ψ⁻¹.toPowerSeries.subst (X - h₀.toPowerSeries) ∧
        (complexCoordOfNormalized v₁ hv₁).toPowerSeries =
          ψ⁻¹.toPowerSeries.subst (X - h₁.toPowerSeries) := by
  constructor
  · intro hiso
    have hψ_eq := (theorem1_isonormal_iff_oddInversePart_eq hv₀ hv₁).mp hiso
    set vc₀ := complexCoordOfNormalized v₀ hv₀
    set vc₁ := complexCoordOfNormalized v₁ hv₁
    let ψ : FormalCoordinate ℂ := oddInversePartCoord vc₀
    let h₀ : FormalCoordinate ℂ := coordInvolution vc₀
    let h₁ : FormalCoordinate ℂ := coordInvolution vc₁
    have hψ_conv : IsConvergentCoord ψ :=
      isConvergent_oddInversePartCoord (isConvergentCoord_complexCoordOfNormalized v₀ hv₀)
    have hψ_odd : IsOddSeries ψ.toPowerSeries := oddInversePart_isOdd vc₀
    have hh₀_conv : IsConvergentCoord h₀ :=
      isConvergent_coordInvolution (isConvergentCoord_complexCoordOfNormalized v₀ hv₀)
    have hh₁_conv : IsConvergentCoord h₁ :=
      isConvergent_coordInvolution (isConvergentCoord_complexCoordOfNormalized v₁ hv₁)
    have hh₀_inv : IsInvolution h₀ := coordInvolution_isInvolution vc₀
    have hh₁_inv : IsInvolution h₁ := coordInvolution_isInvolution vc₁
    have heq₀ : X - h₀.toPowerSeries = ψ.toPowerSeries.subst vc₀.toPowerSeries :=
      sub_coordInvolution_eq_oddInversePart_subst vc₀
    have heq₁ : X - h₁.toPowerSeries = ψ.toPowerSeries.subst vc₁.toPowerSeries := by
      dsimp [ψ]
      rw [hψ_eq]
      exact sub_coordInvolution_eq_oddInversePart_subst vc₁
    have hsub_solve :
        ∀ (v h : FormalCoordinate ℂ),
          X - h.toPowerSeries = ψ.toPowerSeries.subst v.toPowerSeries →
          v.toPowerSeries = ψ⁻¹.toPowerSeries.subst (X - h.toPowerSeries) := by
      intro v h heq
      rw [heq, ← subst_comp_subst_apply ψ.hasSubst v.hasSubst ψ⁻¹.toPowerSeries,
        ← FormalCoordinate.toPowerSeries_mul, inv_mul_cancel, FormalCoordinate.toPowerSeries_one,
        subst_X v.hasSubst]
    exact ⟨ψ, h₀, h₁, hψ_conv, hψ_odd, hh₀_conv, hh₀_inv, hh₁_conv, hh₁_inv,
      hsub_solve vc₀ h₀ heq₀, hsub_solve vc₁ h₁ heq₁⟩
  · rintro ⟨ψ, h₀, h₁, -, hψ_odd, -, hh₀_inv, -, hh₁_inv, hv₀_eq, hv₁_eq⟩
    set vc₀ := complexCoordOfNormalized v₀ hv₀
    set vc₁ := complexCoordOfNormalized v₁ hv₁
    have hsolve :
        ∀ (v h : FormalCoordinate ℂ),
          v.toPowerSeries = ψ⁻¹.toPowerSeries.subst (X - h.toPowerSeries) →
          X - h.toPowerSeries = ψ.toPowerSeries.subst v.toPowerSeries := by
      intro v h hveq
      have hsub_xh : HasSubst (X - h.toPowerSeries) :=
        HasSubst.of_constantCoeff_zero' (by simp [h.constantCoeff_toPowerSeries])
      rw [hveq, ← subst_comp_subst_apply ψ⁻¹.hasSubst hsub_xh ψ.toPowerSeries,
        ← FormalCoordinate.toPowerSeries_mul, mul_inv_cancel, FormalCoordinate.toPowerSeries_one,
        subst_X hsub_xh]
    have huniq₀ := unique_involution_odd_factorization hh₀_inv hψ_odd (hsolve vc₀ h₀ hv₀_eq)
    have huniq₁ := unique_involution_odd_factorization hh₁_inv hψ_odd (hsolve vc₁ h₁ hv₁_eq)
    exact oddInversePart_eq_implies_isIsonormal hv₀ hv₁ (huniq₀.2.symm.trans huniq₁.2)

/-- **Corollary 1.2 (`isonormal_01.tex:229-236`), local real-analytic form**:
`V₀ = v₀^2 / 2` and `V₁ = v₁^2 / 2` are isonormal if and only if there exist a real-analytic odd
coordinate `ψ` at `0` (with local real-analytic inverse `ψInv`) and two real-analytic local
involutions `h₀, h₁` at `0` such that `v₀(x) = ψInv(x - h₀(x))` and `v₁(x) = ψInv(x - h₁(x))`
near `0`. -/
theorem corollary1_2_realAnalytic {v₀ v₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁) :
    IsIsonormal (potentialFromCoord v₀) (potentialFromCoord v₁) ↔
      ∃ (ψ ψInv h₀ h₁ : ℝ → ℝ),
        AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 ≠ 0 ∧ (∀ z : ℝ, ψ (-z) = -ψ z) ∧
        AnalyticAt ℝ ψInv 0 ∧ ψInv 0 = 0 ∧ (∀ᶠ z in 𝓝 (0 : ℝ), ψ (ψInv z) = z) ∧
        IsRealAnalyticInvolution h₀ ∧ IsRealAnalyticInvolution h₁ ∧
        (∀ᶠ x in 𝓝 (0 : ℝ), v₀ x = ψInv (x - h₀ x)) ∧
        (∀ᶠ x in 𝓝 (0 : ℝ), v₁ x = ψInv (x - h₁ x)) := by
  constructor
  · intro hiso
    obtain ⟨Θ₀, hΘ₀_coe, -, h0_tgt₀, hw₀0, -, hΘ₀_an, hw₀d0, -, -⟩ := hv₀.exists_local_inverse
    obtain ⟨Θ₁, hΘ₁_coe, -, h0_tgt₁, hw₁0, -, hΘ₁_an, hw₁d0, -, -⟩ := hv₁.exists_local_inverse
    let w₀ : ℝ → ℝ := Θ₀.symm
    let w₁ : ℝ → ℝ := Θ₁.symm
    have hw₀_an : AnalyticAt ℝ w₀ 0 := hΘ₀_an 0 h0_tgt₀
    have hw₁_an : AnalyticAt ℝ w₁ 0 := hΘ₁_an 0 h0_tgt₁
    have hvw₀ : ∀ᶠ z in 𝓝 (0 : ℝ), v₀ (w₀ z) = z := by
      filter_upwards [Θ₀.open_target.mem_nhds h0_tgt₀] with z hz
      simpa [hΘ₀_coe, w₀] using Θ₀.right_inv hz
    have hvw₁ : ∀ᶠ z in 𝓝 (0 : ℝ), v₁ (w₁ z) = z := by
      filter_upwards [Θ₁.open_target.mem_nhds h0_tgt₁] with z hz
      simpa [hΘ₁_coe, w₁] using Θ₁.right_inv hz
    have hwv₀ : ∀ᶠ x in 𝓝 (0 : ℝ), w₀ (v₀ x) = x :=
      (hv₀.left_inv_and_deriv_of_right_inv hw₀_an hw₀0 hvw₀).1
    have hwv₁ : ∀ᶠ x in 𝓝 (0 : ℝ), w₁ (v₁ x) = x :=
      (hv₁.left_inv_and_deriv_of_right_inv hw₁_an hw₁0 hvw₁).1
    have hodd_eq :=
      isonormal_implies_oddInversePart_eq hv₀ hv₁ hiso hw₀_an hw₀0 hvw₀ hw₁_an hw₁0 hvw₁
    let ψ : ℝ → ℝ := fun z ↦ w₀ z - w₀ (-z)
    have hψ_an : AnalyticAt ℝ ψ 0 :=
      hw₀_an.sub (hw₀_an.comp_of_eq analyticAt_id.neg neg_zero)
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψd0 : deriv ψ 0 = 2 := by
      have hd1 : HasDerivAt w₀ (deriv w₀ 0) 0 := hw₀_an.differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun z : ℝ ↦ w₀ (-z)) (deriv w₀ 0 * -1) 0 :=
        hd1.comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm
      have hd : HasDerivAt ψ (deriv w₀ 0 + deriv w₀ 0) 0 :=
        (hd1.sub hd2).congr_deriv (by ring)
      rw [hd.deriv, hw₀d0]
      norm_num
    have hψd0_ne : deriv ψ 0 ≠ 0 := by rw [hψd0]; norm_num
    have hψ_odd : ∀ z : ℝ, ψ (-z) = -ψ z := fun z ↦ by simp [ψ]
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv ψ 0) hψd0_ne)
    have hL : fderiv ℝ ψ 0 = (L : ℝ →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext_ring
      rw [hψ_an.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
      simp [L]
    obtain ⟨Θψ, hΘψ_coe, h0_srcψ, -, -, hΘψ_an⟩ := hψ_an.exists_openPartialHomeomorph hL univ_mem
    have h0_tgtψ : (0 : ℝ) ∈ Θψ.target := by
      simpa [hΘψ_coe, hψ0] using Θψ.map_source h0_srcψ
    let ψInv : ℝ → ℝ := Θψ.symm
    have hψInv_an : AnalyticAt ℝ ψInv 0 := hΘψ_an 0 h0_tgtψ
    have hψInv0 : ψInv 0 = 0 := by
      have h := Θψ.left_inv h0_srcψ
      rwa [hΘψ_coe, hψ0] at h
    have hψ_rt : ∀ᶠ z in 𝓝 (0 : ℝ), ψ (ψInv z) = z := by
      filter_upwards [Θψ.open_target.mem_nhds h0_tgtψ] with z hz
      simpa [hΘψ_coe, ψInv] using Θψ.right_inv hz
    have hψ_lt : ∀ᶠ z in 𝓝 (0 : ℝ), ψInv (ψ z) = z := by
      filter_upwards [Θψ.open_source.mem_nhds h0_srcψ] with z hz
      simpa [hΘψ_coe, ψInv] using Θψ.left_inv hz
    let mkInv : ∀ (v w : ℝ → ℝ),
        IsNormalizedCoord v → AnalyticAt ℝ w 0 → w 0 = 0 →
        (∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) →
        IsRealAnalyticInvolution (fun x ↦ w (-v x)) := by
      intro v w hv hw_an hw0 hvw
      have hwv := (hv.left_inv_and_deriv_of_right_inv hw_an hw0 hvw).1
      have hwd0 := (hv.left_inv_and_deriv_of_right_inv hw_an hw0 hvw).2
      rcases (isNormalizedCoord_def v).mp hv with ⟨hvan, hv0, hvd0⟩
      rw [isRealAnalyticInvolution_def]
      refine ⟨hw_an.comp_of_eq hvan.neg (by simp [hv0]), by simp [hv0, hw0], ?_, ?_⟩
      · have hd_nv : HasDerivAt (fun x : ℝ ↦ -v x) (-1) 0 := by
          refine (HasDerivAt.fun_neg hvan.differentiableAt.hasDerivAt).congr_deriv ?_
          rw [hvd0]
        have hd_w : HasDerivAt w 1 (-v 0) := by
          rw [hv0, neg_zero]
          simpa [hwd0] using hw_an.differentiableAt.hasDerivAt
        exact ((hd_w.comp 0 hd_nv).congr_deriv (by ring)).deriv
      · have hnv_tend : Tendsto (-v) (𝓝 0) (𝓝 0) := by
          simpa [hv0] using hvan.neg.continuousAt.tendsto
        filter_upwards [hnv_tend.eventually hvw, hwv] with x hvh hx
        change v (w (-v x)) = -v x at hvh
        rw [hvh, neg_neg, hx]
    let h₀ : ℝ → ℝ := fun x ↦ w₀ (-v₀ x)
    let h₁ : ℝ → ℝ := fun x ↦ w₁ (-v₁ x)
    have hh₀_inv : IsRealAnalyticInvolution h₀ := mkInv v₀ w₀ hv₀ hw₀_an hw₀0 hvw₀
    have hh₁_inv : IsRealAnalyticInvolution h₁ := mkInv v₁ w₁ hv₁ hw₁_an hw₁0 hvw₁
    rcases (isNormalizedCoord_def v₀).mp hv₀ with ⟨hv₀_an, hv₀_0, -⟩
    rcases (isNormalizedCoord_def v₁).mp hv₁ with ⟨hv₁_an, hv₁_0, -⟩
    have hv₀_tend : Tendsto v₀ (𝓝 0) (𝓝 0) := by
      simpa [hv₀_0] using hv₀_an.continuousAt.tendsto
    have hv₁_tend : Tendsto v₁ (𝓝 0) (𝓝 0) := by
      simpa [hv₁_0] using hv₁_an.continuousAt.tendsto
    have hv₀_form : ∀ᶠ x in 𝓝 (0 : ℝ), v₀ x = ψInv (x - h₀ x) := by
      filter_upwards [hwv₀, hv₀_tend.eventually hψ_lt] with x hwx hψx
      have hx_sub : x - h₀ x = ψ (v₀ x) := by
        dsimp [ψ, h₀]
        rw [hwx]
      rw [hx_sub, hψx]
    have hv₁_form : ∀ᶠ x in 𝓝 (0 : ℝ), v₁ x = ψInv (x - h₁ x) := by
      filter_upwards [hwv₁, hv₁_tend.eventually hodd_eq, hv₁_tend.eventually hψ_lt] with
        x hwx hodd_v hψx
      have hx_sub : x - h₁ x = ψ (v₁ x) := by
        dsimp [ψ, h₁]
        conv_lhs => arg 1; rw [← hwx]
        exact hodd_v.symm
      rw [hx_sub, hψx]
    exact ⟨ψ, ψInv, h₀, h₁, hψ_an, hψ0, hψd0_ne, hψ_odd, hψInv_an, hψInv0, hψ_rt,
      hh₀_inv, hh₁_inv, hv₀_form, hv₁_form⟩
  · rintro ⟨ψ, ψInv, h₀, h₁, hψ_an, hψ0, hψd0, hψ_odd, hψInv_an, hψInv0, hψ_rt,
      hh₀_invR, hh₁_invR, hv₀_eq, hv₁_eq⟩
    rcases (isRealAnalyticInvolution_def h₀).mp hh₀_invR with ⟨hh₀_an, hh₀0, hh₀d0, hh₀_inv⟩
    rcases (isRealAnalyticInvolution_def h₁).mp hh₁_invR with ⟨hh₁_an, hh₁0, hh₁d0, hh₁_inv⟩
    let ψC : FormalCoordinate ℂ := coordOfRealAnalytic ψ hψ0 hψd0
    have hψInv_d0 : deriv ψInv 0 ≠ 0 := by
      have hψ_ev : (ψ ∘ ψInv) =ᶠ[𝓝 (0 : ℝ)] id := hψ_rt
      have h1 : deriv (ψ ∘ ψInv) 0 = 1 := by rw [hψ_ev.deriv_eq]; simp
      rw [deriv_comp 0 (by simpa [hψInv0] using hψ_an.differentiableAt)
        hψInv_an.differentiableAt] at h1
      intro hz
      rw [hz, mul_zero] at h1
      exact one_ne_zero h1.symm
    let ψInvC : FormalCoordinate ℂ := coordOfRealAnalytic ψInv hψInv0 hψInv_d0
    let h₀C : FormalCoordinate ℂ := coordOfRealAnalytic h₀ hh₀0 (by rw [hh₀d0]; norm_num)
    let h₁C : FormalCoordinate ℂ := coordOfRealAnalytic h₁ hh₁0 (by rw [hh₁d0]; norm_num)
    have hψ_inv_eq : ψInvC = ψC⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      apply FormalCoordinate.ext
      rw [FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_one,
        toPowerSeries_coordOfRealAnalytic, toPowerSeries_coordOfRealAnalytic]
      have hid : PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries (fun x : ℝ ↦ x) 0) = X := by
        have hX : taylorSeries (fun x : ℝ ↦ x) 0 = X := by
          simpa using (taylorSeries_sub_const (𝕜 := ℝ) (a := 0))
        rw [hX, map_X]
      rw [← hid]
      exact subst_coordOfRealAnalytic_eq hψ_an hψInv_an analyticAt_id hψInv0 hψ_rt
    have hmk_inv_C : ∀ (h : ℝ → ℝ) (hh_an : AnalyticAt ℝ h 0) (hh0 : h 0 = 0)
        (hhd0 : deriv h 0 = -1) (hh_inv : ∀ᶠ x in 𝓝 (0 : ℝ), h (h x) = x),
        IsInvolution (coordOfRealAnalytic h hh0 (by rw [hhd0]; norm_num)) := by
      intro h hh_an hh0 hhd0 hh_inv
      rw [isInvolution_def]
      refine ⟨?_, ?_⟩
      · rw [toPowerSeries_coordOfRealAnalytic, PowerSeries.coeff_map, coeff_taylorSeries,
          Function.iterate_one]
        dsimp [Function.swap]
        rw [dslope_same, hhd0]
        simp
      · apply FormalCoordinate.ext
        rw [FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_one,
          toPowerSeries_coordOfRealAnalytic]
        have hid : PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries (fun x : ℝ ↦ x) 0) = X := by
          have hX : taylorSeries (fun x : ℝ ↦ x) 0 = X := by
            simpa using (taylorSeries_sub_const (𝕜 := ℝ) (a := 0))
          rw [hX, map_X]
        rw [← hid]
        exact subst_coordOfRealAnalytic_eq hh_an hh_an analyticAt_id hh0 hh_inv
    have hh₀_invC : IsInvolution h₀C := hmk_inv_C h₀ hh₀_an hh₀0 hh₀d0 hh₀_inv
    have hh₁_invC : IsInvolution h₁C := hmk_inv_C h₁ hh₁_an hh₁0 hh₁d0 hh₁_inv
    have hsub_ts_eq : ∀ (h : ℝ → ℝ) (hh_an : AnalyticAt ℝ h 0) (hh0 : h 0 = 0)
        (hhd0 : deriv h 0 = -1) (v : ℝ → ℝ) (hv : IsNormalizedCoord v)
        (hveq : ∀ᶠ x in 𝓝 (0 : ℝ), v x = ψInv (x - h x)),
        (complexCoordOfNormalized v hv).toPowerSeries =
          ψC⁻¹.toPowerSeries.subst
            (X - (coordOfRealAnalytic h hh0 (by rw [hhd0]; norm_num)).toPowerSeries) := by
      intro h hh_an hh0 hhd0 v hv hveq
      rw [← hψ_inv_eq, toPowerSeries_complexCoordOfNormalized, toPowerSeries_coordOfRealAnalytic,
        toPowerSeries_coordOfRealAnalytic]
      have hsub_map : X - PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries h 0) =
          PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries (fun x : ℝ ↦ x - h x) 0) := by
        have hX : taylorSeries (fun x : ℝ ↦ x) 0 = X := by
          simpa using (taylorSeries_sub_const (𝕜 := ℝ) (a := 0))
        have hd : taylorSeries (fun x : ℝ ↦ x - h x) 0 =
            taylorSeries (fun x : ℝ ↦ x) 0 - taylorSeries h 0 :=
          TauCeti.taylorSeries_sub analyticAt_id hh_an
        rw [hd, map_sub, hX, map_X]
      rw [hsub_map]
      exact (subst_coordOfRealAnalytic_eq hψInv_an (analyticAt_id.sub hh_an)
        ((isNormalizedCoord_def v).mp hv).1 (by simp [hh0])
        (hveq.mono fun x hx ↦ hx.symm)).symm
    refine (corollary1_2_formal hv₀ hv₁).mpr ⟨ψC, h₀C, h₁C,
      isConvergent_coordOfRealAnalytic hψ_an hψ0 hψd0,
      isOddSeries_taylorSeries_map_of_odd hψ_an (Eventually.of_forall hψ_odd),
      isConvergent_coordOfRealAnalytic hh₀_an hh₀0 (by rw [hh₀d0]; norm_num), hh₀_invC,
      isConvergent_coordOfRealAnalytic hh₁_an hh₁0 (by rw [hh₁d0]; norm_num), hh₁_invC,
      hsub_ts_eq h₀ hh₀_an hh₀0 hh₀d0 v₀ hv₀ hv₀_eq,
      hsub_ts_eq h₁ hh₁_an hh₁0 hh₁d0 v₁ hv₁ hv₁_eq⟩

end CorollaryOneTwo

section IsochronicityAndWitnesses

/-- **Isochronicity via Theorem 1 (`isonormal_01.tex:239-243`)**:
a normalized potential `V = v^2 / 2` is isonormal to the harmonic potential `x^2 / 2` if and
only if it is locally isochronous (`IsLocalIsochronous v hv`). -/
theorem theorem1_iso_iff_isLocalIsochronous {v : ℝ → ℝ} (hv : IsNormalizedCoord v) :
    IsIsonormal (potentialFromCoord (fun x : ℝ ↦ x)) (potentialFromCoord v) ↔
      IsLocalIsochronous v hv := by
  refine ⟨fun hiso ↦ hiso.isLocalIsochronous hv, fun hiso ↦ ?_⟩
  have hT_id : periodOfEnergy (fun x : ℝ ↦ x) isNormalizedCoord_id =ᶠ[𝓝[>] (0 : ℝ)]
      periodOfEnergy v hv := by
    have h2pi := (isLocalIsochronous_iff_period_eq_two_pi v hv).mp hiso
    filter_upwards [periodOfEnergy_id_eventuallyEq, h2pi] with E h1 h2
    exact h1.trans h2.symm
  exact (theorem1_isonormal_iff_periodOfEnergy_eventuallyEq isNormalizedCoord_id hv).mpr hT_id

/-- **Non-even isochronous Cayley witness (`cayleyIsoCoord`)**:
`v(x) = x * (1 + x) / (1 + 2 * x)` and its companion Cayley involution
`h(x) = -x / (1 + 2 * x)` satisfy `v(x) = (x - h(x)) / 2` near `0`. -/
@[expose] noncomputable def cayleyIsoCoord (x : ℝ) : ℝ :=
  x * (1 + x) / (1 + 2 * x)

/-- The Cayley involution `h(x) = -x / (1 + 2 * x)`. -/
@[expose] noncomputable def cayleyInvolution (x : ℝ) : ℝ :=
  -x / (1 + 2 * x)

theorem cayleyIsoCoord_apply (x : ℝ) :
    cayleyIsoCoord x = x * (1 + x) / (1 + 2 * x) :=
  rfl

theorem cayleyInvolution_apply (x : ℝ) :
    cayleyInvolution x = -x / (1 + 2 * x) :=
  rfl

theorem isNormalizedCoord_cayleyIsoCoord : IsNormalizedCoord cayleyIsoCoord := by
  rw [isNormalizedCoord_def]
  have hden_an : AnalyticAt ℝ (fun x : ℝ ↦ 1 + 2 * x) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hden0 : (1 + 2 * (0 : ℝ)) ≠ 0 := by norm_num
  have hnum_an : AnalyticAt ℝ (fun x : ℝ ↦ x * (1 + x)) 0 :=
    analyticAt_id.mul (analyticAt_const.add analyticAt_id)
  refine ⟨hnum_an.div hden_an hden0, by simp [cayleyIsoCoord], ?_⟩
  have hd_num : HasDerivAt (fun x : ℝ ↦ x * (1 + x)) 1 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).fun_mul
      ((hasDerivAt_const (0 : ℝ) 1).fun_add (hasDerivAt_id 0))
    simpa using h1
  have hd_den : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) 1).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    simpa using h1
  have hd_div := hd_num.fun_div hd_den hden0
  simpa [show (fun x : ℝ ↦ x * (1 + x) / (1 + 2 * x)) = cayleyIsoCoord from rfl] using hd_div.deriv

theorem isRealAnalyticInvolution_cayleyInvolution :
    IsRealAnalyticInvolution cayleyInvolution := by
  rw [isRealAnalyticInvolution_def]
  have hden_an : AnalyticAt ℝ (fun x : ℝ ↦ 1 + 2 * x) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hden0 : (1 + 2 * (0 : ℝ)) ≠ 0 := by norm_num
  refine ⟨analyticAt_id.neg.div hden_an hden0, by simp [cayleyInvolution], ?_, ?_⟩
  · have hd_den : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) 1).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      simpa using h1
    have hd_div := (hasDerivAt_neg (0 : ℝ)).fun_div hd_den hden0
    simpa [show (fun x : ℝ ↦ -x / (1 + 2 * x)) = cayleyInvolution from rfl] using hd_div.deriv
  · filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
    have h1 : 1 + 2 * x ≠ 0 := by linarith
    have hden2 : 1 + 2 * (-x / (1 + 2 * x)) = 1 / (1 + 2 * x) := by
      rw [mul_div_assoc', add_div' _ _ _ h1]
      ring_nf
    dsimp [cayleyInvolution]
    rw [hden2, show -(-x / (1 + 2 * x)) / (1 / (1 + 2 * x)) =
      x / (1 + 2 * x) * (1 + 2 * x) by rw [div_div_eq_mul_div, div_one]; ring,
      div_mul_cancel₀ _ h1]

theorem cayleyIsoCoord_eq_half_sub_involution :
    ∀ᶠ x in 𝓝 (0 : ℝ), cayleyIsoCoord x = (x - cayleyInvolution x) / 2 := by
  filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
  have h1 : 1 + 2 * x ≠ 0 := by linarith
  dsimp [cayleyIsoCoord, cayleyInvolution]
  rw [neg_div, sub_neg_eq_add, add_div' _ _ _ h1, div_div]
  have hnum : (x * (1 + 2 * x) + x) = x * (1 + x) * 2 := by ring
  rw [hnum, mul_comm (1 + 2 * x) 2, ← div_div, mul_div_cancel_right₀ _ two_ne_zero]

theorem cayleyPotential_not_even :
    potentialFromCoord cayleyIsoCoord (-1 / 4) ≠ potentialFromCoord cayleyIsoCoord (1 / 4) := by
  simp only [potentialFromCoord_apply, cayleyIsoCoord]
  norm_num

theorem isLocalIsochronous_cayleyIsoCoord :
    IsLocalIsochronous cayleyIsoCoord isNormalizedCoord_cayleyIsoCoord :=
  (isLocalIsochronous_iff_exists_involution isNormalizedCoord_cayleyIsoCoord).mpr
    ⟨cayleyInvolution, isRealAnalyticInvolution_cayleyInvolution,
      cayleyIsoCoord_eq_half_sub_involution⟩

theorem isIsonormal_id_cayleyIsoCoord :
    IsIsonormal (potentialFromCoord (fun x : ℝ ↦ x)) (potentialFromCoord cayleyIsoCoord) :=
  (theorem1_iso_iff_isLocalIsochronous isNormalizedCoord_cayleyIsoCoord).mpr
    isLocalIsochronous_cayleyIsoCoord

/-- **Negative non-isochronous cubic witness (`cubicCoord x = x + x ^ 3`)**:
`cubicCoord` is a normalized odd coordinate whose potential `V(x) = (x + x ^ 3) ^ 2 / 2` is not
isonormal to `x ^ 2 / 2` and not locally isochronous. -/
@[expose] noncomputable def cubicCoord (x : ℝ) : ℝ :=
  x + x ^ 3

theorem cubicCoord_apply (x : ℝ) : cubicCoord x = x + x ^ 3 :=
  rfl

theorem isNormalizedCoord_cubicCoord : IsNormalizedCoord cubicCoord := by
  rw [isNormalizedCoord_def]
  refine ⟨analyticAt_id.add (analyticAt_id.pow 3), by simp [cubicCoord], ?_⟩
  have hd := (hasDerivAt_id (0 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).fun_pow 3)
  simpa [show (fun x : ℝ ↦ x + x ^ 3) = cubicCoord from rfl] using hd.deriv

theorem not_isIsonormal_id_cubicCoord :
    ¬ IsIsonormal (potentialFromCoord (fun x : ℝ ↦ x)) (potentialFromCoord cubicCoord) := by
  intro hiso
  obtain ⟨Θ, hΘ_coe, -, h0_tgt, hw0, -, hΘ_an, -, -, -⟩ :=
    isNormalizedCoord_cubicCoord.exists_local_inverse
  let w : ℝ → ℝ := Θ.symm
  have hwan : AnalyticAt ℝ w 0 := hΘ_an 0 h0_tgt
  have hvw : ∀ᶠ z in 𝓝 (0 : ℝ), cubicCoord (w z) = z := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with z hz
    simpa [hΘ_coe, w] using Θ.right_inv hz
  have hodd_cubic : ∀ x : ℝ, cubicCoord (-x) = -cubicCoord x := fun x ↦ by
    simp [cubicCoord]; ring
  have hw_odd : ∀ᶠ z in 𝓝 (0 : ℝ), w (-z) = -w z :=
    odd_local_inverse_of_odd_coord isNormalizedCoord_cubicCoord
      (Eventually.of_forall hodd_cubic) hwan hw0 hvw
  have h2z := (theorem1_isonormal_iff_odd_inverse_eq isNormalizedCoord_id
    isNormalizedCoord_cubicCoord analyticAt_id rfl (Eventually.of_forall fun _ ↦ rfl)
    hwan hw0 hvw).mp hiso
  have hcubic_zero : ∀ᶠ z in 𝓝 (0 : ℝ), z ^ 3 = 0 := by
    filter_upwards [hw_odd, h2z, hvw] with z hwo hz2 hvwz
    have hwz : w z = z := by
      dsimp at hz2
      linarith
    rw [hwz] at hvwz
    dsimp [cubicCoord] at hvwz
    linarith
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hcubic_zero
  have hmem : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hz3 : (δ / 2) ^ 3 = 0 := hδ_sub hmem
  exact (pow_ne_zero 3 (half_pos hδ_pos).ne') hz3

theorem not_isLocalIsochronous_cubicCoord :
    ¬ IsLocalIsochronous cubicCoord isNormalizedCoord_cubicCoord := by
  intro hiso
  exact not_isIsonormal_id_cubicCoord
    ((theorem1_iso_iff_isLocalIsochronous isNormalizedCoord_cubicCoord).mpr hiso)

end IsochronicityAndWitnesses

end Papers.arxiv_2608_24624
