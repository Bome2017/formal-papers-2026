module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14802.PottsBasinDeformation
public import Papers.arxiv_2608_14802.TimeDependentContraction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Stability, Implicit-Function Continuation, and Root-Marginal Trapping for Potts

Complexified spectra and `IsFStable` classification of three-state Potts fixed points, uniform
trapping balls around `pottsFixedPlus θ i`, smooth implicit-function continuation of
`pottsFixedPlus` (`pottsTimeEvolvedLim`), and exponential separation of root marginals `R_{t,2}`
under standard Lean axioms (`arXiv:2608.14802v1`; spin indexing `0 ↔ spin 1`, `1 ↔ spin 2`,
`2 ↔ spin 3`).

## Main declarations

- `Papers.arxiv_2608_14802.isFStable_pottsFixedPlus`,
  `Papers.arxiv_2608_14802.isFStable_pottsFreeFixed_of_lt_four`,
  `Papers.arxiv_2608_14802.not_isFStable_pottsFreeFixed_of_four_lt`,
  `Papers.arxiv_2608_14802.exists_saddle_spectrum_pottsFixedMinus`,
  `Papers.arxiv_2608_14802.not_isFStable_pottsFixedMinus`
- `Papers.arxiv_2608_14802.pottsTrappingRadius`,
  `Papers.arxiv_2608_14802.pottsTrappingRadius_spec`,
  `Papers.arxiv_2608_14802.exists_pottsTrappingRadius`
- `Papers.arxiv_2608_14802.pottsParamHomRecursion`,
  `Papers.arxiv_2608_14802.exists_pottsParamFixedPointBranch`,
  `Papers.arxiv_2608_14802.tendsto_pottsTimeEvolvedLim_atTop`,
  `Papers.arxiv_2608_14802.exists_pottsTimeEvolvedLim_continuation`
- `Papers.arxiv_2608_14802.pottsRefWeightA`, `Papers.arxiv_2608_14802.pottsRefWeightB`,
  `Papers.arxiv_2608_14802.pottsRefWeightGap`,
  `Papers.arxiv_2608_14802.relativeRootWeight_pottsFixedPlus_one`,
  `Papers.arxiv_2608_14802.relativeRootWeight_pottsFixedPlus_two`,
  `Papers.arxiv_2608_14802.abs_relativeRootWeight_pottsTransfer_sub_le`,
  `Papers.arxiv_2608_14802.pottsRootMarginalDiffSet`,
  `Papers.arxiv_2608_14802.exists_pottsTotalBadnessTrapping`,
  `Papers.arxiv_2608_14802.exists_pottsTotalBadnessTrapping_five`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`: `\label{lem: Fixed points normalized simplex Potts model}`,
and `\label{eq: Rewrite R_{t,2}}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Finset Filter Topology
open scoped ContDiff NNReal ENNReal

/-! ### 1. Complexified Spectrum and `IsFStable` Classification of Potts Fixed Points -/

private noncomputable def swapVec (i : Fin 3) : simplexTangent (Fin 3) :=
  ⟨pottsTangentSwap i, pottsTangentSwap_mem_simplexTangent i⟩
private noncomputable def contrastVec (i : Fin 3) : simplexTangent (Fin 3) :=
  ⟨pottsTangentContrast i, pottsTangentContrast_mem_simplexTangent i⟩
private noncomputable def swapCoord (i : Fin 3) : simplexTangent (Fin 3) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 2)).comp
    (simplexTangent (Fin 3)).subtypeL)
private noncomputable def contrastCoord (i : Fin 3) : simplexTangent (Fin 3) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (simplexTangent (Fin 3)).subtypeL)
private noncomputable def projSwap (i : Fin 3) :
    simplexTangent (Fin 3) →L[ℝ] simplexTangent (Fin 3) := (swapCoord i).smulRight (swapVec i)
private noncomputable def projContrast (i : Fin 3) :
    simplexTangent (Fin 3) →L[ℝ] simplexTangent (Fin 3) :=
  (contrastCoord i).smulRight (contrastVec i)
private theorem pottsProj_relations (i : Fin 3) :
    projSwap i + projContrast i = 1 ∧ projSwap i * projSwap i = projSwap i ∧
      projContrast i * projContrast i = projContrast i ∧ projSwap i * projContrast i = 0 ∧
      projContrast i * projSwap i = 0 := by
  have hc11 : swapCoord i (swapVec i) = 1 := by
    fin_cases i <;> simp [swapCoord, swapVec, pottsTangentSwap_def] <;> norm_num
  have hc12 : swapCoord i (contrastVec i) = 0 := by
    fin_cases i <;> simp [swapCoord, contrastVec, pottsTangentContrast_def]
  have hc21 : contrastCoord i (swapVec i) = 0 := by
    fin_cases i <;> simp [contrastCoord, swapVec, pottsTangentSwap_def]
  have hc22 : contrastCoord i (contrastVec i) = 1 := by
    fin_cases i <;> simp [contrastCoord, contrastVec, pottsTangentContrast_def]
  refine ⟨?_, by ext h j; simp [projSwap, hc11], by ext h j; simp [projContrast, hc22],
    by ext h j; simp [projSwap, projContrast, hc12],
    by ext h j; simp [projSwap, projContrast, hc21]⟩
  ext h j
  have h1 : swapCoord i h = (h.1 (i + 1) - h.1 (i + 2)) / 2 := by simp [swapCoord]; ring
  have h2 : contrastCoord i h = h.1 i / 2 := by simp [contrastCoord]; ring
  simpa [projSwap, projContrast, swapVec, contrastVec, h1, h2] using
    (congr_fun (eq_smul_pottsTangentSwap_add_contrast h.2 i) j).symm
private theorem pottsTangent_op_decomp (i : Fin 3)
    (T : simplexTangent (Fin 3) →L[ℝ] simplexTangent (Fin 3)) {μ₁ μ₂ : ℝ}
    (h₁ : (T (swapVec i)).1 = μ₁ • pottsTangentSwap i)
    (h₂ : (T (contrastVec i)).1 = μ₂ • pottsTangentContrast i) :
    T = μ₁ • projSwap i + μ₂ • projContrast i := by
  have hT₁ : T (swapVec i) = μ₁ • swapVec i := Subtype.ext h₁
  have hT₂ : T (contrastVec i) = μ₂ • contrastVec i := Subtype.ext h₂
  obtain ⟨hsum, _, _, _, _⟩ := pottsProj_relations i
  refine ContinuousLinearMap.ext fun h ↦ ?_
  have hh : h = projSwap i h + projContrast i h := by
    simpa using (ContinuousLinearMap.ext_iff.mp hsum h).symm
  conv_lhs => rw [hh, map_add]
  change T (projSwap i h) + T (projContrast i h) = μ₁ • (projSwap i h) + μ₂ • (projContrast i h)
  simp only [projSwap, projContrast, ContinuousLinearMap.smulRight_apply, map_smul, hT₁, hT₂,
    smul_smul, mul_comm _ μ₁, mul_comm _ μ₂]
private theorem complexify_smul_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) (T : X →L[ℝ] X) : (r • T).complexify = (r : ℂ) • T.complexify := by
  refine (((r • T).eq_complexify_iff _).mpr fun x ↦ ?_).symm
  apply TauCeti.Complexification.ext <;> simp
private theorem idempotent_linComb_inv {𝕜 R : Type*} [Field 𝕜] [Ring R] [Algebra 𝕜 R] {P₁ P₂ : R}
    (hsum : P₁ + P₂ = 1) (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂) (h12 : P₁ * P₂ = 0)
    (h21 : P₂ * P₁ = 0) {c₁ c₂ : 𝕜} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (c₁ • P₁ + c₂ • P₂) * (c₁⁻¹ • P₁ + c₂⁻¹ • P₂) = 1 ∧
      (c₁⁻¹ • P₁ + c₂⁻¹ • P₂) * (c₁ • P₁ + c₂ • P₂) = 1 := by
  refine ⟨?_, ?_⟩ <;> rw [mul_add, add_mul, add_mul] <;>
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h11, h22, h12, h21, smul_zero, add_zero,
      zero_add]
  · rw [inv_mul_cancel₀ hc₁, inv_mul_cancel₀ hc₂, one_smul, one_smul, hsum]
  · rw [mul_inv_cancel₀ hc₁, mul_inv_cancel₀ hc₂, one_smul, one_smul, hsum]
private theorem isInvertible_sub_id_of_pottsTangent_eig (i : Fin 3)
    (T : simplexTangent (Fin 3) →L[ℝ] simplexTangent (Fin 3)) {μ₁ μ₂ : ℝ}
    (h₁ : (T (swapVec i)).1 = μ₁ • pottsTangentSwap i)
    (h₂ : (T (contrastVec i)).1 = μ₂ • pottsTangentContrast i) (hμ₁ : μ₁ ≠ 1) (hμ₂ : μ₂ ≠ 1) :
    (T - ContinuousLinearMap.id ℝ (simplexTangent (Fin 3))).IsInvertible := by
  obtain ⟨hsum, hp11, hp22, hp12, hp21⟩ := pottsProj_relations i
  have hsub : T - ContinuousLinearMap.id ℝ (simplexTangent (Fin 3)) =
      (μ₁ - 1) • projSwap i + (μ₂ - 1) • projContrast i := by
    change T - 1 = _; rw [pottsTangent_op_decomp i T h₁ h₂, ← hsum]
    simp only [sub_smul, one_smul]; abel
  obtain ⟨hm1, hm2⟩ := idempotent_linComb_inv hsum hp11 hp22 hp12 hp21 (sub_ne_zero.mpr hμ₁)
    (sub_ne_zero.mpr hμ₂)
  exact hsub ▸ ContinuousLinearMap.IsInvertible.of_inverse hm1 hm2
private theorem spectrum_and_radius_of_pottsTangent_eig (i : Fin 3)
    (T : simplexTangent (Fin 3) →L[ℝ] simplexTangent (Fin 3)) {μ₁ μ₂ : ℝ}
    (h₁ : (T (swapVec i)).1 = μ₁ • pottsTangentSwap i)
    (h₂ : (T (contrastVec i)).1 = μ₂ • pottsTangentContrast i) :
    spectrum ℂ T.complexify = {(μ₁ : ℂ), (μ₂ : ℂ)} ∧
      gelfandRadius T.complexify = max |μ₁| |μ₂| := by
  obtain ⟨hsum, hp11, hp22, hp12, hp21⟩ := pottsProj_relations i
  let alg := ContinuousLinearMap.complexifyAlgHom (simplexTangent (Fin 3))
  set Q₁ := alg (projSwap i); set Q₂ := alg (projContrast i)
  have hQsum : Q₁ + Q₂ = 1 := by simpa [Q₁, Q₂] using congrArg alg hsum
  have hQ11 : Q₁ * Q₁ = Q₁ := by simpa [Q₁] using congrArg alg hp11
  have hQ22 : Q₂ * Q₂ = Q₂ := by simpa [Q₂] using congrArg alg hp22
  have hQ12 : Q₁ * Q₂ = 0 := by simpa [Q₁, Q₂] using congrArg alg hp12
  have hQ21 : Q₂ * Q₁ = 0 := by simpa [Q₁, Q₂] using congrArg alg hp21
  have hT_cx : T.complexify = (μ₁ : ℂ) • Q₁ + (μ₂ : ℂ) • Q₂ := by
    have h := congrArg alg (pottsTangent_op_decomp i T h₁ h₂); rw [map_add] at h
    simpa only [Q₁, Q₂, alg, ContinuousLinearMap.complexifyAlgHom_apply, complexify_smul_real]
      using h
  have heig : ∀ (v : simplexTangent (Fin 3)) {μ : ℝ}, v.1 ≠ 0 → (T v).1 = μ • v.1 →
      (μ : ℂ) ∈ spectrum ℂ T.complexify := fun v {μ} hv0 hTv hu ↦ hv0 <| by
    have hTv' : T v = μ • v := Subtype.ext hTv
    have hker : (algebraMap ℂ _ (μ : ℂ) - T.complexify)
        (TauCeti.Complexification.ofReal v) = 0 := by
      change (μ : ℂ) • TauCeti.Complexification.ofReal v -
        T.complexify (TauCeti.Complexification.ofReal v) = 0
      rw [ContinuousLinearMap.complexify_ofReal, hTv']
      apply sub_eq_zero.mpr; apply TauCeti.Complexification.ext <;> simp
    have hzero := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1 (hker.trans (map_zero _).symm)
    simpa using congrArg Subtype.val (congrArg TauCeti.Complexification.re hzero)
  have hspec : spectrum ℂ T.complexify = {(μ₁ : ℂ), (μ₂ : ℂ)} := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨fun hz ↦ ?_, ?_⟩
    · by_contra hne; push Not at hne; rw [spectrum.mem_iff] at hz; apply hz
      have halg_z : algebraMap ℂ _ z - T.complexify =
          (z - (μ₁ : ℂ)) • Q₁ + (z - (μ₂ : ℂ)) • Q₂ := by
        rw [Algebra.algebraMap_eq_smul_one, ← hQsum, smul_add, hT_cx]; simp only [sub_smul]; abel
      obtain ⟨hm1, hm2⟩ := idempotent_linComb_inv hQsum hQ11 hQ22 hQ12 hQ21 (sub_ne_zero.mpr hne.1)
        (sub_ne_zero.mpr hne.2)
      rw [halg_z]; exact ⟨⟨_, _, hm1, hm2⟩, rfl⟩
    · rintro (rfl | rfl)
      exacts [heig (swapVec i) (pottsTangentSwap_ne_zero i) h₁,
        heig (contrastVec i) (pottsTangentContrast_ne_zero i) h₂]
  refine ⟨hspec, ?_⟩
  have hnn (r : ℝ) : (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |r| := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  let S : Set ℂ := {(μ₁ : ℂ), (μ₂ : ℂ)}; let f (k : ℂ) (_ : k ∈ S) : ℝ≥0∞ := ‖k‖₊
  have hrad_enn : ENNReal.ofReal (gelfandRadius T.complexify) = ENNReal.ofReal (max |μ₁| |μ₂|) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital, hspec]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
    · rcases hz with rfl | rfl <;> rw [hnn]
      exacts [ENNReal.ofReal_le_ofReal (le_max_left _ _),
        ENNReal.ofReal_le_ofReal (le_max_right _ _)]
    · rw [ENNReal.ofReal_max, max_le_iff]
      exact ⟨hnn μ₁ ▸ le_iSup₂ (f := f) (μ₁ : ℂ) (Set.mem_insert _ _),
        hnn μ₂ ▸ le_iSup₂ (f := f) (μ₂ : ℂ) (Set.mem_insert_of_mem _ rfl)⟩
  have h1 := congrArg ENNReal.toReal hrad_enn
  rwa [ENNReal.toReal_ofReal (gelfandRadius_nonneg _),
    ENNReal.toReal_ofReal (le_max_of_le_left (abs_nonneg _))] at h1
/-- Complexified spectrum `{λ₁(u_+), λ₂(u_+)}` of `Df(l_+^{(i)})` for `θ > 1 + 2 √2`. -/
theorem spectrum_complexify_homRecursionDiff_pottsFixedPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) :
    spectrum ℂ (homRecursionDiff (pottsTransfer θ) 2 (pottsFixedPlus θ i)).complexify =
      {(pottsEig1 (pottsUPlus θ) : ℂ), (pottsEig2 (pottsUPlus θ) : ℂ)} :=
  (spectrum_and_radius_of_pottsTangent_eig i _ (fderiv_homRecursion_pottsFixedPlus_swap hθ i)
    (fderiv_homRecursion_pottsFixedPlus_contrast hθ i)).1
/-- Exact Gelfand spectral radius `max (λ₁(u_+)) (λ₂(u_+))` of `Df(l_+^{(i)})`. -/
theorem homSpectralRadius_pottsFixedPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    homSpectralRadius (pottsTransfer θ) 2 (pottsFixedPlus θ i) =
      max (pottsEig1 (pottsUPlus θ)) (pottsEig2 (pottsUPlus θ)) := by
  rw [homSpectralRadius_def, (spectrum_and_radius_of_pottsTangent_eig i _
    (fderiv_homRecursion_pottsFixedPlus_swap hθ i)
    (fderiv_homRecursion_pottsFixedPlus_contrast hθ i)).2,
    abs_of_pos (pottsEig1_pottsUPlus_mem_Ioo hθ).1, abs_of_pos (pottsEig2_pottsUPlus_mem_Ioo hθ).1]
/-- Every symmetry-breaking fixed point `pottsFixedPlus θ i` is `f`-stable for `θ > 1 + 2 √2`. -/
theorem isFStable_pottsFixedPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    IsFStable (pottsTransfer θ) 2 (pottsFixedPlus θ i) := by
  rw [isFStable_iff, homSpectralRadius_pottsFixedPlus hθ i]
  exact max_lt (pottsEig1_pottsUPlus_mem_Ioo hθ).2 (pottsEig2_pottsUPlus_mem_Ioo hθ).2
/-- Scalar action `Df(l_free) = λ_free(θ) • id` on `simplexTangent (Fin 3)` for `0 < θ`. -/
theorem homRecursionDiff_pottsFreeFixed {θ : ℝ} (hθ : 0 < θ) :
    homRecursionDiff (pottsTransfer θ) 2 pottsFreeFixed =
      pottsFreeEig θ • ContinuousLinearMap.id ℝ (simplexTangent (Fin 3)) := by
  ext h j; simpa using congr_fun (fderiv_homRecursion_pottsFreeFixed hθ h.2) j
/-- Complexified spectrum `{λ_free(θ)}` of `Df(l_free)` for `0 < θ`. -/
theorem spectrum_complexify_homRecursionDiff_pottsFreeFixed {θ : ℝ} (hθ : 0 < θ) :
    spectrum ℂ (homRecursionDiff (pottsTransfer θ) 2 pottsFreeFixed).complexify =
      {(pottsFreeEig θ : ℂ)} := by
  simpa using (spectrum_and_radius_of_pottsTangent_eig 0
    (homRecursionDiff (pottsTransfer θ) 2 pottsFreeFixed)
    (fderiv_homRecursion_pottsFreeFixed hθ (pottsTangentSwap_mem_simplexTangent 0))
    (fderiv_homRecursion_pottsFreeFixed hθ (pottsTangentContrast_mem_simplexTangent 0))).1
/-- Exact Gelfand spectral radius `|λ_free(θ)|` of `Df(l_free)` for `0 < θ`. -/
theorem homSpectralRadius_pottsFreeFixed {θ : ℝ} (hθ : 0 < θ) :
    homSpectralRadius (pottsTransfer θ) 2 pottsFreeFixed = |pottsFreeEig θ| := by
  simpa [homSpectralRadius_def] using (spectrum_and_radius_of_pottsTangent_eig 0
    (homRecursionDiff (pottsTransfer θ) 2 pottsFreeFixed)
    (fderiv_homRecursion_pottsFreeFixed hθ (pottsTangentSwap_mem_simplexTangent 0))
    (fderiv_homRecursion_pottsFreeFixed hθ (pottsTangentContrast_mem_simplexTangent 0))).2
/-- For `1 < θ < 4`, the uniform free fixed point `pottsFreeFixed` satisfies `IsFStable`. -/
theorem isFStable_pottsFreeFixed_of_lt_four {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 4) :
    IsFStable (pottsTransfer θ) 2 pottsFreeFixed := by
  obtain ⟨hf0, hf1⟩ := pottsFreeEig_mem_Ioo_of_lt_four hθ₁ hθ₂
  rwa [isFStable_iff, homSpectralRadius_pottsFreeFixed (zero_lt_one.trans hθ₁), abs_of_pos hf0]
/-- For `4 < θ`, `pottsFreeFixed` is not `f`-stable (`homSpectralRadius = pottsFreeEig θ > 1`). -/
theorem not_isFStable_pottsFreeFixed_of_four_lt {θ : ℝ} (hθ : 4 < θ) :
    ¬IsFStable (pottsTransfer θ) 2 pottsFreeFixed := by
  have hgt := one_lt_pottsFreeEig_of_four_lt hθ
  rw [isFStable_iff, homSpectralRadius_pottsFreeFixed (by linarith),
    abs_of_pos (zero_lt_one.trans hgt)]; linarith
/-- Complexified spectrum `{λ₁(u_-), λ₂(u_-)}` of `Df(l_-^{(i)})` for `θ > 1 + 2 √2`. -/
theorem spectrum_complexify_homRecursionDiff_pottsFixedMinus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) :
    spectrum ℂ (homRecursionDiff (pottsTransfer θ) 2 (pottsFixedMinus θ i)).complexify =
      {(pottsEig1 (pottsUMinus θ) : ℂ), (pottsEig2 (pottsUMinus θ) : ℂ)} :=
  (spectrum_and_radius_of_pottsTangent_eig i _ (fderiv_homRecursion_pottsFixedMinus_swap hθ i)
    (fderiv_homRecursion_pottsFixedMinus_contrast hθ i)).1
/-- Exact Gelfand spectral radius `max (λ₁(u_-)) (λ₂(u_-))` of `Df(l_-^{(i)})`. -/
theorem homSpectralRadius_pottsFixedMinus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    homSpectralRadius (pottsTransfer θ) 2 (pottsFixedMinus θ i) =
      max (pottsEig1 (pottsUMinus θ)) (pottsEig2 (pottsUMinus θ)) := by
  have hu := pottsUMinus_pos hθ
  have he1 : 0 < pottsEig1 (pottsUMinus θ) := by rw [pottsEig1_def]; positivity
  have he2 : 0 < pottsEig2 (pottsUMinus θ) := by rw [pottsEig2_def]; positivity
  rw [homSpectralRadius_def, (spectrum_and_radius_of_pottsTangent_eig i _
    (fderiv_homRecursion_pottsFixedMinus_swap hθ i)
    (fderiv_homRecursion_pottsFixedMinus_contrast hθ i)).2, abs_of_pos he1, abs_of_pos he2]
/-- Saddle spectral decomposition of `Df(l_-^{(i)})` for `θ > 1 + 2 √2` with `θ ≠ 4`. -/
theorem exists_saddle_spectrum_pottsFixedMinus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (hθ4 : θ ≠ 4)
    (i : Fin 3) : ∃ μ₁ μ₂ : ℂ,
      spectrum ℂ (homRecursionDiff (pottsTransfer θ) 2 (pottsFixedMinus θ i)).complexify =
        {μ₁, μ₂} ∧ ‖μ₂‖ < 1 ∧ 1 < ‖μ₁‖ := by
  rcases lt_or_gt_of_ne hθ4 with hlt | hgt
  · obtain ⟨⟨he1a, _⟩, he2⟩ := pottsEig_pottsUMinus_of_lt_four hθ hlt
    refine ⟨(pottsEig2 (pottsUMinus θ) : ℂ), (pottsEig1 (pottsUMinus θ) : ℂ), ?_,
      by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos he1a],
      by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans he2)]⟩
    rw [spectrum_complexify_homRecursionDiff_pottsFixedMinus hθ i, Set.pair_comm]
  · obtain ⟨he1, he2a, _⟩ := pottsEig_pottsUMinus_of_four_lt hgt
    exact ⟨(pottsEig1 (pottsUMinus θ) : ℂ), (pottsEig2 (pottsUMinus θ) : ℂ),
      spectrum_complexify_homRecursionDiff_pottsFixedMinus hθ i,
      by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos he2a],
      by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans he1)]⟩
/-- Every saddle fixed point `pottsFixedMinus θ i` fails `IsFStable` for `θ > 1 + 2 √2`, `θ ≠ 4`. -/
theorem not_isFStable_pottsFixedMinus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (hθ4 : θ ≠ 4)
    (i : Fin 3) : ¬IsFStable (pottsTransfer θ) 2 (pottsFixedMinus θ i) := by
  rw [isFStable_iff_forall_spectrum_norm_lt_one]
  obtain ⟨μ₁, _, hsp, _, hgt⟩ := exists_saddle_spectrum_pottsFixedMinus hθ hθ4 i
  exact fun hall ↦ (hall μ₁ (hsp ▸ Set.mem_insert _ _)).not_gt hgt

/-! ### 2. Uniform Trapping Neighborhoods Around `pottsFixedPlus` (Corollary 1) -/

/-- Openness in `S → ℝ` of `{x | adaptedNorm Q l (x - l) < r}`. -/
theorem isOpen_adaptedNorm_ball {S : Type*} [Fintype S] (Q : S → S → ℝ) (l : S → ℝ) (r : ℝ) :
    IsOpen {x : S → ℝ | adaptedNorm Q l (x - l) < r} := by
  let E_l : (S → ℝ) →L[ℝ] EuclideanSpace ℝ S := (adaptedEmbed Q l).toContinuousLinearMap
  exact isOpen_lt ((continuous_norm.comp (E_l.continuous.comp
    (continuous_id.sub continuous_const))).congr fun _ ↦ rfl) continuous_const
/-- Relative openness of `adaptedSimplexBall Q l r` in `simplex S`, with center membership. -/
theorem isOpen_subtype_preimage_adaptedSimplexBall {S : Type*} [Fintype S] (Q : S → S → ℝ)
    {l : S → ℝ} (hl : l ∈ simplex S) {r : ℝ} (hr : 0 < r) : l ∈ adaptedSimplexBall Q l r ∧
      IsOpen ((Subtype.val : simplex S → (S → ℝ)) ⁻¹' adaptedSimplexBall Q l r) := by
  refine ⟨⟨hl, by simpa using hr⟩, ?_⟩
  have heq : (Subtype.val : simplex S → (S → ℝ)) ⁻¹' adaptedSimplexBall Q l r =
      Subtype.val ⁻¹' {x : S → ℝ | adaptedNorm Q l (x - l) < r} := by
    ext x; simp [adaptedSimplexBall_def]
  exact heq ▸ (isOpen_adaptedNorm_ball Q l r).preimage continuous_subtype_val
/-- Positive trapping radius `R_i > 0` around `pottsFixedPlus θ i` for `θ > 1 + 2 √2`. -/
theorem exists_pottsTrappingRadius_of_spinodal {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    ∃ R > 0, ∀ r ∈ Set.Ioo 0 R, ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ k : Fin 3, ∀ v : Fin 2 → Fin 3 → ℝ,
      (∀ m, v m ∈ adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r) →
        timeDepInhomRecursion (pottsTransfer θ) (d := 2) t k v ∈
          adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r := by
  have hstab := isFStable_pottsFixedPlus hθ i
  obtain ⟨R, hR_pos, hR⟩ := exists_radius_time_contraction_adaptedSimplexBall
    (isPosSymmetricTransfer_pottsTransfer (by linarith [three_lt_one_add_two_mul_sqrt_two.1]))
    (by decide : 1 ≤ 2) (pottsFixedPlus_mem_simplex hθ i) (homRecursion_pottsFixedPlus hθ i) hstab
    ⟨left_lt_add_div_two.mpr (isFStable_iff.mp hstab),
      add_div_two_lt_right.mpr (isFStable_iff.mp hstab)⟩
  exact ⟨R, hR_pos, fun r hr ↦ by
    obtain ⟨_, _, t₁, ht₁, hG⟩ := hR r hr; exact ⟨t₁, ht₁, fun t ht k v hv ↦ (hG t ht k).1 v hv⟩⟩
/-- Canonical trapping radius threshold `R_i > 0` around `pottsFixedPlus θ i`. -/
noncomputable def pottsTrappingRadius (θ : ℝ) (i : Fin 3) : ℝ :=
  if hθ : 1 + 2 * Real.sqrt 2 < θ then (exists_pottsTrappingRadius_of_spinodal hθ i).choose else 0
theorem pottsTrappingRadius_pos {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    0 < pottsTrappingRadius θ i := by
  simpa [pottsTrappingRadius, hθ] using (exists_pottsTrappingRadius_of_spinodal hθ i).choose_spec.1
theorem pottsTrappingRadius_spec {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (pottsTrappingRadius θ i)) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ k : Fin 3, ∀ v : Fin 2 → Fin 3 → ℝ,
      (∀ m, v m ∈ adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r) →
        timeDepInhomRecursion (pottsTransfer θ) (d := 2) t k v ∈
          adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r :=
  (exists_pottsTrappingRadius_of_spinodal hθ i).choose_spec.2 r
    (by simpa [pottsTrappingRadius, hθ] using hr)
/-- For `4 < θ` and any spin `i : Fin 3`, there exists `R > 0` such that every adapted simplex ball
around `pottsFixedPlus θ i` of radius `r ∈ (0, R)` is eventually forward-invariant under
`timeDepInhomRecursion (pottsTransfer θ) (d := 2) t k` uniformly in `k : Fin 3`. -/
theorem exists_pottsTrappingRadius {θ : ℝ} (hθ : 4 < θ) (i : Fin 3) :
    ∃ R > 0, ∀ r ∈ Set.Ioo 0 R, ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ k : Fin 3, ∀ v : Fin 2 → Fin 3 → ℝ,
      (∀ m, v m ∈ adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r) →
        timeDepInhomRecursion (pottsTransfer θ) (d := 2) t k v ∈
          adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r :=
  exists_pottsTrappingRadius_of_spinodal (three_lt_one_add_two_mul_sqrt_two.2.trans hθ) i

/-! ### 3. Implicit-Function Continuation of `pottsFixedPlus` (Lemma 10) -/

/-- Parameterized Potts recursion `g_m^{[i]}(v)_k` with spin-flip ratio parameter `m`. -/
noncomputable def pottsParamHomRecursion (θ m : ℝ) (i : Fin 3) (v : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  (m ^ (if k = i then (0 : ℕ) else 1) * (transferLinear (pottsTransfer θ) v k) ^ 2) /
    ∑ a : Fin 3, m ^ (if a = i then (0 : ℕ) else 1) * (transferLinear (pottsTransfer θ) v a) ^ 2
theorem pottsParamHomRecursion_def (θ m : ℝ) (i : Fin 3) (v : Fin 3 → ℝ) (k : Fin 3) :
    pottsParamHomRecursion θ m i v k = (m ^ (if k = i then (0 : ℕ) else 1) *
      (transferLinear (pottsTransfer θ) v k) ^ 2) / ∑ a : Fin 3,
        m ^ (if a = i then (0 : ℕ) else 1) * (transferLinear (pottsTransfer θ) v a) ^ 2 := rfl
@[simp] theorem pottsParamHomRecursion_one (θ : ℝ) (i : Fin 3) (v : Fin 3 → ℝ) :
    pottsParamHomRecursion θ 1 i v = homRecursion (pottsTransfer θ) 2 v := by
  unfold pottsParamHomRecursion; ext k; simp only [homRecursion_apply, one_pow, one_mul]
/-- Identification `pottsParamHomRecursion θ (pottsM t) i v = timeDepHomRecursion ... t i v`. -/
theorem pottsParamHomRecursion_pottsM {θ : ℝ} (hθ : 0 < θ) (t : ℝ) (i : Fin 3) {v : Fin 3 → ℝ}
    (hv : v ∈ simplex (Fin 3)) :
    pottsParamHomRecursion θ (pottsM t) i v = timeDepHomRecursion (pottsTransfer θ) 2 t i v := by
  have hPii : spinFlipProb (Fin 3) t i i ≠ 0 := (spinFlipProb_self_pos t i).ne'
  have hw : ∀ a : Fin 3, spinFlipProb (Fin 3) t a i =
      spinFlipProb (Fin 3) t i i * (pottsM t) ^ (if a = i then (0 : ℕ) else 1) := fun a ↦ by
    by_cases hai : a = i; · subst hai; simp
    simp only [hai, ↓reduceIte, pow_one, pottsM_eq_spinFlipProb_div t hai]; field_simp [hPii]
  ext k
  rw [timeDepHomRecursion_eq_pow_div (pottsTransfer_pos hθ) 2 t i hv k, pottsParamHomRecursion,
    hw k, mul_assoc]
  have hsum : ∑ a : Fin 3, spinFlipProb (Fin 3) t a i * (transferLinear (pottsTransfer θ) v a) ^ 2 =
      spinFlipProb (Fin 3) t i i * ∑ a : Fin 3, (pottsM t) ^ (if a = i then (0 : ℕ) else 1) *
        (transferLinear (pottsTransfer θ) v a) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun a _ ↦ by rw [hw a, mul_assoc]
  rw [hsum]; exact (mul_div_mul_left _ _ hPii).symm
/-- `pottsParamHomRecursion θ m i v ∈ simplexRelInterior (Fin 3)` for `0 < θ`, `0 < m`. -/
theorem pottsParamHomRecursion_mem_simplexRelInterior {θ m : ℝ} (hθ : 0 < θ) (hm : 0 < m)
    (i : Fin 3) {v : Fin 3 → ℝ} (hv : v ∈ simplex (Fin 3)) :
    pottsParamHomRecursion θ m i v ∈ simplexRelInterior (Fin 3) := by
  have hterm : ∀ a : Fin 3, 0 < m ^ (if a = i then (0 : ℕ) else 1) *
      (transferLinear (pottsTransfer θ) v a) ^ 2 := fun a ↦
    mul_pos (pow_pos hm _) (sq_pos_of_pos (transferLinear_pos (pottsTransfer_pos hθ) hv a))
  have hden : 0 < ∑ a : Fin 3, m ^ (if a = i then (0 : ℕ) else 1) *
      (transferLinear (pottsTransfer θ) v a) ^ 2 := sum_pos (fun a _ ↦ hterm a) univ_nonempty
  refine mem_simplexRelInterior_iff_pos_and_sum.mpr ⟨fun k ↦ div_pos (hterm k) hden, ?_⟩
  simp_rw [pottsParamHomRecursion, ← sum_div]; exact div_self hden.ne'
private def chartDom : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
private theorem isOpen_chartDom : IsOpen chartDom :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const
    continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
private def chartProj : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1)
@[simp] private theorem chartProj_apply (v : Fin 3 → ℝ) : chartProj v = (v 0, v 1) := rfl
private noncomputable def chartEquiv : (ℝ × ℝ) ≃L[ℝ] simplexTangent (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.pi fun j : Fin 3 ↦ match j with
      | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ
      | 2 => -ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).codRestrict
      (simplexTangent (Fin 3)) fun q ↦ by
        rw [mem_simplexTangent_iff, Fin.sum_univ_three]; change q.1 + q.2 + (-q.1 - q.2) = 0; ring)
    (chartProj.comp (simplexTangent (Fin 3)).subtypeL) (fun ⟨_, _⟩ ↦ Prod.ext rfl rfl) fun h ↦ by
      have hsum : h.1 0 + h.1 1 + h.1 2 = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using mem_simplexTangent_iff.mp h.2
      (ext j; fin_cases j <;> simp); linarith
@[simp] private theorem chartEquiv_symm_apply (h : simplexTangent (Fin 3)) :
    chartEquiv.symm h = (h.1 0, h.1 1) := by simp [chartEquiv]
private noncomputable def sChart (p : ℝ × ℝ) (j : Fin 3) : ℝ :=
  (if j = 2 then (1 : ℝ) else 0) + (chartEquiv p).1 j
@[simp] private theorem sChart_zero (p : ℝ × ℝ) : sChart p 0 = p.1 := by simp [sChart, chartEquiv]
@[simp] private theorem sChart_one (p : ℝ × ℝ) : sChart p 1 = p.2 := by simp [sChart, chartEquiv]
@[simp] private theorem sChart_two (p : ℝ × ℝ) : sChart p 2 = 1 - p.1 - p.2 := by
  simp [sChart, chartEquiv]; ring
private theorem chart_proj_eq {v : Fin 3 → ℝ} (hv : ∑ j : Fin 3, v j = 1) :
    sChart (chartProj v) = v := by
  rw [Fin.sum_univ_three] at hv; (ext j; fin_cases j <;> simp); linarith
private theorem chart_mem_ri {p : ℝ × ℝ} (hp : p ∈ chartDom) :
    sChart p ∈ simplexRelInterior (Fin 3) := by
  obtain ⟨hp1, hp2, hsum⟩ := hp
  refine mem_simplexRelInterior_iff_pos_and_sum.mpr ⟨fun j ↦ ?_, by rw [Fin.sum_univ_three]; simp⟩
  fin_cases j <;> simp <;> linarith
private theorem proj_mem_chartDom {v : Fin 3 → ℝ} (hv : v ∈ simplexRelInterior (Fin 3)) :
    chartProj v ∈ chartDom := by
  have hsum : v 0 + v 1 + v 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_eq_one_of_mem_simplex hv.1
  exact ⟨hv.2 0, hv.2 1, by simp; linarith [hv.2 2]⟩
private theorem contDiff_chart {n : ℕ∞ω} : ContDiff ℝ n sChart :=
  contDiff_const.add
    ((simplexTangent (Fin 3)).subtypeL.comp chartEquiv.toContinuousLinearMap).contDiff
private theorem hasFDerivAt_chart (p : ℝ × ℝ) :
    HasFDerivAt sChart ((simplexTangent (Fin 3)).subtypeL.comp
      chartEquiv.toContinuousLinearMap) p := by
  let L := (simplexTangent (Fin 3)).subtypeL.comp chartEquiv.toContinuousLinearMap
  exact ((hasFDerivAt_const (fun j : Fin 3 ↦ if j = 2 then (1 : ℝ) else 0) p).add
    L.hasFDerivAt).congr_fderiv (zero_add L)
private noncomputable def pottsImplicitMap (θ : ℝ) (i : Fin 3) (u : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  chartProj (pottsParamHomRecursion θ u.1 i (sChart u.2)) - u.2
/-- Smooth (`ContDiffAt ℝ ⊤`) fixed-point branch of `pottsParamHomRecursion` near `m = 1`. -/
theorem exists_pottsParamFixedPointBranch {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    ∃ I : Set ℝ, ∃ branch : ℝ → Fin 3 → ℝ, IsOpen I ∧ (1 : ℝ) ∈ I ∧ I ⊆ Set.Ioi 0 ∧
      branch 1 = pottsFixedPlus θ i ∧ ∀ m ∈ I, ContDiffAt ℝ ⊤ branch m ∧
        branch m ∈ pottsDominantChamber i ∧ pottsParamHomRecursion θ m i (branch m) = branch m := by
  have hθ0 : 0 < θ := by linarith [three_lt_one_add_two_mul_sqrt_two.1]
  have htop : (⊤ : ℕ∞ω) ≠ 0 := by simp
  have hl_ri := pottsFixedPlus_mem_simplexRelInterior hθ i; set p₀ := chartProj (pottsFixedPlus θ i)
  have hchart_p₀ : sChart p₀ = pottsFixedPlus θ i :=
    chart_proj_eq (sum_eq_one_of_mem_simplex hl_ri.1)
  have hcdf_param : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun u : ℝ × (ℝ × ℝ) ↦ pottsParamHomRecursion θ u.1 i (sChart u.2)) (1, p₀) := by
    rw [contDiffAt_pi]; intro k
    have htr : ∀ a : Fin 3, ContDiff ℝ (⊤ : ℕ∞ω)
        (fun u : ℝ × (ℝ × ℝ) ↦ transferLinear (pottsTransfer θ) (sChart u.2) a) := fun a ↦
      (funext fun u ↦ (transferCoordCLM_apply (pottsTransfer θ) a _).symm) ▸
        (transferCoordCLM (pottsTransfer θ) a).contDiff.comp (contDiff_chart.comp contDiff_snd)
    have hterm : ∀ a : Fin 3, ContDiff ℝ (⊤ : ℕ∞ω) (fun u : ℝ × (ℝ × ℝ) ↦ u.1 ^
        (if a = i then (0 : ℕ) else 1) * (transferLinear (pottsTransfer θ) (sChart u.2) a) ^
          2) := fun a ↦ (contDiff_fst.pow _).mul ((htr a).pow 2)
    refine (hterm k).contDiffAt.div (ContDiff.sum fun a _ ↦ hterm a).contDiffAt ?_
    simp only [one_pow, one_mul, hchart_p₀]
    exact (sum_transferLinear_pow_pos (pottsTransfer_pos hθ0) 2 hl_ri.1).ne'
  have hcdf : ContDiffAt ℝ (⊤ : ℕ∞ω) (pottsImplicitMap θ i) (1, p₀) :=
    (chartProj.contDiff.contDiffAt.comp (1, p₀) hcdf_param).sub contDiffAt_snd
  have hval0 : pottsImplicitMap θ i (1, p₀) = 0 := by
    rw [pottsImplicitMap, hchart_p₀, pottsParamHomRecursion_one, homRecursion_pottsFixedPlus hθ i,
      sub_self]
  have hfderiv_inr : fderiv ℝ (pottsImplicitMap θ i) (1, p₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = chartEquiv.symm.toContinuousLinearMap ∘L
        ((homRecursionDiff (pottsTransfer θ) 2 (pottsFixedPlus θ i) -
          ContinuousLinearMap.id ℝ (simplexTangent (Fin 3))) ∘L
          chartEquiv.toContinuousLinearMap) := by
    have hlhs : HasFDerivAt (fun p : ℝ × ℝ ↦ pottsImplicitMap θ i (1, p))
        (fderiv ℝ (pottsImplicitMap θ i) (1, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p₀ :=
      (hcdf.differentiableAt htop).hasFDerivAt.comp p₀
        ((hasFDerivAt_const (1 : ℝ) p₀).prodMk (hasFDerivAt_id p₀))
    have hf_diff : DifferentiableAt ℝ (homRecursion (pottsTransfer θ) 2) (sChart p₀) :=
      hchart_p₀ ▸ differentiableAt_homRecursion_pottsTransfer hθ0 hl_ri.1
    have hrhs : HasFDerivAt (fun p : ℝ × ℝ ↦
          chartProj (homRecursion (pottsTransfer θ) 2 (sChart p)) - p)
        ((chartProj.comp ((fderiv ℝ (homRecursion (pottsTransfer θ) 2) (sChart p₀)).comp
          ((simplexTangent (Fin 3)).subtypeL.comp chartEquiv.toContinuousLinearMap))) -
          ContinuousLinearMap.id ℝ (ℝ × ℝ)) p₀ := (chartProj.hasFDerivAt.comp p₀
      (hf_diff.hasFDerivAt.comp p₀ (hasFDerivAt_chart p₀))).sub (hasFDerivAt_id p₀)
    have hfun_eq : (fun p : ℝ × ℝ ↦ pottsImplicitMap θ i (1, p)) = fun p : ℝ × ℝ ↦
        chartProj (homRecursion (pottsTransfer θ) 2 (sChart p)) - p :=
      funext fun p ↦ by simp [pottsImplicitMap]
    rw [← hfun_eq] at hrhs; rw [hlhs.unique hrhs, hchart_p₀]
    refine ContinuousLinearMap.ext fun q ↦ ?_
    change chartProj ((homRecursionDiff (pottsTransfer θ) 2 (pottsFixedPlus θ i)
        (chartEquiv q)).1) - q = chartEquiv.symm
      (homRecursionDiff (pottsTransfer θ) 2 (pottsFixedPlus θ i) (chartEquiv q) - chartEquiv q)
    rw [map_sub, chartEquiv.symm_apply_apply, chartEquiv_symm_apply]; rfl
  have hinv : (fderiv ℝ (pottsImplicitMap θ i) (1, p₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hfderiv_inr, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv]
    exact isInvertible_sub_id_of_pottsTangent_eig i _ (fderiv_homRecursion_pottsFixedPlus_swap hθ i)
      (fderiv_homRecursion_pottsFixedPlus_contrast hθ i)
      (pottsEig1_pottsUPlus_mem_Ioo hθ).2.ne (pottsEig2_pottsUPlus_mem_Ioo hθ).2.ne
  let hatL := hcdf.implicitFunction htop hinv; let branch := fun m ↦ sChart (hatL m)
  have hhat1 : hatL 1 = p₀ := hcdf.implicitFunction_apply_self htop hinv
  have hbr1 : branch 1 = pottsFixedPlus θ i := by simp [branch, hhat1, hchart_p₀]
  have hhat_cd1 : ContDiffAt ℝ (⊤ : ℕ∞ω) hatL 1 := hcdf.contDiffAt_implicitFunction htop hinv
  have hbr_cd1 : ContDiffAt ℝ (⊤ : ℕ∞ω) branch 1 := contDiff_chart.contDiffAt.comp 1 hhat_cd1
  have hev_all := (eventually_gt_nhds zero_lt_one).and ((hbr_cd1.eventually (by simp)).and
    ((hhat_cd1.continuousAt.eventually
        (isOpen_chartDom.mem_nhds (hhat1.symm ▸ proj_mem_chartDom hl_ri))).and
      ((hbr_cd1.continuousAt.eventually ((isOpen_pottsDominantCone i).mem_nhds
          (hbr1.symm ▸ (pottsFixedPlus_mem_pottsDominantChamber hθ i).2))).and
        (by simpa [hval0] using hcdf.eventually_apply_implicitFunction htop hinv))))
  obtain ⟨I, hI_sub, hI_open, h1_mem⟩ := mem_nhds_iff.mp hev_all
  refine ⟨I, branch, hI_open, h1_mem, fun m hm ↦ (hI_sub hm).1, hbr1, fun m hm ↦ ?_⟩
  obtain ⟨hm_pos, hm_cd, hm_dom, hm_cone, hm_imp⟩ := hI_sub hm
  have hbr_ri := chart_mem_ri hm_dom
  refine ⟨hm_cd, ⟨hbr_ri.1, hm_cone⟩, ?_⟩
  rw [← chart_proj_eq (sum_eq_one_of_mem_simplex
    (pottsParamHomRecursion_mem_simplexRelInterior hθ0 hm_pos i hbr_ri.1).1), sub_eq_zero.mp hm_imp]
private theorem contDiff_pottsM : ContDiff ℝ (⊤ : ℕ∞ω) pottsM := by
  have hexp : ContDiff ℝ (⊤ : ℕ∞ω) (fun t : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * t)) :=
    (contDiff_const.mul contDiff_id).exp
  exact (contDiff_const.sub hexp).div (contDiff_const.add (contDiff_const.mul hexp))
    fun _ ↦ by positivity
/-- Long-time convergence `pottsTimeEvolvedLim θ t i → pottsFixedPlus θ i` and `C^ω` smoothness. -/
theorem tendsto_pottsTimeEvolvedLim_atTop {θ : ℝ} (hθ : 4 < θ) (i : Fin 3) :
    Tendsto (fun t ↦ pottsTimeEvolvedLim θ t i) atTop (𝓝 (pottsFixedPlus θ i)) ∧
      ∃ t₀ > 0, ∀ t ≥ t₀, ContDiffAt ℝ ⊤ (fun s ↦ pottsTimeEvolvedLim θ s i) t := by
  obtain ⟨I, branch, hI_open, h1_mem, _, hbr1, hI_spec⟩ :=
    exists_pottsParamFixedPointBranch (three_lt_one_add_two_mul_sqrt_two.2.trans hθ) i
  let W : Set ℝ := {s : ℝ | 0 < s ∧ pottsM s ∈ I}
  have hW_open : IsOpen W := (isOpen_lt continuous_const continuous_id).inter
    (hI_open.preimage contDiff_pottsM.continuous)
  have hevW : ∀ᶠ t in atTop, t ∈ W := (eventually_gt_atTop 0).and
    (tendsto_pottsM_atTop.eventually (hI_open.mem_nhds h1_mem))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hevW
  have heq_on_W : ∀ s ∈ W, pottsTimeEvolvedLim θ s i = branch (pottsM s) := fun s ⟨hs_pos, hsI⟩ ↦ by
    obtain ⟨_, hdom, hfp_param⟩ := hI_spec (pottsM s) hsI
    refine (eq_pottsTimeEvolvedLim_of_mem_pottsDominantChamber hs_pos hθ hdom ?_).symm
    rw [← pottsParamHomRecursion_pottsM (by linarith) s i hdom.1, hfp_param]
  have htend_comp : Tendsto (fun t ↦ branch (pottsM t)) atTop (𝓝 (pottsFixedPlus θ i)) :=
    hbr1 ▸ (hI_spec 1 h1_mem).1.continuousAt.tendsto.comp tendsto_pottsM_atTop
  refine ⟨htend_comp.congr' (hevW.mono fun s hs ↦ (heq_on_W s hs).symm),
    max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have htW : t ∈ W := hT₀ t ((le_max_left _ _).trans ht)
  exact ((hI_spec (pottsM t) htW.2).1.comp t contDiff_pottsM.contDiffAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW_open.mem_nhds htW, heq_on_W⟩)
/-- Smooth long-time continuation of `pottsFixedPlus θ i` for `4 < θ`: as `t → ∞`,
`pottsTimeEvolvedLim θ t i` converges to `pottsFixedPlus θ i`, and for every `r` in
`Set.Ioo 0 (pottsTrappingRadius θ i)` there exists `t₂ ≥ 0` above which `pottsTimeEvolvedLim θ t i`
lies in the `r`-ball around `pottsFixedPlus θ i`, is `C^∞` in `t`, is the unique fixed point of
`timeDepHomRecursion (pottsTransfer θ) 2 t i` in `pottsDominantChamber i`, and the `r`-ball is
forward-invariant under `timeDepInhomRecursion (pottsTransfer θ) (d := 2) t k`. -/
theorem exists_pottsTimeEvolvedLim_continuation {θ : ℝ} (hθ : 4 < θ) (i : Fin 3) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (pottsTrappingRadius θ i)) :
    Tendsto (fun t ↦ pottsTimeEvolvedLim θ t i) atTop (𝓝 (pottsFixedPlus θ i)) ∧
      ∃ t₂ : ℝ, 0 ≤ t₂ ∧ ∀ t ≥ t₂,
        pottsTimeEvolvedLim θ t i ∈ adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r ∧
        timeDepHomRecursion (pottsTransfer θ) 2 t i (pottsTimeEvolvedLim θ t i) =
          pottsTimeEvolvedLim θ t i ∧ ContDiffAt ℝ ⊤ (fun s ↦ pottsTimeEvolvedLim θ s i) t ∧
        (∀ p ∈ pottsDominantChamber i,
          timeDepHomRecursion (pottsTransfer θ) 2 t i p = p → p = pottsTimeEvolvedLim θ t i) ∧
        ∀ k : Fin 3, ∀ v : Fin 2 → Fin 3 → ℝ,
          (∀ m, v m ∈ adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r) →
            timeDepInhomRecursion (pottsTransfer θ) (d := 2) t k v ∈
              adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r := by
  obtain ⟨htend, t₀, ht₀_pos, hcd⟩ := tendsto_pottsTimeEvolvedLim_atTop hθ i
  obtain ⟨t₁, _, htrap⟩ :=
    pottsTrappingRadius_spec (three_lt_one_add_two_mul_sqrt_two.2.trans hθ) i hr
  have hcenter_mem : pottsFixedPlus θ i ∈ {x : Fin 3 → ℝ |
      adaptedNorm (pottsTransfer θ) (pottsFixedPlus θ i) (x - pottsFixedPlus θ i) < r} := by
    simpa using hr.1
  obtain ⟨t_ball, ht_ball⟩ := eventually_atTop.mp (htend.eventually
    ((isOpen_adaptedNorm_ball (pottsTransfer θ) (pottsFixedPlus θ i) r).mem_nhds hcenter_mem))
  have ht₀_le : t₀ ≤ max (max t₀ t₁) t_ball := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨htend, max (max t₀ t₁) t_ball, ht₀_pos.le.trans ht₀_le, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₀_pos.trans_le (ht₀_le.trans ht)
  refine ⟨⟨(pottsTimeEvolvedLim_mem_pottsDominantChamber ht_pos hθ i).1,
      ht_ball t ((le_max_right _ _).trans ht)⟩,
    timeDepHomRecursion_pottsTimeEvolvedLim ht_pos hθ i, hcd t (ht₀_le.trans ht),
    fun p hp hfp ↦ eq_pottsTimeEvolvedLim_of_mem_pottsDominantChamber ht_pos hθ hp hfp,
    htrap t (((le_max_right _ _).trans (le_max_left _ _)).trans ht)⟩

/-! ### 4. Reference Root Weights and Uniform Root-Marginal Separation (Proposition 2) -/

/-- Dominant reference root weight numerator `A(θ) = (2 + θ x_+)^3`. -/
noncomputable def pottsRefWeightA (θ : ℝ) : ℝ := (2 + θ * pottsXPlus θ) ^ 3
theorem pottsRefWeightA_def (θ : ℝ) : pottsRefWeightA θ = (2 + θ * pottsXPlus θ) ^ 3 := rfl
/-- Subdominant reference root weight numerator `B(θ) = (θ + x_+ + 1)^3`. -/
noncomputable def pottsRefWeightB (θ : ℝ) : ℝ := (θ + pottsXPlus θ + 1) ^ 3
theorem pottsRefWeightB_def (θ : ℝ) : pottsRefWeightB θ = (θ + pottsXPlus θ + 1) ^ 3 := rfl
/-- Reference relative `H_2`-weight separation `δ(θ) = (A(θ) - B(θ)) / (A(θ) + 2 B(θ))`. -/
noncomputable def pottsRefWeightGap (θ : ℝ) : ℝ :=
  (pottsRefWeightA θ - pottsRefWeightB θ) / (pottsRefWeightA θ + 2 * pottsRefWeightB θ)
theorem pottsRefWeightGap_def (θ : ℝ) : pottsRefWeightGap θ =
    (pottsRefWeightA θ - pottsRefWeightB θ) / (pottsRefWeightA θ + 2 * pottsRefWeightB θ) := rfl
/-- Strict inequality `0 < pottsRefWeightB θ < pottsRefWeightA θ` for `θ > 1 + 2 √2`. -/
theorem pottsRefWeightB_lt_pottsRefWeightA {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    0 < pottsRefWeightB θ ∧ pottsRefWeightB θ < pottsRefWeightA θ := by
  have hθ3 := three_lt_one_add_two_mul_sqrt_two.1.trans hθ; have hx := two_lt_pottsXPlus hθ
  have hb_base : 0 < θ + pottsXPlus θ + 1 := by linarith
  have hbase_lt : θ + pottsXPlus θ + 1 < 2 + θ * pottsXPlus θ := by
    nlinarith [mul_pos (show 0 < θ - 1 by linarith) (show 0 < pottsXPlus θ - 1 by linarith)]
  exact ⟨pow_pos hb_base 3, pow_lt_pow_left₀ hbase_lt hb_base.le (by decide)⟩
/-- Strict positivity `0 < pottsRefWeightGap θ` for `θ > 1 + 2 √2`. -/
theorem pottsRefWeightGap_pos {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) : 0 < pottsRefWeightGap θ := by
  obtain ⟨hb0, hba⟩ := pottsRefWeightB_lt_pottsRefWeightA hθ
  exact div_pos (by linarith) (by linarith)
private theorem transferLinear_pottsFixedPlus_apply {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i a : Fin 3) : transferLinear (pottsTransfer θ) (pottsFixedPlus θ i) a =
      (if i = a then 2 + θ * pottsXPlus θ else θ + pottsXPlus θ + 1) / (pottsXPlus θ + 2) := by
  have hden : pottsXPlus θ + 2 ≠ 0 := by linarith [two_lt_pottsXPlus hθ]
  rw [transferLinear_pottsTransfer_of_mem_simplex θ (pottsFixedPlus_mem_simplex hθ i) a]
  by_cases hia : i = a
  · subst hia; simp only [pottsFixedPlus_self, ↓reduceIte]; field_simp [hden]; ring
  · simp only [pottsFixedPlus_of_ne θ hia, hia, ↓reduceIte]; field_simp [hden]; ring
private theorem relativeRootWeight_pottsFixedPlus_apply {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i k : Fin 3) : relativeRootWeight (pottsTransfer θ) (fun _ : Fin 3 ↦ pottsFixedPlus θ i) k =
      (if i = k then pottsRefWeightA θ else pottsRefWeightB θ) /
        (pottsRefWeightA θ + 2 * pottsRefWeightB θ) := by
  obtain ⟨hb0, hba⟩ := pottsRefWeightB_lt_pottsRefWeightA hθ; have hx := two_lt_pottsXPlus hθ
  have hd : (pottsXPlus θ + 2) ^ 3 ≠ 0 := by positivity
  have hAB : pottsRefWeightA θ + 2 * pottsRefWeightB θ ≠ 0 := by linarith
  rw [relativeRootWeight_apply, rootPartition_def]
  simp_rw [rootWeight_const, transferLinear_pottsFixedPlus_apply hθ i]
  fin_cases i <;> fin_cases k <;> rw [Fin.sum_univ_three] <;>
    simp only [pottsRefWeightA, pottsRefWeightB, ↓reduceIte] <;>
    norm_num [div_pow] <;> field_simp [hd, hAB] <;> ring
/-- Exact evaluation `W_2(l_+^{(2)}, l_+^{(2)}, l_+^{(2)}) = A(θ) / (A(θ) + 2 B(θ))`. -/
theorem relativeRootWeight_pottsFixedPlus_one {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    relativeRootWeight (pottsTransfer θ) (fun _ : Fin 3 ↦ pottsFixedPlus θ 1) 1 =
      pottsRefWeightA θ / (pottsRefWeightA θ + 2 * pottsRefWeightB θ) := by
  simpa using relativeRootWeight_pottsFixedPlus_apply hθ 1 1
/-- Exact evaluation `W_2(l_+^{(3)}, l_+^{(3)}, l_+^{(3)}) = B(θ) / (A(θ) + 2 B(θ))`. -/
theorem relativeRootWeight_pottsFixedPlus_two {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    relativeRootWeight (pottsTransfer θ) (fun _ : Fin 3 ↦ pottsFixedPlus θ 2) 1 =
      pottsRefWeightB θ / (pottsRefWeightA θ + 2 * pottsRefWeightB θ) := by
  simpa using relativeRootWeight_pottsFixedPlus_apply hθ 2 1
/-- Global `ℓ¹` Lipschitz estimate `|W_k(l₁) - W_k(l₂)| ≤ 2 θ^3 ∑ m, ‖l₁ m - l₂ m‖₁`. -/
theorem abs_relativeRootWeight_pottsTransfer_sub_le {θ : ℝ} (hθ : 1 ≤ θ)
    {l₁ l₂ : Fin 3 → Fin 3 → ℝ} (hl₁ : ∀ m, l₁ m ∈ simplex (Fin 3))
    (hl₂ : ∀ m, l₂ m ∈ simplex (Fin 3)) (k : Fin 3) :
    |relativeRootWeight (pottsTransfer θ) l₁ k - relativeRootWeight (pottsTransfer θ) l₂ k| ≤
      2 * θ ^ 3 * ∑ m : Fin 3, l1Norm (l₁ m - l₂ m) := by
  have h := abs_relativeRootWeight_sub_le (pottsTransfer_pos (zero_lt_one.trans_le hθ)) hl₁ hl₂ k
  rwa [maxTransfer_pottsTransfer hθ, minTransfer_pottsTransfer hθ, div_one] at h
/-- Image set of root-marginal differences `|R_{t,2}(l₁) - R_{t,2}(l₂)|` over `U₂^3 × U₃^3`. -/
noncomputable def pottsRootMarginalDiffSet (θ t : ℝ) (U₂ U₃ : Set (Fin 3 → ℝ)) : Set ℝ :=
  (fun p : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
    |rootMarginal (pottsTransfer θ) t 1 p.1 - rootMarginal (pottsTransfer θ) t 1 p.2|) ''
      ({l : Fin 3 → Fin 3 → ℝ | ∀ m, l m ∈ U₂} ×ˢ {l : Fin 3 → Fin 3 → ℝ | ∀ m, l m ∈ U₃})
theorem pottsRootMarginalDiffSet_def (θ t : ℝ) (U₂ U₃ : Set (Fin 3 → ℝ)) :
    pottsRootMarginalDiffSet θ t U₂ U₃ = (fun p : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        |rootMarginal (pottsTransfer θ) t 1 p.1 - rootMarginal (pottsTransfer θ) t 1 p.2|) ''
      ({l : Fin 3 → Fin 3 → ℝ | ∀ m, l m ∈ U₂} ×ˢ {l : Fin 3 → Fin 3 → ℝ | ∀ m, l m ∈ U₃}) := rfl
/-- Long-time basin deformation, open trapping balls, and uniform exponential root-marginal
separation for the three-state ferromagnetic Potts model with `4 < θ` starting from
`l = pottsFixedMinus θ 0` or `l = pottsFreeFixed`: there exist `tB > 0`, radii `r₂, r₃ > 0`, and
`C > 0` such that the adapted balls `U₂`, `U₃` around `pottsFixedPlus θ 1` and `pottsFixedPlus θ 2`
are open in `simplex (Fin 3)` and, for all `t ≥ tB`, trap `pottsTimeEvolvedLim θ t 1` and
`pottsTimeEvolvedLim θ t 2` under all `timeDepInhomRecursion` branches while separating
`rootMarginal (pottsTransfer θ) t 1` by at least `C * exp(-(3 / 2) * t)` across `U₂^3 × U₃^3`. -/
theorem exists_pottsTotalBadnessTrapping {θ : ℝ} (hθ : 4 < θ) {l : Fin 3 → ℝ}
    (hl : l = pottsFixedMinus θ 0 ∨ l = pottsFreeFixed) :
    ∃ tB > 0, ∃ r₂ > 0, ∃ r₃ > 0, ∃ C > 0,
      let U₂ := adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ 1) r₂
      let U₃ := adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ 2) r₃
      U₂ ⊆ simplex (Fin 3) ∧ U₃ ⊆ simplex (Fin 3) ∧ pottsFixedPlus θ 1 ∈ U₂ ∧
      pottsFixedPlus θ 2 ∈ U₃ ∧ IsOpen ((Subtype.val : simplex (Fin 3) → (Fin 3 → ℝ)) ⁻¹' U₂) ∧
      IsOpen ((Subtype.val : simplex (Fin 3) → (Fin 3 → ℝ)) ⁻¹' U₃) ∧ ∀ t ≥ tB,
        (∀ i : Fin 3, i = 1 ∨ i = 2 →
          Tendsto (fun n ↦ (timeDepHomRecursion (pottsTransfer θ) 2 t i)^[n] l) atTop
            (𝓝 (pottsTimeEvolvedLim θ t i)) ∧
          timeDepHomRecursion (pottsTransfer θ) 2 t i (pottsTimeEvolvedLim θ t i) =
            pottsTimeEvolvedLim θ t i) ∧
        (pottsTimeEvolvedLim θ t 1 ∈ U₂ ∧ pottsTimeEvolvedLim θ t 2 ∈ U₃ ∧ ∀ j : Fin 3,
          (∀ v : Fin 2 → Fin 3 → ℝ, (∀ m, v m ∈ U₂) →
            timeDepInhomRecursion (pottsTransfer θ) (d := 2) t j v ∈ U₂) ∧
          (∀ v : Fin 2 → Fin 3 → ℝ, (∀ m, v m ∈ U₃) →
            timeDepInhomRecursion (pottsTransfer θ) (d := 2) t j v ∈ U₃)) ∧
        ((∀ l₁ l₂ : Fin 3 → Fin 3 → ℝ, (∀ m, l₁ m ∈ U₂) → (∀ m, l₂ m ∈ U₃) →
            C * Real.exp (-(3 / 2 : ℝ) * t) ≤
              |rootMarginal (pottsTransfer θ) t 1 l₁ - rootMarginal (pottsTransfer θ) t 1 l₂|) ∧
          (pottsRootMarginalDiffSet θ t U₂ U₃).Nonempty ∧
          BddBelow (pottsRootMarginalDiffSet θ t U₂ U₃) ∧
          C * Real.exp (-(3 / 2 : ℝ) * t) ≤ sInf (pottsRootMarginalDiffSet θ t U₂ U₃)) := by
  have hθ' := three_lt_one_add_two_mul_sqrt_two.2.trans hθ
  have hQpos := pottsTransfer_pos (by linarith : 0 < θ)
  have hl1_ri := pottsFixedPlus_mem_simplexRelInterior hθ' 1
  have hl2_ri := pottsFixedPlus_mem_simplexRelInterior hθ' 2
  set δ := pottsRefWeightGap θ; have hδ_pos : 0 < δ := pottsRefWeightGap_pos hθ'
  have hc₁₁_pos := adaptedL1LowerConst_pos hQpos hl1_ri
  have hc₁₂_pos := adaptedL1LowerConst_pos hQpos hl2_ri
  have hR₁_pos := pottsTrappingRadius_pos hθ' 1; have hR₂_pos := pottsTrappingRadius_pos hθ' 2
  let r₂ := min (pottsTrappingRadius θ 1 / 2) (adaptedL1LowerConst hQpos hl1_ri * δ / (192 * θ ^ 3))
  let r₃ := min (pottsTrappingRadius θ 2 / 2) (adaptedL1LowerConst hQpos hl2_ri * δ / (192 * θ ^ 3))
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hR₁_pos) (by positivity)
  have hr₃_pos : 0 < r₃ := lt_min (half_pos hR₂_pos) (by positivity)
  obtain ⟨_, t₂₁, _, hcont₁⟩ := exists_pottsTimeEvolvedLim_continuation hθ 1
    ⟨hr₂_pos, (min_le_left _ _).trans_lt (half_lt_self hR₁_pos)⟩
  obtain ⟨_, t₂₂, _, hcont₂⟩ := exists_pottsTimeEvolvedLim_continuation hθ 2
    ⟨hr₃_pos, (min_le_left _ _).trans_lt (half_lt_self hR₂_pos)⟩
  let tB : ℝ := max 1 (max t₂₁ t₂₂); have htB_pos : 0 < tB := zero_lt_one.trans_le (le_max_left _ _)
  set U₂ := adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ 1) r₂
  set U₃ := adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ 2) r₃
  obtain ⟨hmem_U₂, hopen_U₂⟩ := isOpen_subtype_preimage_adaptedSimplexBall _ hl1_ri.1 hr₂_pos
  obtain ⟨hmem_U₃, hopen_U₃⟩ := isOpen_subtype_preimage_adaptedSimplexBall _ hl2_ri.1 hr₃_pos
  refine ⟨tB, htB_pos, r₂, hr₂_pos, r₃, hr₃_pos, δ / 4, by positivity,
    fun _ hx ↦ hx.1, fun _ hx ↦ hx.1, hmem_U₂, hmem_U₃, hopen_U₂, hopen_U₃, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := htB_pos.trans_le ht
  obtain ⟨hlim₁_U₂, _, _, _, htrap₁⟩ :=
    hcont₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
  obtain ⟨hlim₂_U₃, _, _, _, htrap₂⟩ :=
    hcont₂ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have hball_W_dev : ∀ (i : Fin 3) (hl_ri : pottsFixedPlus θ i ∈ simplexRelInterior (Fin 3))
      (r : ℝ), r ≤ adaptedL1LowerConst hQpos hl_ri * δ / (192 * θ ^ 3) → ∀ lVec : Fin 3 → Fin 3 → ℝ,
      (∀ m, lVec m ∈ adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ i) r) →
        |relativeRootWeight (pottsTransfer θ) lVec 1 -
          relativeRootWeight (pottsTransfer θ) (fun _ : Fin 3 ↦ pottsFixedPlus θ i) 1| ≤ δ / 32 :=
    fun i hl_ri r hr_le lVec hlVec ↦ by
      set c := adaptedL1LowerConst hQpos hl_ri
      have hc_pos : 0 < c := adaptedL1LowerConst_pos hQpos hl_ri
      have hl1_each : ∀ m : Fin 3, l1Norm (lVec m - pottsFixedPlus θ i) ≤ r / c := fun m ↦
        (le_div_iff₀' hc_pos).mpr ((adaptedL1LowerConst_mul_l1Norm_le hQpos hl_ri
          (sub_mem_simplexTangent (hlVec m).1 hl_ri.1)).trans (hlVec m).2.le)
      have hsum_le : ∑ m : Fin 3, l1Norm (lVec m - pottsFixedPlus θ i) ≤ 3 * (r / c) :=
        (sum_le_sum fun m _ ↦ hl1_each m).trans_eq (by simp)
      have hlip := abs_relativeRootWeight_pottsTransfer_sub_le (by linarith : 1 ≤ θ)
        (fun m ↦ (hlVec m).1) (fun _ ↦ hl_ri.1) 1
      have hθ3_pos : 0 < θ ^ 3 := by positivity
      calc |relativeRootWeight (pottsTransfer θ) lVec 1 -
              relativeRootWeight (pottsTransfer θ) (fun _ : Fin 3 ↦ pottsFixedPlus θ i) 1|
          ≤ 2 * θ ^ 3 * (3 * (r / c)) :=
            hlip.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        _ = (6 * θ ^ 3 / c) * r := by ring
        _ ≤ (6 * θ ^ 3 / c) * (c * δ / (192 * θ ^ 3)) :=
            mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = δ / 32 := by field_simp [hc_pos.ne', hθ3_pos.ne']; ring
  have hsep_pt : ∀ l₁ l₂ : Fin 3 → Fin 3 → ℝ, (∀ m, l₁ m ∈ U₂) → (∀ m, l₂ m ∈ U₃) →
      (δ / 4) * Real.exp (-(3 / 2 : ℝ) * t) ≤
        |rootMarginal (pottsTransfer θ) t 1 l₁ - rootMarginal (pottsTransfer θ) t 1 l₂| := by
    intro l₁ l₂ hl₁ hl₂
    have hd₁ := hball_W_dev 1 hl1_ri r₂ (min_le_right _ _) l₁ hl₁
    have hd₂ := hball_W_dev 2 hl2_ri r₃ (min_le_right _ _) l₂ hl₂
    set w₁ := relativeRootWeight (pottsTransfer θ) (fun _ : Fin 3 ↦ pottsFixedPlus θ 1) 1
    set w₂ := relativeRootWeight (pottsTransfer θ) (fun _ : Fin 3 ↦ pottsFixedPlus θ 2) 1
    set u₁ := relativeRootWeight (pottsTransfer θ) l₁ 1
    set u₂ := relativeRootWeight (pottsTransfer θ) l₂ 1
    have href_diff : w₁ - w₂ = δ := by
      dsimp only [w₁, w₂, δ]; rw [relativeRootWeight_pottsFixedPlus_one hθ',
        relativeRootWeight_pottsFixedPlus_two hθ', ← sub_div, pottsRefWeightGap]
    have htri : |w₁ - w₂| ≤ |u₁ - w₁| + |u₁ - u₂| + |u₂ - w₂| := by
      rw [show w₁ - w₂ = (w₁ - u₁) + (u₁ - u₂) + (u₂ - w₂) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub_comm u₁ w₁ ▸ abs_add_le _ _) le_rfl)
    have hW_lower : δ / 4 ≤ |u₁ - u₂| := by linarith [le_abs_self (w₁ - w₂)]
    have hZ₁ := (rootPartition_pos hQpos fun m ↦ (hl₁ m).1).ne'
    have hZ₂ := (rootPartition_pos hQpos fun m ↦ (hl₂ m).1).ne'
    have hrate : -((Fintype.card (Fin 3) : ℝ) / ((Fintype.card (Fin 3) : ℝ) - 1)) * t =
        -(3 / 2 : ℝ) * t := by norm_num
    rw [rootMarginal_sub_rootMarginal t 1 hZ₁ hZ₂, hrate, abs_mul, abs_of_pos (Real.exp_pos _),
      mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right hW_lower (Real.exp_pos _).le
  have hne : (pottsRootMarginalDiffSet θ t U₂ U₃).Nonempty :=
    ⟨_, ⟨(fun _ ↦ pottsFixedPlus θ 1, fun _ ↦ pottsFixedPlus θ 2),
      ⟨fun _ ↦ hmem_U₂, fun _ ↦ hmem_U₃⟩, rfl⟩⟩
  exact ⟨fun i hi ↦ ⟨tendsto_iterate_timeDepHomRecursion_of_saddle_or_free ht_pos hθ hi hl,
      timeDepHomRecursion_pottsTimeEvolvedLim ht_pos hθ i⟩,
    ⟨hlim₁_U₂, hlim₂_U₃, fun j ↦ ⟨htrap₁ j, htrap₂ j⟩⟩, hsep_pt, hne,
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩,
    le_csInf hne (by rintro _ ⟨p, hp, rfl⟩; exact hsep_pt p.1 p.2 hp.1 hp.2)⟩
/-- Concrete intended-domain non-vacuity check at `θ = 5 > 4` and `pottsFixedMinus 5 0`. -/
theorem exists_pottsTotalBadnessTrapping_five :
    ∃ tB > 0, ∃ U₂ U₃ : Set (Fin 3 → ℝ), ∃ C > 0, U₂ ⊆ simplex (Fin 3) ∧ U₃ ⊆ simplex (Fin 3) ∧
      ∀ t ≥ tB, C * Real.exp (-(3 / 2 : ℝ) * t) ≤ sInf (pottsRootMarginalDiffSet 5 t U₂ U₃) := by
  obtain ⟨tB, htB, _, _, _, _, C, hC, hU₂, hU₃, _, _, _, _, hall⟩ :=
    exists_pottsTotalBadnessTrapping (θ := 5) (by norm_num) (Or.inl rfl)
  exact ⟨tB, htB, _, _, C, hC, hU₂, hU₃, fun t ht ↦ (hall t ht).2.2.2.2.2⟩
end Papers.arxiv_2608_14802
