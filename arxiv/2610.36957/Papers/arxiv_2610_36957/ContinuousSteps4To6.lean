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

public import Papers.arxiv_2610_36957.ContinuousProdSteps

import Papers.arxiv_2610_36957.ConvSubalgebra

/-!
# Continuous Characterization Steps 4–6: Dirac Action and Additivity of `u`

This module formalizes Section 3 Steps 4–6 of `Fourier_Char.tex`
(`arXiv:2610.36957v1`) for every dimension `n : ℕ` (including `n = 0`) under standard Lean axioms:

1. **Step 4 (`step4_delta_zero`)**: `u 0 = 0` and `T' (δ_0^k) = γ • δ_0^k` with `‖γ‖ = 1`.
2. **Step 5 (`step5_u_add`, `step5_u_additive`)**: convolution-shift identity for `T' (δ_{x+y}^k)`
   and additivity `u (x + y) = u x + u y`.
3. **Step 6 (`step6_delta_x`)**: vanishing of all higher-order derivatives `D^α δ_{u x}^k` (`α ≠ 0`)
   by order escalation and constancy of the unit scalar `γ` via `distTripleConv_integral_vec_eq`,
   yielding `T' (δ_x^k) = γ • δ_{u x}^k` for all `x : EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_2610_36957.step4_delta_zero`: Step 4 determination of `T' (δ_0^k)`.
* `Papers.arxiv_2610_36957.step5_u_add`,
  `Papers.arxiv_2610_36957.step5_u_additive`: Step 5 formula and additivity of `u`.
* `Papers.arxiv_2610_36957.step6_delta_x`: Step 6 reduction `T' (δ_x^k) = γ • δ_{u x}^k`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 3 Steps 4–6 (`L702-880`).

## Formalization Notes

* In Step 4 (`L765`), `T' (δ_0^k) = γ • δ_0^k` holds with `‖γ‖ = 1` (not necessarily `±1`, as
  witnessed by `erratum_L765_smul_I_witness`), and `u 0 = 0` is proved via double-shift
  evaluation without the cancellation issue at `L756` (witnessed by `erratum_L756_shift_witness`).
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

section Steps4To6

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inner_integral_left (v : H) {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : Integrable f) :
    inner ℂ (∫ x, f x) v = ∫ x, inner ℂ (f x) v := by
  simpa only [bilinInnerRev_apply] using ((bilinInnerRev H v).integral_comp_comm hf).symm

private theorem eq_conv_asso_2_shift (e : HilbertBasis ℕ ℂ H) (y w : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ψ₁ f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (deltaCoord e y k)
        (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e w k) ψ₁ f₁) f₂ =
      embedSchwartz (scalarVecConv (hilbertConv
        (reflectCLM _ H (deltaZeroConvDeriv e 0 (y + w) k (reflectCLM _ H ψ₁))) f₁) f₂) := by
  rw [convSubalgebraElem_deltaCoord_eq, distTripleConv_deltaCoord_eq]
  congr 2; ext z
  rw [shiftedConjProj_apply, scalarVecConv_apply, hilbertConv_apply,
    inner_integral_left (e k) (by
      have hnorm : Integrable (fun s ↦ ‖shiftedConjProj e w k ψ₁ s‖ *
          SchwartzMap.seminorm ℂ 0 0 f₁) :=
        (shiftedConjProj e w k ψ₁).integrable.norm.mul_const _
      exact hnorm.mono'
        (((shiftedConjProj e w k ψ₁).continuous.smul (f₁.continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f₁ _)
            (norm_nonneg _)))]
  simp only [shiftedConjProj_apply, inner_smul_left, inner_conj_symm, reflectCLM_apply,
    deltaZeroConvDeriv_apply, Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_smul,
    schwartzMultiDeriv_zero, ContinuousLinearMap.id_apply, inner_smul_right]
  conv_rhs => rw [← MeasureTheory.integral_add_right_eq_self _ y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [show -((y + w) + -(s + y)) = s - w by abel, show z - (s + y) = z - y - s by abel]

private theorem eq_conv_asso_3_shift (e : HilbertBasis ℕ ℂ H) (α : Fin n → ℕ)
    (y w : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ψ₁ f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (distMultiDeriv α (deltaCoord e y k))
        (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e w k) ψ₁ f₁) f₂ =
      embedSchwartz (scalarVecConv (hilbertConv
        (reflectCLM _ H (deltaZeroConvDeriv e α (y + w) k (reflectCLM _ H ψ₁))) f₁) f₂) := by
  rw [← distMultiDeriv_distTripleConv_eq, eq_conv_asso_2_shift, distMultiDeriv_embedSchwartz,
    schwartzMultiDeriv_scalarVecConv_left]
  congr 2
  rw [schwartzMultiDeriv_hilbertConv_left, schwartzMultiDeriv_reflectCLM, ← map_smul]
  congr 2
  have h1 : deltaZeroConvDeriv e α (y + w) k (reflectCLM _ H ψ₁) =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) •
        schwartzMultiDeriv α (deltaZeroConvDeriv e 0 (y + w) k (reflectCLM _ H ψ₁)) := by
    simp only [deltaZeroConvDeriv_def, shiftLeftSchwartz_def, Pi.zero_apply,
      Finset.sum_const_zero, pow_zero, one_smul, schwartzMultiDeriv_zero,
      ContinuousLinearMap.id_apply, schwartzMultiDeriv_tensorVec,
      SchwartzMap.multiIndexDeriv_compSubConstCLM, schwartzMultiDeriv_innerProj]
  exact h1.symm

omit [CompleteSpace H] in
private theorem distTripleConv_zero_left (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (0 : SchwartzDual n H) g h = 0 := by
  ext φ; simp

omit [CompleteSpace H] in
private theorem distTripleConv_zero_middle (Λ : SchwartzDual n H)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Λ 0 h = 0 := by
  ext φ
  rw [distTripleConv_apply, map_zero, ← scalarVecConvRightCLM_apply, map_zero, map_zero,
    zero_apply]

private theorem distTripleConv_shifted_conv_sum (e : HilbertBasis ℕ ℂ H)
    (za zb : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (s₁ s₂ : Finset (Fin n → ℕ)) (ca cb : (Fin n → ℕ) → ℂ)
    (ψ₁ f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (∑ α ∈ s₁, ca α • distMultiDeriv α (deltaCoord e za k))
        (∑ β ∈ s₂, starRingEnd ℂ (cb β) •
          schwartzMultiDeriv β (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e zb k)
            ψ₁ f₁)) f₂ =
      ∑ α ∈ s₁, ∑ β ∈ s₂, (ca α * starRingEnd ℂ (cb β)) •
        embedSchwartz (scalarVecConv (hilbertConv
          (reflectCLM _ H (deltaZeroConvDeriv e (α + β) (za + zb) k (reflectCLM _ H ψ₁))) f₁)
          f₂) := by
  induction s₁ using Finset.induction_on with
  | empty => ext φ; simp
  | insert α s hα ih =>
    rw [Finset.sum_insert hα, Finset.sum_insert hα, distTripleConv_add_left,
      distTripleConv_smul_left, ih]
    congr 1
    clear ih
    induction s₂ using Finset.induction_on with
    | empty => ext φ; simp [distTripleConv_zero_middle]
    | insert β t hβ iht =>
      rw [Finset.sum_insert hβ, Finset.sum_insert hβ, distTripleConv_add_middle,
        distTripleConv_smul_middle, smul_add, iht, smul_smul]
      congr 1
      rw [distTripleConv_schwartzMultiDeriv_middle, ← distMultiDeriv_add, add_comm β α,
        eq_conv_asso_3_shift]

private theorem distTripleConv_embedSchwartz_double_sum
    (s₁ s₂ : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → (Fin n → ℕ) → ℂ)
    (g : (Fin n → ℕ) → (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), H))
    (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (embedSchwartz (∑ α ∈ s₁, ∑ β ∈ s₂, c α β • g α β)) f₁ f₂ =
      ∑ α ∈ s₁, ∑ β ∈ s₂, starRingEnd ℂ (c α β) •
        embedSchwartz (scalarVecConv (hilbertConv (g α β) f₁) f₂) := by
  induction s₁ using Finset.induction_on with
  | empty => ext φ; simp
  | insert α s hα ih =>
    rw [Finset.sum_insert hα, Finset.sum_insert hα, embedSchwartz_add, distTripleConv_add_left, ih]
    congr 1
    clear ih
    induction s₂ using Finset.induction_on with
    | empty => ext φ; simp
    | insert β t hβ iht =>
      rw [Finset.sum_insert hβ, Finset.sum_insert hβ, embedSchwartz_add, embedSchwartz_smul,
        distTripleConv_add_left, distTripleConv_smul_left, iht, distTripleConv_embedSchwartz]

private theorem distTripleConv_sum_deltaCoord_left (e : HilbertBasis ℕ ℂ H)
    (zb : EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ)
    (ψ f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    ∑ β ∈ s, c β • distMultiDeriv β (distTripleConv (deltaCoord e zb k) ψ f) =
      distTripleConv (∑ β ∈ s, c β • distMultiDeriv β (deltaCoord e zb k)) ψ f := by
  classical
  induction s using Finset.induction_on with
  | empty => ext φ; simp
  | insert β s hβ ih =>
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, distTripleConv_add_left,
      distTripleConv_smul_left, distMultiDeriv_distTripleConv_eq, ih]

private theorem embedSchwartz_sum_convSubalgebraElem (e : HilbertBasis ℕ ℂ H)
    (zb : EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ)
    (ψ f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz (∑ β ∈ s, starRingEnd ℂ (c β) •
        schwartzMultiDeriv β (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e zb k) ψ f)) =
      ∑ β ∈ s, c β • distMultiDeriv β (distTripleConv (deltaCoord e zb k) ψ f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert β s hβ ih =>
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, embedSchwartz_add, embedSchwartz_smul,
      Complex.conj_conj, ih, ← distMultiDeriv_embedSchwartz, embedSchwartz_convSubalgebraElem,
      distMultiDeriv_distTripleConv_eq]

private theorem shifted_conv_formula (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    {k : ℕ} {a b : EuclideanSpace ℝ (Fin n)} {za zb : EuclideanSpace ℝ (Fin n)}
    {sa sb : Finset (Fin n → ℕ)} {ca cb : (Fin n → ℕ) → ℂ}
    (hTa : T' (deltaCoord e a k) = ∑ α ∈ sa, ca α • distMultiDeriv α (deltaCoord e za k))
    (hTb : T' (deltaCoord e b k) = ∑ β ∈ sb, cb β • distMultiDeriv β (deltaCoord e zb k))
    (ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    T (reflectCLM _ H (deltaZeroConvDeriv e 0 (a + b) k (reflectCLM _ H ψ₁))) =
      ∑ α ∈ sa, ∑ β ∈ sb, (starRingEnd ℂ (ca α) * cb β) •
        reflectCLM _ H (deltaZeroConvDeriv e (α + β) (za + zb) k (reflectCLM _ H (T ψ₁))) := by
  let η : 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    reflectCLM _ H (deltaZeroConvDeriv e 0 (a + b) k (reflectCLM _ H ψ₁))
  let rhs : 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    ∑ α ∈ sa, ∑ β ∈ sb, (starRingEnd ℂ (ca α) * cb β) •
      reflectCLM _ H (deltaZeroConvDeriv e (α + β) (za + zb) k (reflectCLM _ H (T ψ₁)))
  apply embedSchwartz_injective
  rw [distTripleConv_eq_iff]; intro F₁ F₂
  obtain ⟨f₁, rfl⟩ := hT_bij.surjective F₁
  obtain ⟨f₂, rfl⟩ := hT_bij.surjective F₂
  have hm : T (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e b k) ψ₁ f₁) =
      ∑ β ∈ sb, starRingEnd ℂ (cb β) •
        schwartzMultiDeriv β (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e zb k)
          (T ψ₁) (T f₁)) := by
    apply embedSchwartz_injective
    rw [← hext, embedSchwartz_convSubalgebraElem, hconv, hTb,
      embedSchwartz_sum_convSubalgebraElem, distTripleConv_sum_deltaCoord_left]
  have hL : distTripleConv (embedSchwartz (T η)) (T f₁) (T f₂) =
      T' (distTripleConv (deltaCoord e a k)
        (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e b k) ψ₁ f₁) f₂) := by
    rw [← hext, ← hconv, distTripleConv_embedSchwartz]
    dsimp only [η]
    rw [← eq_conv_asso_2_shift e a b k ψ₁ f₁ f₂]
  rw [hL, hconv, hTa, hm, distTripleConv_shifted_conv_sum]
  have hR : distTripleConv (embedSchwartz rhs) (T f₁) (T f₂) =
      ∑ α ∈ sa, ∑ β ∈ sb, (ca α * starRingEnd ℂ (cb β)) •
        embedSchwartz (scalarVecConv (hilbertConv (reflectCLM _ H
          (deltaZeroConvDeriv e (α + β) (za + zb) k (reflectCLM _ H (T ψ₁)))) (T f₁))
          (T f₂)) := by
    dsimp only [rhs]
    rw [distTripleConv_embedSchwartz_double_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp [map_mul, mul_comm]
  exact hR.symm

private theorem distTripleConv_delta_sum_middle (e : HilbertBasis ℕ ℂ H)
    (α : Fin n → ℕ) (zx zy : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ)
    (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (distMultiDeriv α (deltaCoord e zx k))
        (∑ β ∈ s, c β • reflectCLM _ H (deltaZeroConvDeriv e β zy k (reflectCLM _ H ψ₁))) ψ₂ =
      distTripleConv (∑ β ∈ s, c β • distMultiDeriv (α + β) (deltaCoord e (zx + zy) k))
        ψ₁ ψ₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [distTripleConv_zero_left, distTripleConv_zero_middle]
  | insert β s' hβ ih =>
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, distTripleConv_add_middle,
      distTripleConv_smul_middle, distTripleConv_add_left, distTripleConv_smul_left, ih]
    congr 2
    rw [eq_conv_asso_4, pro_delta_derivative]

private theorem distTripleConv_delta_add_sum_middle (e : HilbertBasis ℕ ℂ H)
    (α μ : Fin n → ℕ) (zx zy : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ)
    (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (distMultiDeriv μ (deltaCoord e zx k))
        (∑ β ∈ s, c β • reflectCLM _ H
          (deltaZeroConvDeriv e (α + β) zy k (reflectCLM _ H ψ₁))) ψ₂ =
      distTripleConv (∑ β ∈ s, c β •
        distMultiDeriv (μ + (α + β)) (deltaCoord e (zx + zy) k)) ψ₁ ψ₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [distTripleConv_zero_left, distTripleConv_zero_middle]
  | insert β s' hβ ih =>
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, distTripleConv_add_middle,
      distTripleConv_smul_middle, distTripleConv_add_left, distTripleConv_smul_left, ih]
    congr 2
    rw [eq_conv_asso_4, pro_delta_derivative]

private theorem distTripleConv_delta_double_sum_middle (e : HilbertBasis ℕ ℂ H)
    (μ : Fin n → ℕ) (zTΔ za zb : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (s₂ s₃ : Finset (Fin n → ℕ)) (d : (Fin n → ℕ) → (Fin n → ℕ) → ℂ)
    (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (distMultiDeriv μ (deltaCoord e zTΔ k))
        (∑ α ∈ s₂, ∑ β ∈ s₃, d α β •
          reflectCLM _ H (deltaZeroConvDeriv e (α + β) (za + zb) k (reflectCLM _ H ψ₁))) ψ₂ =
      distTripleConv (∑ α ∈ s₂, ∑ β ∈ s₃, d α β •
        distMultiDeriv (μ + (α + β)) (deltaCoord e (zTΔ + (za + zb)) k)) ψ₁ ψ₂ := by
  classical
  induction s₂ using Finset.induction_on with
  | empty => simp [distTripleConv_zero_left, distTripleConv_zero_middle]
  | insert α sa' hα iha =>
    rw [Finset.sum_insert hα, Finset.sum_insert hα, distTripleConv_add_middle,
      distTripleConv_add_left, iha, distTripleConv_delta_add_sum_middle]

private theorem distTripleConv_triple_delta_sum (e : HilbertBasis ℕ ℂ H)
    (zTΔ za zb : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (s₁ s₂ s₃ : Finset (Fin n → ℕ))
    (c₁ c₂ c₃ : (Fin n → ℕ) → ℂ) (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (∑ μ ∈ s₁, c₁ μ • distMultiDeriv μ (deltaCoord e zTΔ k))
        (∑ α ∈ s₂, ∑ β ∈ s₃, (starRingEnd ℂ (c₂ α) * c₃ β) •
          reflectCLM _ H (deltaZeroConvDeriv e (α + β) (za + zb) k (reflectCLM _ H ψ₁))) ψ₂ =
      distTripleConv (∑ μ ∈ s₁, ∑ α ∈ s₂, ∑ β ∈ s₃,
        (c₁ μ * starRingEnd ℂ (c₂ α) * c₃ β) •
          distMultiDeriv (μ + (α + β)) (deltaCoord e (zTΔ + (za + zb)) k)) ψ₁ ψ₂ := by
  induction s₁ using Finset.induction_on with
  | empty => simp [distTripleConv_zero_left]
  | insert μ t hμ ih =>
    rw [Finset.sum_insert hμ, Finset.sum_insert hμ, distTripleConv_add_left,
      distTripleConv_add_left, distTripleConv_smul_left, ih]
    congr 1
    rw [distTripleConv_delta_double_sum_middle, ← distTripleConv_smul_left]
    refine congrArg (fun Λ ↦ distTripleConv Λ ψ₁ ψ₂) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [smul_smul, mul_assoc]

private theorem deltaSum_step_action (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    {k : ℕ} {a b : EuclideanSpace ℝ (Fin n)} {za zb : EuclideanSpace ℝ (Fin n)}
    {sa sb : Finset (Fin n → ℕ)} {ca cb : (Fin n → ℕ) → ℂ}
    (hTa : T' (deltaCoord e a k) = ∑ α ∈ sa, ca α • distMultiDeriv α (deltaCoord e za k))
    (hTb : T' (deltaCoord e b k) = ∑ β ∈ sb, cb β • distMultiDeriv β (deltaCoord e zb k))
    {Δ : SchwartzDual n H} {sΔ : Finset (Fin n → ℕ)} {cΔ : (Fin n → ℕ) → ℂ}
    {zΔ : EuclideanSpace ℝ (Fin n)}
    (hΔ : Δ = ∑ μ ∈ sΔ, cΔ μ • distMultiDeriv μ (deltaCoord e zΔ k))
    {sTΔ : Finset (Fin n → ℕ)} {cTΔ : (Fin n → ℕ) → ℂ} {zTΔ : EuclideanSpace ℝ (Fin n)}
    (hTΔ : T' Δ = ∑ μ ∈ sTΔ, cTΔ μ • distMultiDeriv μ (deltaCoord e zTΔ k))
    (hzero : a + b = 0) :
    T' Δ = ∑ μ ∈ sTΔ, ∑ α ∈ sa, ∑ β ∈ sb,
      (cTΔ μ * starRingEnd ℂ (ca α) * cb β) •
        distMultiDeriv (μ + (α + β)) (deltaCoord e (zTΔ + (za + zb)) k) := by
  rw [distTripleConv_eq_iff]; intro F₁ F₂
  obtain ⟨ψ₁, rfl⟩ := hT_bij.surjective F₁
  obtain ⟨ψ₂, rfl⟩ := hT_bij.surjective F₂
  have hη_eq :
      reflectCLM _ H (deltaZeroConvDeriv e 0 (a + b) k (reflectCLM _ H ψ₁)) =
        tensorVec (innerProj (e k) ψ₁) (e k) := by
    rw [hzero]; ext t; simp [reflectCLM_apply]
  have hL : distTripleConv (T' Δ) (T ψ₁) (T ψ₂) =
      distTripleConv (T' Δ) (T (reflectCLM _ H
        (deltaZeroConvDeriv e 0 (a + b) k (reflectCLM _ H ψ₁)))) (T ψ₂) := by
    calc distTripleConv (T' Δ) (T ψ₁) (T ψ₂)
        = T' (distTripleConv Δ ψ₁ ψ₂) := (hconv _ _ _).symm
      _ = T' (distTripleConv (∑ μ ∈ sΔ, cΔ μ • distMultiDeriv μ (deltaCoord e zΔ k)) ψ₁ ψ₂) := by
            rw [hΔ]
      _ = T' (distTripleConv (∑ μ ∈ sΔ, cΔ μ • distMultiDeriv μ (deltaCoord e zΔ k))
            (tensorVec (innerProj (e k) ψ₁) (e k)) ψ₂) := by
            rw [eq_conv_asso_step4]
      _ = T' (distTripleConv Δ (reflectCLM _ H
            (deltaZeroConvDeriv e 0 (a + b) k (reflectCLM _ H ψ₁))) ψ₂) := by
            rw [← hΔ, hη_eq]
      _ = distTripleConv (T' Δ) (T (reflectCLM _ H
            (deltaZeroConvDeriv e 0 (a + b) k (reflectCLM _ H ψ₁)))) (T ψ₂) := hconv _ _ _
  rw [hL, shifted_conv_formula e hT_bij hext hconv hTa hTb ψ₁, hTΔ]
  exact distTripleConv_triple_delta_sum e zTΔ za zb k sTΔ sa sb cTΔ ca cb (T ψ₁) (T ψ₂)

private theorem sum_double_eq_grouped {ι₁ ι₂ α : Type*} [DecidableEq α]
    {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (f : ι₁ → ι₂ → ℂ) (g : ι₁ → ι₂ → α) (v : α → M) :
    (∑ i ∈ s₁, ∑ j ∈ s₂, f i j • v (g i j)) =
      ∑ a ∈ (s₁ ×ˢ s₂).image (fun p ↦ g p.1 p.2),
        (∑ p ∈ (s₁ ×ˢ s₂).filter (fun p ↦ g p.1 p.2 = a), f p.1 p.2) • v a := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (s := s₁ ×ˢ s₂)
    (t := (s₁ ×ˢ s₂).image (fun p ↦ g p.1 p.2))
    (g := fun p ↦ g p.1 p.2) (fun _ hp ↦ Finset.mem_image_of_mem _ hp)
    (fun p ↦ f p.1 p.2 • v (g p.1 p.2))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

private noncomputable def idxWeight {n : ℕ} (K : ℕ) (α : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, α j * K ^ (j : ℕ)

private theorem idxWeight_add {n : ℕ} (K : ℕ) (α β : Fin n → ℕ) :
    idxWeight K (α + β) = idxWeight K α + idxWeight K β := by
  simp [idxWeight, add_mul, Finset.sum_add_distrib]

private theorem idxWeight_zero {n : ℕ} (K : ℕ) : idxWeight K (0 : Fin n → ℕ) = 0 := by
  simp [idxWeight]

private theorem idxWeight_pos_of_ne_zero {n : ℕ} {K : ℕ} (hK : 1 ≤ K) {α : Fin n → ℕ}
    (hα : α ≠ 0) : 0 < idxWeight K α := by
  classical
  have hex : ∃ j : Fin n, α j ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hterm : 0 < α j * K ^ (j : ℕ) :=
    mul_pos (Nat.pos_of_ne_zero hj) (pow_pos (Nat.succ_le_iff.mp hK) _)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun i : Fin n ↦ α i * K ^ (i : ℕ))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))

private theorem idxWeight_inj_of_lt {n : ℕ} {K : ℕ} (hK : 1 ≤ K)
    {α β : Fin n → ℕ} (hα : ∀ j, α j < K) (hβ : ∀ j, β j < K)
    (heq : idxWeight K α = idxWeight K β) : α = β := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ n), ∀ (a b : Fin n → ℕ),
      (∀ j, a j < K) → (∀ j, b j < K) →
      (∑ j : Fin n, (if (j : ℕ) < m then a j * K ^ (j : ℕ) else 0)) =
        (∑ j : Fin n, (if (j : ℕ) < m then b j * K ^ (j : ℕ) else 0)) →
      ∀ j : Fin n, (j : ℕ) < m → a j = b j by
    ext j
    exact h n le_rfl α β hα hβ (by simpa [idxWeight, j.isLt] using heq) j j.isLt
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm a b ha hb hsum
    have hlt_split (f : Fin n → ℕ) :
        (∑ j : Fin n, if (j : ℕ) < m + 1 then f j * K ^ (j : ℕ) else 0) =
          (∑ j : Fin n, if (j : ℕ) < m then f j * K ^ (j : ℕ) else 0) +
            f ⟨m, hm⟩ * K ^ m := by
      have hsub : ∀ j : Fin n,
          (if (j : ℕ) < m + 1 then f j * K ^ (j : ℕ) else 0) =
            (if (j : ℕ) < m then f j * K ^ (j : ℕ) else 0) +
              (if j = (⟨m, hm⟩ : Fin n) then f ⟨m, hm⟩ * K ^ m else 0) := fun j ↦ by
        by_cases hj : j = (⟨m, hm⟩ : Fin n)
        · rw [hj]; simp
        · have hne : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
          have hiff : (j : ℕ) < m + 1 ↔ (j : ℕ) < m := by omega
          simp [hj, hiff]
      simp_rw [hsub, Finset.sum_add_distrib]
      simp
    have hbound (f : Fin n → ℕ) (hf : ∀ j, f j < K) :
        (∑ j : Fin n, if (j : ℕ) < m then f j * K ^ (j : ℕ) else 0) < K ^ m := by
      have hk : ∀ l : ℕ, l ≤ n → ∀ g : Fin n → ℕ, (∀ j, g j < K) →
          (∑ j : Fin n, if (j : ℕ) < l then g j * K ^ (j : ℕ) else 0) < K ^ l := by
        intro l
        induction l with
        | zero => intro _ _ _; simp
        | succ l ihl =>
          intro hl g hg
          have hl' : l ≤ n := Nat.le_of_succ_le hl
          have hsp :
              (∑ j : Fin n, if (j : ℕ) < l + 1 then g j * K ^ (j : ℕ) else 0) =
                (∑ j : Fin n, if (j : ℕ) < l then g j * K ^ (j : ℕ) else 0) +
                  g ⟨l, hl⟩ * K ^ l := by
            have hsub : ∀ j : Fin n,
                (if (j : ℕ) < l + 1 then g j * K ^ (j : ℕ) else 0) =
                  (if (j : ℕ) < l then g j * K ^ (j : ℕ) else 0) +
                    (if j = (⟨l, hl⟩ : Fin n) then g ⟨l, hl⟩ * K ^ l else 0) := fun j ↦ by
              by_cases hj : j = (⟨l, hl⟩ : Fin n)
              · rw [hj]; simp
              · have hne : (j : ℕ) ≠ l := fun h ↦ hj (Fin.ext h)
                have hiff : (j : ℕ) < l + 1 ↔ (j : ℕ) < l := by omega
                simp [hj, hiff]
            simp_rw [hsub, Finset.sum_add_distrib]; simp
          rw [hsp]
          have h1 := ihl hl' g hg
          have h2 : g ⟨l, hl⟩ + 1 ≤ K := hg ⟨l, hl⟩
          have hpow : K ^ (l + 1) = K * K ^ l := by ring
          nlinarith [pow_pos (Nat.succ_le_iff.mp hK) l]
      exact hk m (Nat.le_of_succ_le hm) f hf
    rw [hlt_split a, hlt_split b] at hsum
    have ha_lt := hbound a ha
    have hb_lt := hbound b hb
    have hKpow_pos : 0 < K ^ m := pow_pos (Nat.succ_le_iff.mp hK) m
    have hm_eq : a ⟨m, hm⟩ = b ⟨m, hm⟩ := by
      have hq : ∀ s, s < K ^ m → ∀ q, (q * K ^ m + s) / K ^ m = q := fun s hs q ↦ by
        rw [add_comm, Nat.add_mul_div_right s q hKpow_pos, Nat.div_eq_of_lt hs, zero_add]
      have heq' : (∑ j : Fin n, if (j : ℕ) < m then a j * K ^ (j : ℕ) else 0) +
          a ⟨m, hm⟩ * K ^ m =
          (∑ j : Fin n, if (j : ℕ) < m then b j * K ^ (j : ℕ) else 0) + b ⟨m, hm⟩ * K ^ m :=
        hsum
      have hdiv := congrArg (· / K ^ m) heq'
      rw [add_comm _ (a ⟨m, hm⟩ * K ^ m), hq _ ha_lt,
        add_comm _ (b ⟨m, hm⟩ * K ^ m), hq _ hb_lt] at hdiv
      exact hdiv
    have hprev_sum : (∑ j : Fin n, if (j : ℕ) < m then a j * K ^ (j : ℕ) else 0) =
        (∑ j : Fin n, if (j : ℕ) < m then b j * K ^ (j : ℕ) else 0) := by
      rw [hm_eq] at hsum; exact Nat.add_right_cancel hsum
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjeq
    · exact ih (Nat.le_of_succ_le hm) a b ha hb hprev_sum j hjm
    · exact (congrArg a (Fin.ext hjeq)).trans (hm_eq.trans (congrArg b (Fin.ext hjeq)).symm)

private theorem exists_max_weight_unique {n : ℕ} (s : Finset (Fin n → ℕ)) (hs : s.Nonempty) :
    ∃ (K : ℕ) (α₀ : Fin n → ℕ), 1 ≤ K ∧ α₀ ∈ s ∧ (∀ α ∈ s, ∀ j : Fin n, α j < K) ∧
      ∀ α ∈ s, α ≠ α₀ → idxWeight K α < idxWeight K α₀ := by
  let B : ℕ := (s.sup (fun α ↦ Finset.univ.sup α)) + 1
  have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have hlt : ∀ α ∈ s, ∀ j : Fin n, α j < B := fun α hα j ↦
    Nat.lt_succ_of_le ((Finset.le_sup (f := α) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun α ↦ Finset.univ.sup α) hα))
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := s.exists_max_image (idxWeight B) hs
  refine ⟨B, α₀, hB, hα₀_mem, hlt, fun α hα hne ↦ ?_⟩
  refine lt_of_le_of_ne (hα₀_max α hα) fun heq ↦ hne ?_
  exact idxWeight_inj_of_lt hB (hlt α hα) (hlt α₀ hα₀_mem) heq

private theorem exists_max_weight_pair {n : ℕ} (s₁ s₂ : Finset (Fin n → ℕ))
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) :
    ∃ (K : ℕ) (α₀ β₀ : Fin n → ℕ), 1 ≤ K ∧ α₀ ∈ s₁ ∧ β₀ ∈ s₂ ∧
      (∀ α ∈ s₁, α ≠ α₀ → idxWeight K α < idxWeight K α₀) ∧
      (∀ β ∈ s₂, β ≠ β₀ → idxWeight K β < idxWeight K β₀) := by
  classical
  let B : ℕ := ((s₁ ∪ s₂).sup (fun α ↦ Finset.univ.sup α)) + 1
  have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have hlt : ∀ α ∈ s₁ ∪ s₂, ∀ j : Fin n, α j < B := fun α hα j ↦
    Nat.lt_succ_of_le ((Finset.le_sup (f := α) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun α ↦ Finset.univ.sup α) hα))
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := s₁.exists_max_image (idxWeight B) hs₁
  obtain ⟨β₀, hβ₀_mem, hβ₀_max⟩ := s₂.exists_max_image (idxWeight B) hs₂
  refine ⟨B, α₀, β₀, hB, hα₀_mem, hβ₀_mem, fun α hα hne ↦ ?_, fun β hβ hne ↦ ?_⟩
  · refine lt_of_le_of_ne (hα₀_max α hα) fun heq ↦ hne ?_
    exact idxWeight_inj_of_lt hB (hlt α (Finset.mem_union_left s₂ hα))
      (hlt α₀ (Finset.mem_union_left s₂ hα₀_mem)) heq
  · refine lt_of_le_of_ne (hβ₀_max β hβ) fun heq ↦ hne ?_
    exact idxWeight_inj_of_lt hB (hlt β (Finset.mem_union_right s₁ hβ))
      (hlt β₀ (Finset.mem_union_right s₁ hβ₀_mem)) heq

omit [CompleteSpace H] in
private theorem filter_nonzero_deltaSum_eq_and_nonempty (e : HilbertBasis ℕ ℂ H)
    {T' : SchwartzDual n H → SchwartzDual n H} (hT'_bij : Function.Bijective T')
    (h_ortho : ∀ Λ l, IsOrthoTo Λ (e l) → IsOrthoTo (T' Λ) (e l))
    {k : ℕ} {x z : EuclideanSpace ℝ (Fin n)} {s : Finset (Fin n → ℕ)}
    {c : (Fin n → ℕ) → ℂ}
    (hTx : T' (deltaCoord e x k) = ∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e z k)) :
    (s.filter (fun α ↦ c α ≠ 0)).Nonempty ∧
      T' (deltaCoord e x k) =
        ∑ α ∈ s.filter (fun α ↦ c α ≠ 0), c α • distMultiDeriv α (deltaCoord e z k) := by
  classical
  let s' := s.filter (fun α ↦ c α ≠ 0)
  have hs'_eq :
      T' (deltaCoord e x k) = ∑ α ∈ s', c α • distMultiDeriv α (deltaCoord e z k) := by
    rw [hTx, ← Finset.sum_filter_add_sum_filter_not s (fun α ↦ c α ≠ 0)]
    have h0 : ∑ α ∈ s.filter (fun α ↦ ¬c α ≠ 0),
        c α • distMultiDeriv α (deltaCoord e z k) = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        simp only [Finset.mem_filter, not_not] at hα; rw [hα.2, zero_smul]
    rw [h0, add_zero]
  have hs'_ne : s'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hs'_eq
    have hT'0 : T' 0 = 0 := t_zero_dist e h_ortho
    have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ (tensorVec (stdGaussianScalar n) (e k)))
      (hT'_bij.injective (hs'_eq.trans hT'0.symm))
    simp only [deltaCoord_apply, zero_apply, tensorVec_apply, inner_smul_right, inner_basis_self,
      mul_one] at hev
    exact stdGaussianScalar_ne_zero n x hev
  exact ⟨hs'_ne, hs'_eq⟩

/-- Step 4 (`L702-765`): `T' (δ_0^k) = γ • δ_0^k` with `‖γ‖ = 1` (not necessarily `±1`). -/
theorem step4_delta_zero (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f))
    (k : ℕ) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ T' (deltaCoord e 0 k) = γ • deltaCoord e 0 k := by
  obtain ⟨u, _, hu_sum⟩ :=
    step3_delta_eq_sum e hT_bij hT'_bij hext hprod h_ortho h_refl
  let eT := Equiv.ofBijective T hT_bij
  let eT' := Equiv.ofBijective T' hT'_bij
  have hT_inv_bij : Function.Bijective (eT.symm) := eT.symm.bijective
  have hT'_inv_bij : Function.Bijective (eT'.symm) := eT'.symm.bijective
  have h_inv_ext (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
      eT'.symm (embedSchwartz f) = embedSchwartz (eT.symm f) :=
    hT'_bij.injective (by
      calc T' (eT'.symm (embedSchwartz f))
          = eT' (eT'.symm (embedSchwartz f)) := rfl
        _ = embedSchwartz f := eT'.apply_symm_apply _
        _ = embedSchwartz (eT (eT.symm f)) := by rw [eT.apply_symm_apply]
        _ = T' (embedSchwartz (eT.symm f)) := (hext _).symm)
  have h_inv_prod (Λ g h) :
      eT'.symm (distTripleProd Λ g h) =
        distTripleProd (eT'.symm Λ) (eT.symm g) (eT.symm h) :=
    hT'_bij.injective (by
      calc T' (eT'.symm (distTripleProd Λ g h))
          = eT' (eT'.symm (distTripleProd Λ g h)) := rfl
        _ = distTripleProd Λ g h := eT'.apply_symm_apply _
        _ = distTripleProd (eT' (eT'.symm Λ)) (eT (eT.symm g)) (eT (eT.symm h)) := by
              rw [eT'.apply_symm_apply, eT.apply_symm_apply, eT.apply_symm_apply]
        _ = T' (distTripleProd (eT'.symm Λ) (eT.symm g) (eT.symm h)) := (hprod _ _ _).symm)
  have h_inv_ortho (Λ l) (hΛ : IsOrthoTo Λ (e l)) : IsOrthoTo (eT'.symm Λ) (e l) :=
    (isOrthoTo_T'_iff e hT'_bij hext hprod h_ortho (eT'.symm Λ) l).mp (by
      change IsOrthoTo (eT' (eT'.symm Λ)) (e l)
      rwa [eT'.apply_symm_apply])
  have h_inv_refl (f) : eT.symm (reflectCLM _ H f) = reflectCLM _ H (eT.symm f) :=
    hT_bij.injective (by
      calc T (eT.symm (reflectCLM _ H f))
          = eT (eT.symm (reflectCLM _ H f)) := rfl
        _ = reflectCLM _ H f := eT.apply_symm_apply _
        _ = reflectCLM _ H (eT (eT.symm f)) := by rw [eT.apply_symm_apply]
        _ = T (reflectCLM _ H (eT.symm f)) := (h_refl _).symm)
  obtain ⟨u_inv, _, hu_inv_sum⟩ :=
    step3_delta_eq_sum e hT_inv_bij hT'_inv_bij h_inv_ext h_inv_prod h_inv_ortho h_inv_refl
  obtain ⟨s₀, c₀, hc₀⟩ := hu_sum k 0
  obtain ⟨sΔ, cΔ, hcΔ⟩ := hu_inv_sum k 0
  let Δ : SchwartzDual n H := eT'.symm (deltaCoord e 0 k)
  have hTΔ : T' Δ = deltaCoord e 0 k := eT'.apply_symm_apply (deltaCoord e 0 k)
  have hTΔ_sum : T' Δ = ∑ μ ∈ ({0} : Finset (Fin n → ℕ)),
      (1 : ℂ) • distMultiDeriv μ (deltaCoord e 0 k) := by
    rw [hTΔ]; simp
  have hid := deltaSum_step_action e hT_bij hext hconv hc₀ hc₀ hcΔ hTΔ_sum (add_zero (0 : _))
  rw [hTΔ, zero_add] at hid
  let fpair : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun p ↦ starRingEnd ℂ (c₀ p.1) * c₀ p.2
  have hid' : deltaCoord e 0 k =
      ∑ p ∈ s₀ ×ˢ s₀, fpair p • distMultiDeriv (p.1 + p.2) (deltaCoord e (u 0 + u 0) k) := by
    rw [hid, Finset.sum_singleton, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [fpair]
  let s' := s₀.filter (fun α ↦ c₀ α ≠ 0)
  have hs'_eq :
      T' (deltaCoord e 0 k) = ∑ α ∈ s', c₀ α • distMultiDeriv α (deltaCoord e (u 0) k) := by
    rw [hc₀, ← Finset.sum_filter_add_sum_filter_not s₀ (fun α ↦ c₀ α ≠ 0)]
    have h0 : ∑ α ∈ s₀.filter (fun α ↦ ¬c₀ α ≠ 0),
        c₀ α • distMultiDeriv α (deltaCoord e (u 0) k) = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        simp only [Finset.mem_filter, not_not] at hα; rw [hα.2, zero_smul]
    rw [h0, add_zero]
  have hid_f : deltaCoord e 0 k =
      ∑ α ∈ s' ×ˢ s', fpair α • distMultiDeriv (α.1 + α.2) (deltaCoord e (u 0 + u 0) k) := by
    have hs'_sub : s' ×ˢ s' ⊆ s₀ ×ˢ s₀ :=
      Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hid', ← Finset.sum_sdiff hs'_sub]
    have h0 : ∑ p ∈ (s₀ ×ˢ s₀) \ (s' ×ˢ s'),
        fpair p • distMultiDeriv (p.1 + p.2) (deltaCoord e (u 0 + u 0) k) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product] at hp
        have hor : c₀ p.1 = 0 ∨ c₀ p.2 = 0 := by
          by_contra h; push Not at h
          exact hp.2 ⟨Finset.mem_filter.mpr ⟨hp.1.1, h.1⟩,
            Finset.mem_filter.mpr ⟨hp.1.2, h.2⟩⟩
        rcases hor with h1 | h1 <;> simp [fpair, h1]
    rw [h0, zero_add]
  have hs'_ne : s'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.product_empty, Finset.sum_empty] at hid_f
    have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ (tensorVec (stdGaussianScalar n) (e k)))
      hid_f
    simp only [deltaCoord_apply, zero_apply, tensorVec_apply, inner_smul_right, inner_basis_self,
      mul_one] at hev
    exact stdGaussianScalar_ne_zero n 0 hev
  obtain ⟨K, α₀, hK, hα₀_mem, _, hα₀_max⟩ := exists_max_weight_unique s' hs'_ne
  let gsum : (Fin n → ℕ) × (Fin n → ℕ) → (Fin n → ℕ) := fun p ↦ p.1 + p.2
  let M_img := (s' ×ˢ s').image gsum
  let C : (Fin n → ℕ) → ℂ := fun μ ↦
    ∑ p ∈ (s' ×ˢ s').filter (fun p ↦ gsum p = μ), fpair p
  have hid_grp : deltaCoord e 0 k =
      ∑ μ ∈ M_img, C μ • distMultiDeriv μ (deltaCoord e (u 0 + u 0) k) := by
    rw [hid_f, ← Finset.sum_fiberwise_of_maps_to (s := s' ×ˢ s') (t := M_img) (g := gsum)
      (fun _ hp ↦ Finset.mem_image_of_mem _ hp)
      (fun p ↦ fpair p • distMultiDeriv (gsum p) (deltaCoord e (u 0 + u 0) k))]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have huniq_top : (s' ×ˢ s').filter (fun p ↦ gsum p = α₀ + α₀) = {(α₀, α₀)} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hp1, hp2⟩, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hw : idxWeight K p.1 + idxWeight K p.2 = idxWeight K α₀ + idxWeight K α₀ := by
        simpa only [gsum, idxWeight_add] using congrArg (idxWeight K) hsum
      have h1 : p.1 = α₀ := by
        by_contra hne
        have hlt1 := hα₀_max p.1 hp1 hne
        have hle2 : idxWeight K p.2 ≤ idxWeight K α₀ :=
          by_cases (fun he : p.2 = α₀ ↦ he ▸ le_rfl) (fun hne2 ↦ (hα₀_max p.2 hp2 hne2).le)
        omega
      have h2 : p.2 = α₀ := by
        by_contra hne
        have hlt2 := hα₀_max p.2 hp2 hne
        have hle1 : idxWeight K p.1 ≤ idxWeight K α₀ :=
          by_cases (fun he : p.1 = α₀ ↦ he ▸ le_rfl) (fun hne1 ↦ (hα₀_max p.1 hp1 hne1).le)
        omega
      exact Prod.ext h1 h2
    · subst h; exact ⟨⟨hα₀_mem, hα₀_mem⟩, rfl⟩
  have hC_top : C (α₀ + α₀) ≠ 0 := by
    dsimp only [C]; rw [huniq_top, Finset.sum_singleton]
    have hc0_ne : c₀ α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_mem).2
    exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hc0_ne) hc0_ne
  have htop_mem : α₀ + α₀ ∈ M_img := Finset.mem_image.mpr
    ⟨(α₀, α₀), Finset.mem_product.mpr ⟨hα₀_mem, hα₀_mem⟩, rfl⟩
  have hsupp_R : Distribution.dsupport ⇑(deltaCoord (n := n) e 0 k) = {u 0 + u 0} := by
    rw [hid_grp]
    exact dsupport_sum_distMultiDeriv_deltaCoord e (u 0 + u 0) k htop_mem hC_top
  have hsupp_L : Distribution.dsupport ⇑(deltaCoord (n := n) e 0 k) = {0} := by
    simpa [distMultiDeriv_zero] using
      dsupport_sum_distMultiDeriv_deltaCoord e (0 : EuclideanSpace ℝ (Fin n)) k
        (s := {0}) (c := fun _ ↦ 1) (α₀ := 0) (Finset.mem_singleton_self 0) one_ne_zero
  have hu0 : u 0 = 0 := by
    have h02 : u 0 + u 0 = 0 := (Set.singleton_eq_singleton_iff.mp (hsupp_R.symm.trans hsupp_L))
    have h2 : (2 : ℝ) • u 0 = 0 := by rw [two_smul]; exact h02
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hu0, add_zero] at hid_grp
  have hdiff0 :
      ∑ μ ∈ insert (0 : Fin n → ℕ) M_img,
        ((if μ ∈ M_img then C μ else 0) - (if μ = 0 then (1 : ℂ) else 0)) •
          distMultiDeriv μ (deltaCoord e 0 k) = 0 := by
    have hsub : ∀ μ ∈ insert (0 : Fin n → ℕ) M_img,
        ((if μ ∈ M_img then C μ else 0) - (if μ = 0 then (1 : ℂ) else 0)) •
          distMultiDeriv μ (deltaCoord e 0 k) =
        (if μ ∈ M_img then C μ else 0) • distMultiDeriv μ (deltaCoord e 0 k) -
          (if μ = 0 then (1 : ℂ) else 0) • distMultiDeriv μ (deltaCoord e 0 k) :=
      fun _ _ ↦ sub_smul _ _ _
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
    have h1 : (∑ μ ∈ insert (0 : Fin n → ℕ) M_img,
        (if μ ∈ M_img then C μ else 0) • distMultiDeriv μ (deltaCoord e 0 k)) =
        ∑ μ ∈ M_img, C μ • distMultiDeriv μ (deltaCoord e 0 k) := by
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext μ; simp) fun _ _ ↦ rfl
    have h2 : (∑ μ ∈ insert (0 : Fin n → ℕ) M_img,
        (if μ = 0 then (1 : ℂ) else 0) • distMultiDeriv μ (deltaCoord e 0 k)) =
        deltaCoord e 0 k := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro μ _ hμ; simp [hμ]
      · intro h0; exact absurd (Finset.mem_insert_self 0 M_img) h0
    rw [h1, h2, ← hid_grp, sub_self]
  have hα₀_0 : α₀ = 0 := by
    by_contra hne
    have hsum_ne : α₀ + α₀ ≠ 0 := fun h0 ↦ hne (by
      ext j; have hj := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢; omega)
    have hcoef := eq_zero_of_sum_smul_distMultiDeriv_deltaCoord_eq_zero e hdiff0
      (Finset.mem_insert_of_mem htop_mem)
    simp only [htop_mem, ↓reduceIte, hsum_ne, sub_zero] at hcoef
    exact hC_top hcoef
  have hs'_sing : s' = {0} := by
    ext α
    refine ⟨fun hα ↦ Finset.mem_singleton.mpr ?_, fun hα ↦ ?_⟩
    · by_contra hne
      have hlt := hα₀_max α hα (hα₀_0.symm ▸ hne)
      rw [hα₀_0] at hlt
      simp [idxWeight] at hlt
    · rw [Finset.mem_singleton.mp hα, ← hα₀_0]; exact hα₀_mem
  have h0_mem_M : (0 : Fin n → ℕ) ∈ M_img := by
    rw [← hα₀_0, ← zero_add α₀, ← hα₀_0]; exact htop_mem
  have hC0 : C 0 = 1 := by
    have hcoef := eq_zero_of_sum_smul_distMultiDeriv_deltaCoord_eq_zero e hdiff0
      (Finset.mem_insert_self 0 M_img)
    simpa [h0_mem_M] using sub_eq_zero.mp hcoef
  have huniq0 : (s' ×ˢ s').filter (fun p ↦ gsum p = 0) = {(0, 0)} := by
    rw [hs'_sing]; ext ⟨a, b⟩; simp [gsum]
  have hnorm_sq : starRingEnd ℂ (c₀ 0) * c₀ 0 = 1 := by
    simpa [C, huniq0, fpair] using hC0
  have hnorm1 : ‖c₀ 0‖ = 1 := by
    have hsq : ‖c₀ 0‖ ^ 2 = 1 := Complex.ofReal_injective (by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', hnorm_sq]; simp)
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (c₀ 0)])
  refine ⟨c₀ 0, hnorm1, ?_⟩
  rw [hs'_eq, hs'_sing, hu0, Finset.sum_singleton, distMultiDeriv_zero]

/-- Step 5 (`L774-800`): convolution-shift identity expressing `T' (δ_{x+y}^k)` from
expansions of `T' (δ_x^k)` and `T' (δ_y^k)`. -/
theorem step5_u_add (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    {k : ℕ} {γ₀ : ℂ} (hT0 : T' (deltaCoord e 0 k) = γ₀ • deltaCoord e 0 k)
    {x y : EuclideanSpace ℝ (Fin n)} {zx zy : EuclideanSpace ℝ (Fin n)}
    {sx sy : Finset (Fin n → ℕ)} {cx cy : (Fin n → ℕ) → ℂ}
    (hTx : T' (deltaCoord e x k) = ∑ α ∈ sx, cx α • distMultiDeriv α (deltaCoord e zx k))
    (hTy : T' (deltaCoord e y k) = ∑ β ∈ sy, cy β • distMultiDeriv β (deltaCoord e zy k)) :
    T' (deltaCoord e (x + y) k) = ∑ α ∈ sx, ∑ β ∈ sy,
      (cx α * starRingEnd ℂ γ₀ * cy β) •
        distMultiDeriv (α + β) (deltaCoord e (zx + zy) k) := by
  have hT0_sum : T' (deltaCoord e 0 k) =
      ∑ α ∈ ({0} : Finset (Fin n → ℕ)),
        (fun _ ↦ γ₀) α • distMultiDeriv α (deltaCoord e 0 k) := by
    rw [hT0]; simp
  have hT_eta := shifted_conv_formula e hT_bij hext hconv hT0_sum hTy
  simp only [zero_add, Finset.sum_singleton] at hT_eta
  rw [distTripleConv_eq_iff]; intro F₁ F₂
  obtain ⟨ψ₁, rfl⟩ := hT_bij.surjective F₁
  obtain ⟨ψ₂, rfl⟩ := hT_bij.surjective F₂
  have hL : distTripleConv (T' (deltaCoord e (x + y) k)) (T ψ₁) (T ψ₂) =
      distTripleConv (T' (deltaCoord e x k))
        (T (reflectCLM _ H (deltaZeroConvDeriv e 0 y k (reflectCLM _ H ψ₁)))) (T ψ₂) := by
    rw [← hconv, ← hconv, ← deltaConvDelta e x y k, eq_conv_asso_1]
  rw [hL, hT_eta ψ₁, hTx]
  clear hL hT_eta hTx hTy
  induction sx using Finset.induction_on with
  | empty => ext φ; simp
  | insert α sx' hα iha =>
    rw [Finset.sum_insert hα, Finset.sum_insert hα, distTripleConv_add_left,
      distTripleConv_add_left, distTripleConv_smul_left, iha]
    congr 1
    rw [distTripleConv_delta_sum_middle, ← distTripleConv_smul_left]
    refine congrArg (fun Λ ↦ distTripleConv Λ (T ψ₁) (T ψ₂)) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [smul_smul, mul_assoc]

/-- Step 5 (`L801-812`): additivity `u (x + y) = u x + u y` of the shift map `u`. -/
theorem step5_u_additive (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f))
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_supp : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      Distribution.dsupport ⇑(T' (deltaCoord e x k)) = {u x})
    (hu_sum : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ),
        T' (deltaCoord e x k) = ∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e (u x) k))
    (x y : EuclideanSpace ℝ (Fin n)) : u (x + y) = u x + u y := by
  classical
  obtain ⟨γ₀, hγ₀_norm, hT0⟩ :=
    step4_delta_zero e hT_bij hT'_bij hext hconv hprod h_ortho h_refl 0
  have hγ₀_ne : γ₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hγ₀_norm; norm_num at hγ₀_norm
  obtain ⟨sx, cx, hcx⟩ := hu_sum 0 x
  obtain ⟨sy, cy, hcy⟩ := hu_sum 0 y
  let sx' := sx.filter (fun α ↦ cx α ≠ 0)
  let sy' := sy.filter (fun β ↦ cy β ≠ 0)
  obtain ⟨hsx'_ne, hsx'_eq⟩ := filter_nonzero_deltaSum_eq_and_nonempty e hT'_bij h_ortho hcx
  obtain ⟨hsy'_ne, hsy'_eq⟩ := filter_nonzero_deltaSum_eq_and_nonempty e hT'_bij h_ortho hcy
  have hstep := step5_u_add e hT_bij hext hconv hT0 hsx'_eq hsy'_eq
  rw [sum_double_eq_grouped sx' sy' (fun α β ↦ cx α * starRingEnd ℂ γ₀ * cy β)
    (fun α β ↦ α + β) (fun μ ↦ distMultiDeriv μ (deltaCoord e (u x + u y) 0))] at hstep
  obtain ⟨K, α₀, β₀, _, hα₀_mem, hβ₀_mem, hα₀_max, hβ₀_max⟩ :=
    exists_max_weight_pair sx' sy' hsx'_ne hsy'_ne
  have huniq : (sx' ×ˢ sy').filter (fun p ↦ p.1 + p.2 = α₀ + β₀) = {(α₀, β₀)} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hp1, hp2⟩, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hw : idxWeight K p.1 + idxWeight K p.2 = idxWeight K α₀ + idxWeight K β₀ := by
        simpa only [idxWeight_add] using congrArg (idxWeight K) hsum
      have h1 : p.1 = α₀ := by
        by_contra hne
        have hlt1 := hα₀_max p.1 hp1 hne
        have hle2 : idxWeight K p.2 ≤ idxWeight K β₀ :=
          by_cases (fun he : p.2 = β₀ ↦ he ▸ le_rfl) (fun hne2 ↦ (hβ₀_max p.2 hp2 hne2).le)
        omega
      have h2 : p.2 = β₀ := by
        by_contra hne
        have hlt2 := hβ₀_max p.2 hp2 hne
        have hle1 : idxWeight K p.1 ≤ idxWeight K α₀ :=
          by_cases (fun he : p.1 = α₀ ↦ he ▸ le_rfl) (fun hne1 ↦ (hα₀_max p.1 hp1 hne1).le)
        omega
      exact Prod.ext h1 h2
    · subst h; exact ⟨⟨hα₀_mem, hβ₀_mem⟩, rfl⟩
  have htop_mem : α₀ + β₀ ∈ (sx' ×ˢ sy').image (fun p ↦ p.1 + p.2) :=
    Finset.mem_image.mpr ⟨(α₀, β₀), Finset.mem_product.mpr ⟨hα₀_mem, hβ₀_mem⟩, rfl⟩
  have hC_ne :
      (∑ p ∈ (sx' ×ˢ sy').filter (fun p ↦ p.1 + p.2 = α₀ + β₀),
        cx p.1 * starRingEnd ℂ γ₀ * cy p.2) ≠ 0 := by
    rw [huniq, Finset.sum_singleton]
    have hcx_ne : cx α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_mem).2
    have hcy_ne : cy β₀ ≠ 0 := (Finset.mem_filter.mp hβ₀_mem).2
    exact mul_ne_zero (mul_ne_zero hcx_ne ((map_ne_zero _).mpr hγ₀_ne)) hcy_ne
  have hsupp_R : Distribution.dsupport ⇑(T' (deltaCoord e (x + y) 0)) = {u x + u y} := by
    rw [hstep]
    exact dsupport_sum_distMultiDeriv_deltaCoord e (u x + u y) 0 htop_mem hC_ne
  exact Set.singleton_eq_singleton_iff.mp ((hu_supp 0 (x + y)).symm.trans hsupp_R)

/-- Step 6 (`L816-880`): assuming `T' (constDist (e l)) = constDist (e l)` for all `l`,
`T' (δ_x^k) = γ • δ_{u x}^k` for an additive map `u` and an `x`-independent unit scalar
`γ : ℂ` (`‖γ‖ = 1`). -/
theorem step6_delta_x (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ l, IsOrthoTo Λ (e l) → IsOrthoTo (T' Λ) (e l))
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f))
    (h_ek : ∀ l : ℕ, T' (constDist (e l)) = constDist (e l)) (k : ℕ) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (γ : ℂ),
      ‖γ‖ = 1 ∧ (∀ x y, u (x + y) = u x + u y) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), T' (deltaCoord e x k) = γ • deltaCoord e (u x) k := by
  classical
  obtain ⟨u, hu_supp, hu_sum⟩ :=
    step3_delta_eq_sum e hT_bij hT'_bij hext hprod h_ortho h_refl
  have hu_add : ∀ x y, u (x + y) = u x + u y :=
    step5_u_additive e hT_bij hT'_bij hext hconv hprod h_ortho h_refl hu_supp hu_sum
  have hu0 : u 0 = 0 := add_left_cancel (by rw [← hu_add 0 0, add_zero, add_zero])
  have hu_nsmul (m : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
      u ((m : ℝ) • z) = (m : ℝ) • u z := by
    induction m with
    | zero => simp [hu0]
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, hu_add, ih, add_smul, one_smul]
  obtain ⟨γ₀, hγ₀_norm, hT0⟩ :=
    step4_delta_zero e hT_bij hT'_bij hext hconv hprod h_ortho h_refl k
  have hγ₀_ne : γ₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hγ₀_norm; norm_num at hγ₀_norm
  have hex_c (x : EuclideanSpace ℝ (Fin n)) :
      ∃ c : ℂ, T' (deltaCoord e x k) = c • deltaCoord e (u x) k := by
    obtain ⟨sx, cx, hcx⟩ := hu_sum k x
    let sx' := sx.filter (fun α ↦ cx α ≠ 0)
    obtain ⟨hsx'_ne, hsx'_eq⟩ := filter_nonzero_deltaSum_eq_and_nonempty e hT'_bij h_ortho hcx
    let M : ℕ := sx'.sup (fun α ↦ ∑ j : Fin n, α j)
    let y : EuclideanSpace ℝ (Fin n) := ((M + 1 : ℝ)⁻¹) • x
    have hM1_ne : (M + 1 : ℝ) ≠ 0 := by positivity
    have hMy : (((M + 1 : ℕ) : ℝ) • y) = x := by
      dsimp [y]; push_cast; rw [smul_smul, mul_inv_cancel₀ hM1_ne, one_smul]
    have hMuy : (((M + 1 : ℕ) : ℝ) • u y) = u x := by rw [← hu_nsmul, hMy]
    obtain ⟨sy, cy, hcy⟩ := hu_sum k y
    let sy' := sy.filter (fun β ↦ cy β ≠ 0)
    obtain ⟨hsy'_ne, hsy'_eq⟩ := filter_nonzero_deltaSum_eq_and_nonempty e hT'_bij h_ortho hcy
    by_cases hnz : ∃ β ∈ sy', β ≠ 0
    · obtain ⟨β_nz, hβ_nz_mem, hβ_nz_ne⟩ := hnz
      obtain ⟨K, β₀, hK, hβ₀_mem, _, hβ₀_max⟩ := exists_max_weight_unique sy' hsy'_ne
      have hβ₀_ne : β₀ ≠ 0 := by
        intro h0
        have hlt_nz : idxWeight K β_nz < idxWeight K β₀ :=
          hβ₀_max β_nz hβ_nz_mem (h0.symm ▸ hβ_nz_ne)
        have hpos := idxWeight_pos_of_ne_zero hK hβ_nz_ne
        rw [h0, idxWeight_zero] at hlt_nz
        omega
      have hβ₀_sum : 1 ≤ ∑ j : Fin n, β₀ j := by
        have hexj : ∃ j : Fin n, β₀ j ≠ 0 := by
          by_contra hall; push Not at hall; exact hβ₀_ne (funext hall)
        obtain ⟨j₀, hj₀⟩ := hexj
        exact le_trans (Nat.pos_of_ne_zero hj₀)
          (Finset.single_le_sum (f := β₀) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
      have hind : ∀ m : ℕ, ∃ (sm : Finset (Fin n → ℕ)) (cm : (Fin n → ℕ) → ℂ),
          T' (deltaCoord e (((m + 1 : ℕ) : ℝ) • y) k) =
            ∑ α ∈ sm, cm α • distMultiDeriv α (deltaCoord e (((m + 1 : ℕ) : ℝ) • u y) k) ∧
          (m + 1) • β₀ ∈ sm ∧ cm ((m + 1) • β₀) ≠ 0 ∧
          (∀ α ∈ sm, idxWeight K α ≤ idxWeight K ((m + 1) • β₀)) ∧
          (∀ α ∈ sm, α ≠ (m + 1) • β₀ → idxWeight K α < idxWeight K ((m + 1) • β₀)) := by
        intro m
        induction m with
        | zero =>
          refine ⟨sy', cy, by simpa using hsy'_eq, by simpa using hβ₀_mem,
            by simpa using (Finset.mem_filter.mp hβ₀_mem).2, fun α hα ↦ ?_,
            fun α hα hne ↦ ?_⟩
          · by_cases h : α = β₀
            · subst h; simp
            · simpa using (hβ₀_max α hα h).le
          · simpa using hβ₀_max α hα (by simpa using hne)
        | succ m ih =>
          obtain ⟨sm, cm, hsm_eq, hmem_top, hcm_top, hle, hlt⟩ := ih
          have hstep := step5_u_add e hT_bij hext hconv hT0 hsm_eq hsy'_eq
          have hadd_y : (((m + 1 : ℕ) : ℝ) • y) + y = (((m + 1 + 1 : ℕ) : ℝ) • y) := by
            push_cast; simp only [add_smul, one_smul]
          have hadd_uy : (((m + 1 : ℕ) : ℝ) • u y) + u y = (((m + 1 + 1 : ℕ) : ℝ) • u y) := by
            push_cast; simp only [add_smul, one_smul]
          rw [hadd_y, hadd_uy] at hstep
          rw [sum_double_eq_grouped sm sy' (fun α β ↦ cm α * starRingEnd ℂ γ₀ * cy β)
            (fun α β ↦ α + β)
            (fun μ ↦ distMultiDeriv μ (deltaCoord e (((m + 1 + 1 : ℕ) : ℝ) • u y) k))] at hstep
          let s' := (sm ×ˢ sy').image (fun p ↦ p.1 + p.2)
          let c' : (Fin n → ℕ) → ℂ := fun μ ↦
            ∑ p ∈ (sm ×ˢ sy').filter (fun p ↦ p.1 + p.2 = μ),
              cm p.1 * starRingEnd ℂ γ₀ * cy p.2
          have htop_sum : (m + 1 + 1) • β₀ = (m + 1) • β₀ + β₀ := by rw [add_nsmul, one_nsmul]
          have huniq : (sm ×ˢ sy').filter (fun p ↦ p.1 + p.2 = (m + 1 + 1) • β₀) =
              {((m + 1) • β₀, β₀)} := by
            ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
            refine ⟨fun ⟨⟨hp1, hp2⟩, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
            · have hw : idxWeight K p.1 + idxWeight K p.2 =
                  idxWeight K ((m + 1) • β₀) + idxWeight K β₀ := by
                rw [htop_sum] at hsum
                simpa only [idxWeight_add] using congrArg (idxWeight K) hsum
              have h1 : p.1 = (m + 1) • β₀ := by
                by_contra hne
                have hlt1 := hlt p.1 hp1 hne
                have hle2 : idxWeight K p.2 ≤ idxWeight K β₀ :=
                  by_cases (fun he : p.2 = β₀ ↦ he ▸ le_rfl) (fun hne2 ↦ (hβ₀_max p.2 hp2 hne2).le)
                omega
              have h2 : p.2 = β₀ := by
                by_contra hne
                have hlt2 := hβ₀_max p.2 hp2 hne
                have hle1 := hle p.1 hp1
                omega
              exact Prod.ext h1 h2
            · subst h; exact ⟨⟨hmem_top, hβ₀_mem⟩, htop_sum.symm⟩
          refine ⟨s', c', hstep, ?_, ?_, ?_, ?_⟩
          · rw [htop_sum]
            exact Finset.mem_image.mpr ⟨((m + 1) • β₀, β₀),
              Finset.mem_product.mpr ⟨hmem_top, hβ₀_mem⟩, rfl⟩
          · dsimp only [c']; rw [huniq, Finset.sum_singleton]
            exact mul_ne_zero (mul_ne_zero hcm_top ((map_ne_zero _).mpr hγ₀_ne))
              (Finset.mem_filter.mp hβ₀_mem).2
          · intro α hα
            obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hα
            rw [Finset.mem_product] at hp
            rw [idxWeight_add, htop_sum, idxWeight_add]
            have h2 : idxWeight K p2 ≤ idxWeight K β₀ :=
              by_cases (fun he : p2 = β₀ ↦ he ▸ le_rfl) (fun hne ↦ (hβ₀_max p2 hp.2 hne).le)
            exact add_le_add (hle p1 hp.1) h2
          · intro α hα hne
            obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hα
            rw [Finset.mem_product] at hp
            rw [idxWeight_add, htop_sum, idxWeight_add]
            have hne_pair : p1 ≠ (m + 1) • β₀ ∨ p2 ≠ β₀ := by
              by_contra hall; push Not at hall
              exact hne (by rw [hall.1, hall.2, ← htop_sum])
            rcases hne_pair with hne1 | hne2
            · have h2 : idxWeight K p2 ≤ idxWeight K β₀ :=
                by_cases (fun he : p2 = β₀ ↦ he ▸ le_rfl) (fun h2 ↦ (hβ₀_max p2 hp.2 h2).le)
              exact add_lt_add_of_lt_of_le (hlt p1 hp.1 hne1) h2
            · exact add_lt_add_of_le_of_lt (hle p1 hp.1) (hβ₀_max p2 hp.2 hne2)
      obtain ⟨sM, cM, hsM_eq, hM_mem, hM_ne, _, _⟩ := hind M
      rw [hMy, hMuy] at hsM_eq
      have heq_sums :
          ∑ α ∈ sx' ∪ sM,
            ((if α ∈ sM then cM α else 0) - (if α ∈ sx' then cx α else 0)) •
              distMultiDeriv α (deltaCoord e (u x) k) = 0 := by
        have hsub : ∀ α ∈ sx' ∪ sM,
            ((if α ∈ sM then cM α else 0) - (if α ∈ sx' then cx α else 0)) •
              distMultiDeriv α (deltaCoord e (u x) k) =
            (if α ∈ sM then cM α else 0) • distMultiDeriv α (deltaCoord e (u x) k) -
              (if α ∈ sx' then cx α else 0) • distMultiDeriv α (deltaCoord e (u x) k) :=
          fun _ _ ↦ sub_smul _ _ _
        rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
        have h1 : (∑ α ∈ sx' ∪ sM,
            (if α ∈ sM then cM α else 0) • distMultiDeriv α (deltaCoord e (u x) k)) =
            ∑ α ∈ sM, cM α • distMultiDeriv α (deltaCoord e (u x) k) := by
          simp only [ite_smul, zero_smul]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext α; simp) fun _ _ ↦ rfl
        have h2 : (∑ α ∈ sx' ∪ sM,
            (if α ∈ sx' then cx α else 0) • distMultiDeriv α (deltaCoord e (u x) k)) =
            ∑ α ∈ sx', cx α • distMultiDeriv α (deltaCoord e (u x) k) := by
          simp only [ite_smul, zero_smul]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext α; simp) fun _ _ ↦ rfl
        rw [h1, h2, ← hsM_eq, ← hsx'_eq, sub_self]
      have hcoef0 := eq_zero_of_sum_smul_distMultiDeriv_deltaCoord_eq_zero e heq_sums
        (Finset.mem_union_right sx' hM_mem)
      simp only [hM_mem, ↓reduceIte] at hcoef0
      have hmem_sx' : (M + 1) • β₀ ∈ sx' := by
        by_contra hnot
        simp only [hnot, ↓reduceIte, sub_zero] at hcoef0
        exact hM_ne hcoef0
      have hle_M : ∑ j : Fin n, ((M + 1) • β₀) j ≤ M :=
        Finset.le_sup (f := fun α ↦ ∑ j : Fin n, α j) hmem_sx'
      have hge_M1 : M + 1 ≤ ∑ j : Fin n, ((M + 1) • β₀) j := by
        have hsum_eq : ∑ j : Fin n, ((M + 1) • β₀) j = (M + 1) * ∑ j : Fin n, β₀ j := by
          simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [hsum_eq]
        nlinarith
      omega
    · push Not at hnz
      have hsy'_sing : sy' = {0} := by
        ext β; refine ⟨fun hβ ↦ Finset.mem_singleton.mpr (hnz β hβ), fun hβ ↦ ?_⟩
        obtain ⟨β₁, hβ₁⟩ := hsy'_ne
        rwa [Finset.mem_singleton.mp hβ, ← hnz β₁ hβ₁]
      have hsy_one : T' (deltaCoord e y k) = cy 0 • deltaCoord e (u y) k := by
        change T' (deltaCoord e y k) =
          ∑ β ∈ sy', cy β • distMultiDeriv β (deltaCoord e (u y) k) at hsy'_eq
        simpa [hsy'_sing] using hsy'_eq
      have hind_zero : ∀ m : ℕ, ∃ c : ℂ,
          T' (deltaCoord e (((m + 1 : ℕ) : ℝ) • y) k) =
            c • deltaCoord e (((m + 1 : ℕ) : ℝ) • u y) k := by
        intro m
        induction m with
        | zero => exact ⟨cy 0, by simpa using hsy_one⟩
        | succ m ih =>
          obtain ⟨cm, hcm⟩ := ih
          have hcm_sum : T' (deltaCoord e (((m + 1 : ℕ) : ℝ) • y) k) =
              ∑ α ∈ ({0} : Finset (Fin n → ℕ)),
                (fun _ ↦ cm) α • distMultiDeriv α (deltaCoord e (((m + 1 : ℕ) : ℝ) • u y) k) := by
            rw [hcm]; simp
          have hstep := step5_u_add e hT_bij hext hconv hT0 hcm_sum
            (by rw [hsy_one]; simp :
              T' (deltaCoord e y k) = ∑ β ∈ ({0} : Finset (Fin n → ℕ)),
                (fun _ ↦ cy 0) β • distMultiDeriv β (deltaCoord e (u y) k))
          have hadd_y : (((m + 1 : ℕ) : ℝ) • y) + y = (((m + 1 + 1 : ℕ) : ℝ) • y) := by
            push_cast; simp only [add_smul, one_smul]
          have hadd_uy : (((m + 1 : ℕ) : ℝ) • u y) + u y = (((m + 1 + 1 : ℕ) : ℝ) • u y) := by
            push_cast; simp only [add_smul, one_smul]
          rw [hadd_y, hadd_uy] at hstep
          refine ⟨cm * starRingEnd ℂ γ₀ * cy 0, ?_⟩
          simpa using hstep
      obtain ⟨c, hc⟩ := hind_zero M
      rw [hMy, hMuy] at hc
      exact ⟨c, hc⟩
  -- Step 6B: show the scalar `c` equals `γ₀` for every `x` via `distTripleConv_integral_vec_eq`
  let g₀ : 𝓢(EuclideanSpace ℝ (Fin n), H) := tensorVec (stdGaussianScalar n) (e k)
  obtain ⟨f₀, hf₀⟩ := hT_bij.surjective g₀
  obtain ⟨ψ₁, hψ₁⟩ := hT_bij.surjective g₀
  obtain ⟨ψ₂, hψ₂⟩ := hT_bij.surjective g₀
  have hconst_g₀ : constDist (n := n) (e k) g₀ = 1 := by
    rw [constDist_tensorVec, integral_stdGaussianScalar, inner_basis_self, one_mul]
  have hint_g₀ : (∫ z : EuclideanSpace ℝ (Fin n), inner ℂ (g₀ z) (e k)) • e k = e k := by
    have h1 : (∫ z : EuclideanSpace ℝ (Fin n), inner ℂ (g₀ z) (e k)) = 1 := by
      have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ inner ℂ (g₀ z) (e k)) =
          fun z ↦ starRingEnd ℂ (stdGaussianScalar n z) := by
        ext z; simp [g₀, tensorVec_apply, inner_smul_left, e.orthonormal.1 k]
      rw [heq, integral_conj, integral_stdGaussianScalar, map_one]
    rw [h1, one_smul]
  have htc_g₀ : distTripleConv (constDist (e k)) g₀ g₀ = constDist (e k) := by
    rw [distTripleConv_constDist_tensorVec, inner_basis_self, integral_stdGaussianScalar, one_mul,
      map_one, one_mul, one_smul]
  have hc_eq_const (z : EuclideanSpace ℝ (Fin n)) (c : ℂ)
      (hc : T' (deltaCoord e z k) = c • deltaCoord e (u z) k) :
      c = distTripleConv (T' (constDist ((∫ t, inner ℂ (f₀ t) (e k)) • e k))) g₀ g₀ g₀ := by
    have hT_conv_z :
        T (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e z k) ψ₁ ψ₂) =
          starRingEnd ℂ c •
            convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e (u z) k) g₀ g₀ := by
      apply embedSchwartz_injective
      rw [← hext, embedSchwartz_convSubalgebraElem, hconv, hc, hψ₁, hψ₂, distTripleConv_smul_left,
        embedSchwartz_smul, Complex.conj_conj, embedSchwartz_convSubalgebraElem]
    have hT_eq := congrArg T' (distTripleConv_integral_vec_eq e k z f₀ ψ₁ ψ₂)
    rw [hconv, hconv, h_ek k, hf₀, hψ₁, hψ₂, hT_conv_z, distTripleConv_smul_right,
      Complex.conj_conj, ← distTripleConv_integral_vec_eq e k (u z) g₀ g₀ g₀,
      hint_g₀, htc_g₀] at hT_eq
    have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ g₀) hT_eq.symm
    simpa [hconst_g₀] using hev
  have hL_eq_γ₀ := hc_eq_const 0 γ₀ (by simpa [hu0] using hT0)
  refine ⟨u, γ₀, hγ₀_norm, hu_add, fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := hex_c x
  have hc_eq : c = γ₀ := (hc_eq_const x c hc).trans hL_eq_γ₀.symm
  exact hc_eq ▸ hc

end Steps4To6

end Papers.arxiv_2610_36957
