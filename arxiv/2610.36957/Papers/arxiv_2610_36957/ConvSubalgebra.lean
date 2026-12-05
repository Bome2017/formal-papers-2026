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

public import Papers.arxiv_2610_36957.DistributionalConv

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import PaperLib.Analysis.SequenceSpace.FrechetShift
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Convolution Subalgebra `S₂` and Dirac Delta Convolution Identities

Integration by parts for distributional multi-index derivatives on embedded Schwartz functions,
explicit Schwartz representations of `(D^β δ_y^k ⧆ φ) ⊛ f`, the convolution subalgebra `S₂`
and extended triple convolution `(Δ ⊛ f) ⧆ Δ'`, the delta-derivative composition formula
`(D^α δ_x^k ⊛ D^β δ_y^k) ⧆ δ_0^k = D^{α+β} δ_{x+y}^k`, and the Section 2 and Section 3
(Steps 4 and 6) convolution identities from `Fourier_Char.tex`
(`arXiv:2610.36957v1`), proved under standard Lean axioms.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1): Section 2
  (Proposition `pro: delta derivative` and associativity equations) and Section 3 (Steps 4 and 6).

## Formalization Notes

None in this module.
-/

public section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Convolution FourierTransform RealInnerProductSpace SchwartzMap
  Topology

namespace Papers.arxiv_2610_36957

/-! ### Integration by Parts, Shifts, and Integrability Helpers -/

section IntegrationByPartsAndShift

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem embedSchwartz_lineDerivOp (v : EuclideanSpace ℝ (Fin n))
    (f φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz f (∂_{v} φ) = -embedSchwartz (∂_{v} f) φ := by
  rw [embedSchwartz_apply, embedSchwartz_apply]
  simpa only [ContinuousLinearMap.flip_apply, bilinInnerRev_apply] using
    SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f φ
      (bilinInnerRev H).flip v

private theorem embedSchwartz_iterate_lineDerivOp (v : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (f φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz f ((∂_{v})^[k] φ) = (-1 : ℂ) ^ k * embedSchwartz ((∂_{v})^[k] f) φ := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', embedSchwartz_lineDerivOp, ih (∂_{v} f),
      ← Function.iterate_succ_apply, pow_succ']
    ring

/-- Integration by parts for `embedSchwartz`: `D^α` on `S_H'` extends `D^α` on `S_H`. -/
theorem distMultiDeriv_embedSchwartz (α : Fin n → ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distMultiDeriv α (embedSchwartz f) = embedSchwartz (schwartzMultiDeriv α f) := by
  classical
  have hsingle : ∀ (j : Fin n) (k : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), H)),
      distMultiDeriv (Pi.single j k) (embedSchwartz g) =
        embedSchwartz (schwartzMultiDeriv (Pi.single j k) g) := fun j k g ↦ by
    ext φ
    rw [distMultiDeriv_apply, embedSchwartz_apply, ← embedSchwartz_apply,
      SchwartzMap.multiIndexDeriv_single_apply, embedSchwartz_iterate_lineDerivOp,
      ← SchwartzMap.multiIndexDeriv_single_apply, ← schwartzMultiDeriv_apply]
    simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]
  suffices h : ∀ s : Finset (Fin n),
      distMultiDeriv (∑ j ∈ s, Pi.single j (α j)) (embedSchwartz f) =
        embedSchwartz (schwartzMultiDeriv (∑ j ∈ s, Pi.single j (α j)) f) by
    have hα : (∑ j : Fin n, Pi.single j (α j)) = α := by ext j; simp
    simpa [hα] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [schwartzMultiDeriv_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, distMultiDeriv_add, ih, hsingle, schwartzMultiDeriv_add,
      ContinuousLinearMap.comp_apply]

/-- Spatial left-shift `φ ↦ (x ↦ φ (x + y))` on Schwartz space. -/
noncomputable def shiftLeftSchwartz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (y : E) (φ : 𝓢(E, F)) : 𝓢(E, F) :=
  φ.compSubConstCLM ℂ (-y)

/-- Definitional unfolding of `shiftLeftSchwartz`. -/
theorem shiftLeftSchwartz_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (y : E) (φ : 𝓢(E, F)) :
    shiftLeftSchwartz y φ = φ.compSubConstCLM ℂ (-y) := by rfl

/-- Pointwise evaluation of `shiftLeftSchwartz`. -/
@[simp, grind =]
theorem shiftLeftSchwartz_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (y : E) (φ : 𝓢(E, F)) (x : E) :
    shiftLeftSchwartz y φ x = φ (x + y) := by simp [shiftLeftSchwartz_def, sub_neg_eq_add]

private theorem embedSchwartz_sum {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz (∑ i ∈ s, f i) = ∑ i ∈ s, embedSchwartz (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, embedSchwartz_add, ih]

private theorem distTripleConv_sum_left {ι : Type*} (s : Finset ι) (Λ : ι → SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (∑ i ∈ s, Λ i) g h = ∑ i ∈ s, distTripleConv (Λ i) g h := by
  classical
  induction s using Finset.induction_on with
  | empty => ext φ; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, distTripleConv_add_left, ih]

private theorem inner_integral_right [CompleteSpace H] (u : H)
    {f : EuclideanSpace ℝ (Fin n) → H} (hf : Integrable f) :
    inner ℂ u (∫ x, f x) = ∫ x, inner ℂ u (f x) := by
  simpa only [innerSL_apply_apply] using ((innerSL ℂ u).integral_comp_comm hf).symm

private theorem inner_integral_left [CompleteSpace H] (v : H)
    {f : EuclideanSpace ℝ (Fin n) → H} (hf : Integrable f) :
    inner ℂ (∫ x, f x) v = ∫ x, inner ℂ (f x) v := by
  simpa only [bilinInnerRev_apply] using ((bilinInnerRev H v).integral_comp_comm hf).symm

private theorem integrable_smul_sub_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (b : 𝓢(EuclideanSpace ℝ (Fin n), F))
    (t : EuclideanSpace ℝ (Fin n)) : Integrable (fun z ↦ a z • b (t - z)) :=
  (a.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 b)).mono'
    (a.continuous.smul
      (b.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ b (t - z)) (norm_nonneg _))

private theorem integrable_smul_sub_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (b : 𝓢(EuclideanSpace ℝ (Fin n), F))
    (y : EuclideanSpace ℝ (Fin n)) : Integrable (fun z ↦ a z • b (z - y)) :=
  (a.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 b)).mono'
    (a.continuous.smul
      (b.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ b (z - y)) (norm_nonneg _))

private theorem integrable_prod_of_bound_sub {G : Type*} [NormedAddCommGroup G]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → G}
    (hFc : Continuous (Function.uncurry F)) {a b : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hbound : ∀ x y, ‖F x y‖ ≤ a y * b (y - x)) :
    Integrable (Function.uncurry F) := by
  rw [Measure.volume_eq_prod (α := EuclideanSpace ℝ (Fin n)) (β := EuclideanSpace ℝ (Fin n)),
    integrable_prod_iff' hFc.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
  · exact (((Measure.measurePreserving_sub_left volume y).integrable_comp_of_integrable
      hb).const_mul (a y)).mono'
      (hFc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hbound x y)
  · refine (ha.mul_const (∫ z, b z)).mono'
      hFc.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ x, ‖F x y‖ ≤ ∫ x, a y * b (y - x) := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((Measure.measurePreserving_sub_left volume y).integrable_comp_of_integrable
            hb).const_mul (a y)) (Filter.Eventually.of_forall fun x ↦ hbound x y)
      _ = a y * ∫ z, b z := by
          rw [integral_const_mul, integral_sub_left_eq_self b (μ := volume) y]

end IntegrationByPartsAndShift

/-! ### Explicit Schwartz Representation of `(D^β δ_y^k ⧆ φ) ⊛ f` -/

section DeltaTripleConv

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Shifted conjugate projection `z ↦ inner ℂ (φ (z - y)) (e k)` in `𝓢(ℝⁿ, ℂ)`. -/
noncomputable def shiftedConjProj (e : HilbertBasis ℕ ℂ H) (y : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  conjSchwartz ((innerProj (e k) φ).compSubConstCLM ℂ y)

/-- Definitional unfolding of `shiftedConjProj`. -/
theorem shiftedConjProj_def (e : HilbertBasis ℕ ℂ H) (y : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    shiftedConjProj e y k φ = conjSchwartz ((innerProj (e k) φ).compSubConstCLM ℂ y) := by rfl

/-- Pointwise evaluation of `shiftedConjProj`. -/
@[simp, grind =]
theorem shiftedConjProj_apply (e : HilbertBasis ℕ ℂ H) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) (z : EuclideanSpace ℝ (Fin n)) :
    shiftedConjProj e y k φ z = inner ℂ (φ (z - y)) (e k) := by simp [shiftedConjProj_def]

/-- Explicit Schwartz representation of `(δ_y^k ⧆ φ) ⊛ f`. -/
theorem distTripleConv_deltaCoord_eq [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (deltaCoord e y k) φ f =
      embedSchwartz (scalarVecConv (shiftedConjProj e y k φ) f) := by
  ext ψ
  let h := hilbertConv ψ (reflectCLM _ H f)
  have hLHS : distTripleConv (deltaCoord e y k) φ f ψ =
      ∫ z, ∫ w, inner ℂ (f (w - z)) (ψ w) * inner ℂ (e k) (φ (z - y)) := by
    rw [distTripleConv_apply, deltaCoord_apply, scalarVecConv_apply]
    change inner ℂ (e k) (∫ z, h z • φ (-(y - z))) = _
    have hsub : (fun z ↦ h z • φ (-(y - z))) = fun z ↦ h z • φ (z - y) := by ext z; rw [neg_sub]
    rw [hsub, inner_integral_right (e k) (integrable_smul_sub_right h φ y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hgz : h z = ∫ w, inner ℂ (f (w - z)) (ψ w) := by
      simp only [h, hilbertConv_apply, reflectCLM_apply, neg_sub]
    dsimp only; rw [inner_smul_right, hgz, ← integral_mul_const]
  have hRHS : embedSchwartz (scalarVecConv (shiftedConjProj e y k φ) f) ψ =
      ∫ w, ∫ z, inner ℂ (f (w - z)) (ψ w) * inner ℂ (e k) (φ (z - y)) := by
    rw [embedSchwartz_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [scalarVecConv_apply, inner_integral_left (ψ w)
      (integrable_smul_sub_left (shiftedConjProj e y k φ) f w)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp only [shiftedConjProj_apply, inner_smul_left, inner_conj_symm, mul_comm])
  have hint_prod : Integrable (Function.uncurry fun w z : EuclideanSpace ℝ (Fin n) ↦
      inner ℂ (f (w - z)) (ψ w) * inner ℂ (e k) (φ (z - y))) := by
    have hφ : Integrable (fun z ↦ ‖φ (z - y)‖) :=
      (measurePreserving_sub_right volume y).integrable_comp_of_integrable φ.integrable.norm
    rw [Measure.volume_eq_prod (α := EuclideanSpace ℝ (Fin n)) (β := EuclideanSpace ℝ (Fin n))]
    refine ((ψ.integrable.norm.mul_prod hφ).const_mul
      (SchwartzMap.seminorm ℂ 0 0 f * ‖e k‖)).mono'
      ((((f.continuous.comp (continuous_fst.sub continuous_snd)).inner
        (ψ.continuous.comp continuous_fst)).mul (continuous_const.inner
          (φ.continuous.comp (continuous_snd.sub continuous_const))))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨w, z⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, norm_mul]
    calc ‖inner ℂ (f (w - z)) (ψ w)‖ * ‖inner ℂ (e k) (φ (z - y))‖
        ≤ (‖f (w - z)‖ * ‖ψ w‖) * (‖e k‖ * ‖φ (z - y)‖) := mul_le_mul (norm_inner_le_norm _ _)
          (norm_inner_le_norm _ _) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (SchwartzMap.seminorm ℂ 0 0 f * ‖ψ w‖) * (‖e k‖ * ‖φ (z - y)‖) := by
          gcongr; exact SchwartzMap.norm_le_seminorm ℂ f (w - z)
      _ = SchwartzMap.seminorm ℂ 0 0 f * ‖e k‖ * (‖ψ w‖ * ‖φ (z - y)‖) := by ring
  rw [hLHS, hRHS, integral_integral_swap hint_prod]

/-- Change-of-variables pointwise formula for `(δ_y^k ⧆ φ) ⊛ f`. -/
theorem scalarVecConv_shiftedConjProj_eq [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (t : EuclideanSpace ℝ (Fin n)) :
    scalarVecConv (shiftedConjProj e y k φ) f t =
      ∫ z, inner ℂ (φ z) (e k) • f (t - z - y) := by
  rw [scalarVecConv_apply, ← MeasureTheory.integral_add_right_eq_self _ y]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    simp [shiftedConjProj_apply, sub_add_eq_sub_sub])

/-- Explicit Schwartz representation of `(D^β δ_y^k ⧆ φ) ⊛ f`. -/
theorem distTripleConv_distMultiDeriv_deltaCoord_eq [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (φ f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (distMultiDeriv β (deltaCoord e y k)) φ f =
      embedSchwartz (schwartzMultiDeriv β (scalarVecConv (shiftedConjProj e y k φ) f)) := by
  rw [← distMultiDeriv_distTripleConv_eq, distTripleConv_deltaCoord_eq,
    distMultiDeriv_embedSchwartz]

/-- Reflected form of `(D^β δ_y^k ⧆ \tilde φ) ⊛ ψ`. -/
theorem distTripleConv_distMultiDeriv_deltaCoord_reflect_eq [CompleteSpace H]
    (e : HilbertBasis ℕ ℂ H) (β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (distMultiDeriv β (deltaCoord e y k)) (reflectCLM _ H φ) ψ =
      embedSchwartz ((-1 : ℂ) ^ (∑ j : Fin n, β j) •
        scalarVecConv (shiftedConjProj e y k (reflectCLM _ H (schwartzMultiDeriv β φ))) ψ) := by
  rw [← distTripleConv_schwartzMultiDeriv_middle, schwartzMultiDeriv_reflectCLM,
    distTripleConv_smul_middle, distTripleConv_deltaCoord_eq]
  have hc : starRingEnd ℂ ((-1 : ℂ) ^ (∑ j : Fin n, β j)) =
      (-1 : ℂ) ^ (∑ j : Fin n, β j) := by simp
  conv_lhs => rw [← hc]
  rw [← embedSchwartz_smul]

end DeltaTripleConv

/-! ### Convolution Subalgebra `S₂` and Extended Triple Convolutions -/

section SubalgebraS2

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Membership in the convolution subalgebra `S₂`: `(Λ ⧆ g) ⊛ h` lies in `S_H` for all `g, h`. -/
def InConvSubalgebra (Λ : SchwartzDual n H) : Prop :=
  ∀ g h : 𝓢(EuclideanSpace ℝ (Fin n), H),
    ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), H), distTripleConv Λ g h = embedSchwartz s

/-- Definitional unfolding of `InConvSubalgebra`. -/
@[simp]
theorem inConvSubalgebra_iff (Λ : SchwartzDual n H) :
    InConvSubalgebra Λ ↔ ∀ g h : 𝓢(EuclideanSpace ℝ (Fin n), H),
      ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), H), distTripleConv Λ g h = embedSchwartz s := Iff.rfl

/-- Unique Schwartz representative of `distTripleConv Λ g h` for `Λ ∈ S₂`. -/
noncomputable def convSubalgebraElem {Λ : SchwartzDual n H} (hΛ : InConvSubalgebra Λ)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) : 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  Classical.choose (hΛ g h)

/-- `embedSchwartz` of `convSubalgebraElem hΛ g h` recovers `distTripleConv Λ g h`. -/
@[simp]
theorem embedSchwartz_convSubalgebraElem {Λ : SchwartzDual n H} (hΛ : InConvSubalgebra Λ)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz (convSubalgebraElem hΛ g h) = distTripleConv Λ g h :=
  (Classical.choose_spec (hΛ g h)).symm

/-- Characterization of `convSubalgebraElem` via `embedSchwartz`. -/
theorem convSubalgebraElem_eq_iff {Λ : SchwartzDual n H} (hΛ : InConvSubalgebra Λ)
    {g h s : 𝓢(EuclideanSpace ℝ (Fin n), H)} :
    convSubalgebraElem hΛ g h = s ↔ distTripleConv Λ g h = embedSchwartz s :=
  ⟨fun hs ↦ by rw [← hs, embedSchwartz_convSubalgebraElem],
   fun hs ↦ embedSchwartz_injective (by rw [embedSchwartz_convSubalgebraElem, hs])⟩

/-- `0` belongs to `S₂`. -/
theorem InConvSubalgebra.zero : InConvSubalgebra (0 : SchwartzDual n H) := fun _ _ ↦
  ⟨0, by ext φ; simp⟩

/-- `S₂` is closed under addition. -/
theorem InConvSubalgebra.add {Λ₁ Λ₂ : SchwartzDual n H} (h₁ : InConvSubalgebra Λ₁)
    (h₂ : InConvSubalgebra Λ₂) : InConvSubalgebra (Λ₁ + Λ₂) := fun g h ↦
  ⟨convSubalgebraElem h₁ g h + convSubalgebraElem h₂ g h, by
    rw [distTripleConv_add_left, embedSchwartz_add, embedSchwartz_convSubalgebraElem,
      embedSchwartz_convSubalgebraElem]⟩

/-- `S₂` is closed under scalar multiplication. -/
theorem InConvSubalgebra.smul (c : ℂ) {Λ : SchwartzDual n H} (h : InConvSubalgebra Λ) :
    InConvSubalgebra (c • Λ) := fun g h' ↦
  ⟨starRingEnd ℂ c • convSubalgebraElem h g h', by
    rw [distTripleConv_smul_left, embedSchwartz_smul, Complex.conj_conj,
      embedSchwartz_convSubalgebraElem]⟩

/-- `S₂` is closed under finite sums. -/
theorem InConvSubalgebra.sum {ι : Type*} (s : Finset ι) {Λ : ι → SchwartzDual n H}
    (h : ∀ i ∈ s, InConvSubalgebra (Λ i)) : InConvSubalgebra (∑ i ∈ s, Λ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InConvSubalgebra.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- `S₂` is closed under distributional multi-index differentiation. -/
theorem InConvSubalgebra.distMultiDeriv [CompleteSpace H] (α : Fin n → ℕ)
    {Λ : SchwartzDual n H} (h : InConvSubalgebra Λ) : InConvSubalgebra (distMultiDeriv α Λ) :=
  fun g h' ↦ ⟨schwartzMultiDeriv α (convSubalgebraElem h g h'), by
    rw [← distMultiDeriv_distTripleConv_eq, ← embedSchwartz_convSubalgebraElem h g h',
      distMultiDeriv_embedSchwartz]⟩

/-- `convSubalgebraElem` is additive in the distribution argument. -/
theorem convSubalgebraElem_add_left {Λ₁ Λ₂ : SchwartzDual n H} (h₁ : InConvSubalgebra Λ₁)
    (h₂ : InConvSubalgebra Λ₂) (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    convSubalgebraElem (h₁.add h₂) g h =
      convSubalgebraElem h₁ g h + convSubalgebraElem h₂ g h :=
  (convSubalgebraElem_eq_iff _).mpr (by
    rw [distTripleConv_add_left, embedSchwartz_add, embedSchwartz_convSubalgebraElem,
      embedSchwartz_convSubalgebraElem])

/-- `convSubalgebraElem` is conjugate-linear in the distribution argument. -/
theorem convSubalgebraElem_smul_left (c : ℂ) {Λ : SchwartzDual n H} (hΛ : InConvSubalgebra Λ)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    convSubalgebraElem (hΛ.smul c) g h = starRingEnd ℂ c • convSubalgebraElem hΛ g h :=
  (convSubalgebraElem_eq_iff _).mpr (by
    rw [distTripleConv_smul_left, embedSchwartz_smul, Complex.conj_conj,
      embedSchwartz_convSubalgebraElem])

/-- `convSubalgebraElem` preserves finite sums in the distribution argument. -/
theorem convSubalgebraElem_sum_left {ι : Type*} (s : Finset ι) {Λ : ι → SchwartzDual n H}
    (hΛ : ∀ i, InConvSubalgebra (Λ i)) (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    convSubalgebraElem (InConvSubalgebra.sum s fun i _ ↦ hΛ i) g h =
      ∑ i ∈ s, convSubalgebraElem (hΛ i) g h :=
  (convSubalgebraElem_eq_iff _).mpr (by
    rw [distTripleConv_sum_left, embedSchwartz_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (embedSchwartz_convSubalgebraElem _ _ _).symm)

/-- Every Dirac delta distribution `deltaCoord e y k` belongs to `S₂`. -/
theorem deltaCoord_mem_inConvSubalgebra [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) : InConvSubalgebra (deltaCoord (n := n) e y k) :=
  fun g h ↦ ⟨scalarVecConv (shiftedConjProj e y k g) h, distTripleConv_deltaCoord_eq e y k g h⟩

/-- Explicit representative of `(δ_y^k ⧆ g) ⊛ h` in `S₂`. -/
theorem convSubalgebraElem_deltaCoord_eq [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e y k) g h =
      scalarVecConv (shiftedConjProj e y k g) h :=
  (convSubalgebraElem_eq_iff _).mpr (distTripleConv_deltaCoord_eq e y k g h)

/-- Every derivative `distMultiDeriv β (deltaCoord e y k)` belongs to `S₂`. -/
theorem distMultiDeriv_deltaCoord_mem_inConvSubalgebra [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    InConvSubalgebra (distMultiDeriv (n := n) β (deltaCoord e y k)) :=
  (deltaCoord_mem_inConvSubalgebra e y k).distMultiDeriv β

/-- Every finite linear combination `∑ β ∈ s, c β • D^β δ_y^k` belongs to `S₂`. -/
theorem deltaDerivSum_mem_inConvSubalgebra [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    InConvSubalgebra (∑ β ∈ s, c β • distMultiDeriv (n := n) β (deltaCoord e y k)) :=
  InConvSubalgebra.sum s fun β _ ↦
    (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e β y k).smul (c β)

/-- Fourier duality between `S₂` and `S₁`: `Λ ∈ S₂ ↔ 𝓕 Λ ∈ S₁`. -/
theorem inConvSubalgebra_iff_fourier_inProdSubalgebra [CompleteSpace H] (Λ : SchwartzDual n H) :
    InConvSubalgebra Λ ↔ InProdSubalgebra (distFourier Λ) := by
  constructor
  · intro hΛ; rw [inProdSubalgebra_iff]; intro G H_s
    obtain ⟨s, hs⟩ := hΛ (𝓕⁻ G) (𝓕⁻ H_s)
    exact ⟨𝓕 s, by simpa only [distFourier_distTripleConv, FourierTransform.fourier_fourierInv_eq,
      distFourier_embedSchwartz] using congrArg distFourier hs⟩
  · intro hF; rw [inProdSubalgebra_iff] at hF; intro g h
    obtain ⟨s, hs⟩ := hF (𝓕 g) (𝓕 h)
    refine ⟨𝓕⁻ s, ?_⟩
    have hconv : distFourier (distTripleConv Λ g h) = distFourier (embedSchwartz (𝓕⁻ s)) := by
      rw [distFourier_distTripleConv, hs, distFourier_embedSchwartz,
        FourierTransform.fourier_fourierInv_eq]
    simpa only [distFourierInv_distFourier] using congrArg distFourierInv hconv

/-- Membership in `S₂` from `InProdSubalgebra (distFourier Λ)`. -/
theorem InConvSubalgebra.of_fourier_inProdSubalgebra [CompleteSpace H] {Λ : SchwartzDual n H}
    (h : InProdSubalgebra (distFourier Λ)) : InConvSubalgebra Λ :=
  (inConvSubalgebra_iff_fourier_inProdSubalgebra Λ).mpr h

private theorem continuous_of_embedSchwartz_continuous [CompleteSpace H]
    (T : 𝓢(EuclideanSpace ℝ (Fin n), H) →ₗ[ℝ] 𝓢(EuclideanSpace ℝ (Fin n), H))
    (hT : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), H), Continuous fun f ↦ embedSchwartz (T f) ψ) :
    Continuous T := by
  have : IsFrechetSpace ℝ 𝓢(EuclideanSpace ℝ (Fin n), H) := SchwartzMap.isFrechetSpace
  let ev : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℝ] ℂ :=
    fun ψ ↦ Complex.conjCLE.toContinuousLinearMap.comp ((embedSchwartz ψ).restrictScalars ℝ)
  have hev : ∀ s ψ : 𝓢(EuclideanSpace ℝ (Fin n), H), ev ψ s = embedSchwartz s ψ := fun s ψ ↦ by
    change starRingEnd ℂ (∫ x, inner ℂ (ψ x) (s x)) = ∫ x, inner ℂ (s x) (ψ x)
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ inner_conj_symm _ _)
  have hinj : Function.Injective (fun s ψ ↦ ev ψ s) := fun s₁ s₂ h ↦
    embedSchwartz_injective (by ext ψ; simpa only [← hev] using congrFun h ψ)
  exact IsFrechetSpace.continuous_of_pointwise_coord_continuous (𝕜 := ℝ) ev hinj T fun ψ ↦ by
    simpa only [hev] using hT ψ

private theorem continuous_hilbertConv_right (ξ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    Continuous (fun f : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ hilbertConv ξ (reflectCLM _ H f)) := by
  have hEq : (fun f : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ hilbertConv ξ (reflectCLM _ H f)) =
      fun f ↦ 𝓕⁻ ((SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap)
        (hilbertProdLeftCLM (reflectCLM _ H (𝓕 ξ)) (𝓕 f))) := by
    ext f x; rw [hilbertConv_def, fourier_reflectCLM]
    congr 2; ext y; simp [hilbertProd_apply, inner_conj_symm]
  rw [hEq]
  exact (FourierTransform.fourierInvCLM ℂ _).continuous.comp
    ((SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap).continuous.comp
      ((hilbertProdLeftCLM (reflectCLM _ H (𝓕 ξ))).continuous.comp
        (FourierTransform.fourierCLM ℂ _).continuous))

private theorem convSubalgebraElem_reflect_add {Δ : SchwartzDual n H} (hΔ : InConvSubalgebra Δ)
    (φ₁ φ₂ ψ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    convSubalgebraElem hΔ (reflectCLM _ H (φ₁ + φ₂)) ψ =
      convSubalgebraElem hΔ (reflectCLM _ H φ₁) ψ +
        convSubalgebraElem hΔ (reflectCLM _ H φ₂) ψ :=
  (convSubalgebraElem_eq_iff _).mpr (by
    rw [map_add, distTripleConv_add_middle, embedSchwartz_add,
      embedSchwartz_convSubalgebraElem, embedSchwartz_convSubalgebraElem])

private theorem convSubalgebraElem_reflect_smul {Δ : SchwartzDual n H} (hΔ : InConvSubalgebra Δ)
    (c : ℂ) (φ ψ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    convSubalgebraElem hΔ (reflectCLM _ H (c • φ)) ψ =
      starRingEnd ℂ c • convSubalgebraElem hΔ (reflectCLM _ H φ) ψ :=
  (convSubalgebraElem_eq_iff _).mpr (by
    rw [map_smul, distTripleConv_smul_middle, embedSchwartz_smul, Complex.conj_conj,
      embedSchwartz_convSubalgebraElem])

private noncomputable def convSubalgebraElemRightCLM [CompleteSpace H] {Δ' : SchwartzDual n H}
    (hΔ' : InConvSubalgebra Δ') (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  let L : 𝓢(EuclideanSpace ℝ (Fin n), H) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    { toFun := fun f ↦ convSubalgebraElem hΔ' g f
      map_add' := fun f₁ f₂ ↦ (convSubalgebraElem_eq_iff _).mpr (by
        rw [distTripleConv_add_right, embedSchwartz_add, embedSchwartz_convSubalgebraElem,
          embedSchwartz_convSubalgebraElem])
      map_smul' := fun c f ↦ (convSubalgebraElem_eq_iff _).mpr (by
        rw [RingHom.id_apply, distTripleConv_smul_right, embedSchwartz_smul,
          embedSchwartz_convSubalgebraElem]) }
  { toLinearMap := L
    cont := continuous_of_embedSchwartz_continuous (L.restrictScalars ℝ) fun ψ ↦ by
      have hEq : (fun f ↦ embedSchwartz (L f) ψ) = fun f ↦
          Δ' (scalarVecConvLeftCLM (reflectCLM _ H g) (hilbertConv ψ (reflectCLM _ H f))) := by
        ext f; simp [L, distTripleConv_apply]
      change Continuous (fun f ↦ embedSchwartz (L f) ψ)
      rw [hEq]
      exact Δ'.continuous.comp
        ((scalarVecConvLeftCLM _).continuous.comp (continuous_hilbertConv_right ψ)) }

private noncomputable def convSubalgebraElemLeftCLM [CompleteSpace H] {Δ' : SchwartzDual n H}
    (hΔ' : InConvSubalgebra Δ') (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  let L : 𝓢(EuclideanSpace ℝ (Fin n), H) →ₗ[ℝ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    { toFun := fun f ↦ convSubalgebraElem hΔ' (reflectCLM _ H f) φ
      map_add' := fun f₁ f₂ ↦ convSubalgebraElem_reflect_add hΔ' f₁ f₂ φ
      map_smul' := fun r f ↦ by
        change convSubalgebraElem hΔ' (reflectCLM _ H ((r : ℂ) • f)) φ =
          (r : ℂ) • convSubalgebraElem hΔ' (reflectCLM _ H f) φ
        rw [convSubalgebraElem_reflect_smul, Complex.conj_ofReal] }
  { toLinearMap := L
    cont := continuous_of_embedSchwartz_continuous L fun ψ ↦ by
      have hEq : (fun f ↦ embedSchwartz (L f) ψ) = fun f ↦
          Δ' (scalarVecConvRightCLM (hilbertConv ψ (reflectCLM _ H φ)) f) := by
        ext f; simp [L, distTripleConv_apply]
      change Continuous (fun f ↦ embedSchwartz (L f) ψ)
      rw [hEq]
      exact Δ'.continuous.comp (scalarVecConvRightCLM _).continuous }

/-- Extended triple convolution `(Δ ⊛ f) ⧆ Δ'` for `Δ' ∈ S₂`. -/
noncomputable def distConvTripleOp [CompleteSpace H] (Δ : SchwartzDual n H)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) {Δ' : SchwartzDual n H} (hΔ' : InConvSubalgebra Δ') :
    SchwartzDual n H :=
  Δ.comp (convSubalgebraElemRightCLM hΔ' (reflectCLM _ H f))

/-- Evaluation of `distConvTripleOp Δ f hΔ'` on `φ`. -/
@[simp]
theorem distConvTripleOp_apply [CompleteSpace H] (Δ : SchwartzDual n H)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) {Δ' : SchwartzDual n H} (hΔ' : InConvSubalgebra Δ')
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distConvTripleOp Δ f hΔ' φ = Δ (convSubalgebraElem hΔ' (reflectCLM _ H f) φ) := by rfl

/-- Distributional triple convolution `(Δ ⊛ Δ₁) ⧆ Δ₂` when `(Δ₁ ⊛ φ) ⧆ Δ₂` lies in `S_H`
for all `φ ∈ S_H`. -/
noncomputable def distConvTripleOpDist [CompleteSpace H] (Δ Δ₁ : SchwartzDual n H)
    {Δ₂ : SchwartzDual n H} (hΔ₂ : InConvSubalgebra Δ₂)
    (hrepr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), H),
      ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), H), distConvTripleOp Δ₁ φ hΔ₂ = embedSchwartz s) :
    SchwartzDual n H :=
  let L : 𝓢(EuclideanSpace ℝ (Fin n), H) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    { toFun := fun φ ↦ Classical.choose (hrepr φ)
      map_add' := fun φ₁ φ₂ ↦ embedSchwartz_injective (by
        rw [embedSchwartz_add, ← Classical.choose_spec (hrepr (φ₁ + φ₂)),
          ← Classical.choose_spec (hrepr φ₁), ← Classical.choose_spec (hrepr φ₂)]
        ext ψ
        rw [add_apply, distConvTripleOp_apply, distConvTripleOp_apply,
          convSubalgebraElem_reflect_add hΔ₂ φ₁ φ₂ ψ, map_add]; rfl)
      map_smul' := fun c φ ↦ embedSchwartz_injective (by
        rw [RingHom.id_apply, embedSchwartz_smul, ← Classical.choose_spec (hrepr (c • φ)),
          ← Classical.choose_spec (hrepr φ)]
        ext ψ
        rw [smul_apply, smul_eq_mul, distConvTripleOp_apply,
          convSubalgebraElem_reflect_smul hΔ₂ c φ ψ, map_smul, smul_eq_mul]; rfl) }
  Δ.comp
    { toLinearMap := L
      cont := continuous_of_embedSchwartz_continuous (L.restrictScalars ℝ) fun ψ ↦ by
        have hEq : (fun φ ↦ embedSchwartz (L φ) ψ) =
            fun φ ↦ Δ₁ (convSubalgebraElemLeftCLM hΔ₂ ψ φ) := by
          ext φ; change embedSchwartz (Classical.choose (hrepr φ)) ψ = _
          rw [← Classical.choose_spec (hrepr φ), distConvTripleOp_apply]; rfl
        change Continuous (fun φ ↦ embedSchwartz (L φ) ψ)
        rw [hEq]; exact Δ₁.continuous.comp (convSubalgebraElemLeftCLM hΔ₂ ψ).continuous }

/-- Evaluation of `distConvTripleOpDist` given an explicit Schwartz representative `s`. -/
theorem distConvTripleOpDist_apply_eq [CompleteSpace H] (Δ Δ₁ : SchwartzDual n H)
    {Δ₂ : SchwartzDual n H} (hΔ₂ : InConvSubalgebra Δ₂)
    (hrepr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), H),
      ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), H), distConvTripleOp Δ₁ φ hΔ₂ = embedSchwartz s)
    {φ s : 𝓢(EuclideanSpace ℝ (Fin n), H)} (hs : distConvTripleOp Δ₁ φ hΔ₂ = embedSchwartz s) :
    distConvTripleOpDist Δ Δ₁ hΔ₂ hrepr φ = Δ s := by
  change Δ (Classical.choose (hrepr φ)) = Δ s
  congr 1; exact embedSchwartz_injective (by rw [← Classical.choose_spec (hrepr φ), hs])

end SubalgebraS2

/-! ### Proposition `pro: delta derivative` and Delta-Sum Composition -/

section ProDeltaDerivative

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Schwartz representative of `(δ_0^k ⊛ φ) ⧆ D^β δ_y^k`, evaluating at `z` to
`(-1)^{|β|} inner ℂ (e k) (D^β φ (y + z)) • e k`. -/
noncomputable def deltaZeroConvDeriv (e : HilbertBasis ℕ ℂ H) (β : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) :=
  ((-1 : ℂ) ^ (∑ j : Fin n, β j)) •
    tensorVec (shiftLeftSchwartz y (innerProj (e k) (schwartzMultiDeriv β φ))) (e k)

/-- Definitional unfolding of `deltaZeroConvDeriv`. -/
theorem deltaZeroConvDeriv_def (e : HilbertBasis ℕ ℂ H) (β : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    deltaZeroConvDeriv e β y k φ = ((-1 : ℂ) ^ (∑ j : Fin n, β j)) •
      tensorVec (shiftLeftSchwartz y (innerProj (e k) (schwartzMultiDeriv β φ))) (e k) := by
  rfl

/-- Pointwise evaluation of `deltaZeroConvDeriv`. -/
@[simp, grind =]
theorem deltaZeroConvDeriv_apply (e : HilbertBasis ℕ ℂ H) (β : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (z : EuclideanSpace ℝ (Fin n)) :
    deltaZeroConvDeriv e β y k φ z =
      (-1 : ℂ) ^ (∑ j : Fin n, β j) • (inner ℂ (e k) (schwartzMultiDeriv β φ (y + z)) • e k) := by
  simp [deltaZeroConvDeriv_def, add_comm]

/-- Explicit representation `(δ_0^k ⊛ φ) ⧆ D^β δ_y^k = deltaZeroConvDeriv e β y k φ`. -/
theorem distConvTripleOp_deltaZero_deriv [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distConvTripleOp (deltaCoord e 0 k) φ
        (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e β y k) =
      embedSchwartz (deltaZeroConvDeriv e β y k φ) := by
  ext ψ
  have hrepr : convSubalgebraElem (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e β y k)
        (reflectCLM _ H φ) ψ =
      (-1 : ℂ) ^ (∑ j : Fin n, β j) •
        scalarVecConv (shiftedConjProj e y k (reflectCLM _ H (schwartzMultiDeriv β φ))) ψ :=
    (convSubalgebraElem_eq_iff _).mpr
      (distTripleConv_distMultiDeriv_deltaCoord_reflect_eq e β y k φ ψ)
  rw [distConvTripleOp_apply, hrepr, deltaCoord_apply, smul_apply, scalarVecConv_apply,
    embedSchwartz_apply, inner_smul_right,
    inner_integral_right (e k) (integrable_smul_sub_left _ ψ 0)]
  simp only [shiftedConjProj_apply, reflectCLM_apply, zero_sub, neg_sub, inner_smul_right]
  rw [← integral_neg_eq_self (μ := volume) _, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  simp only [deltaZeroConvDeriv_apply, inner_smul_left, inner_conj_symm, map_pow, map_neg,
    map_one, sub_neg_eq_add, neg_neg]

/-- Base case `(δ_0^k ⊛ ψ₁) ⧆ δ_y^k = (z ↦ ⟨ψ₁ (z + y), e_k⟩ e_k)`. -/
theorem conv_delta_zero_apply [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distConvTripleOp (deltaCoord e 0 k) ψ₁ (deltaCoord_mem_inConvSubalgebra e y k) =
      embedSchwartz (deltaZeroConvDeriv e 0 y k ψ₁) := by
  ext φ
  have heq : convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e y k) (reflectCLM _ H ψ₁) φ =
      convSubalgebraElem (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e 0 y k)
        (reflectCLM _ H ψ₁) φ :=
    embedSchwartz_injective (by simp [distMultiDeriv_zero])
  simpa only [distConvTripleOp_apply, heq] using
    congrArg (fun Λ : SchwartzDual n H ↦ Λ φ) (distConvTripleOp_deltaZero_deriv e 0 y k ψ₁)

/-- Reflected derivative case `(D^α δ_x^k ⊛ δ_0^k) ⧆ \tilde ψ₁`. -/
theorem conv_distMultiDeriv_delta_zero [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distConvTripleOp (deltaCoord e 0 k) (reflectCLM _ H ψ₁)
        (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e α x k) =
      embedSchwartz (deltaZeroConvDeriv e α x k (reflectCLM _ H ψ₁)) :=
  distConvTripleOp_deltaZero_deriv e α x k (reflectCLM _ H ψ₁)

/-- Convolution `(D^α δ_x^k ⊛ D^β δ_y^k) ⧆ δ_0^k` as an element of `S_H'`. -/
noncomputable def deltaConvDeltaDeriv [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (α : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) (β : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) : SchwartzDual n H :=
  distConvTripleOpDist (distMultiDeriv α (deltaCoord e x k)) (deltaCoord e 0 k)
    (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e β y k)
    fun φ ↦ ⟨deltaZeroConvDeriv e β y k φ, distConvTripleOp_deltaZero_deriv e β y k φ⟩

/-- Definitional evaluation of `deltaConvDeltaDeriv`. -/
@[simp]
theorem deltaConvDeltaDeriv_apply [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (α : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    deltaConvDeltaDeriv e α x β y k φ =
      distMultiDeriv α (deltaCoord e x k) (deltaZeroConvDeriv e β y k φ) :=
  distConvTripleOpDist_apply_eq _ _ _ _ (distConvTripleOp_deltaZero_deriv e β y k φ)

private theorem schwartzMultiDeriv_deltaZeroConvDeriv (e : HilbertBasis ℕ ℂ H)
    (α β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    schwartzMultiDeriv α (deltaZeroConvDeriv e β y k φ) = ((-1 : ℂ) ^ (∑ j : Fin n, β j)) •
      tensorVec (shiftLeftSchwartz y (innerProj (e k) (schwartzMultiDeriv (α + β) φ))) (e k) := by
  rw [deltaZeroConvDeriv_def, shiftLeftSchwartz_def, map_smul, schwartzMultiDeriv_tensorVec,
    SchwartzMap.multiIndexDeriv_compSubConstCLM, schwartzMultiDeriv_innerProj,
    ← ContinuousLinearMap.comp_apply, ← schwartzMultiDeriv_add, ← shiftLeftSchwartz_def]

/-- Composition of Dirac delta derivatives:
`(D^α δ_x^k ⊛ D^β δ_y^k) ⧆ δ_0^k = D^{α + β} δ_{x + y}^k`. -/
theorem pro_delta_derivative [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (α : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    deltaConvDeltaDeriv e α x β y k = distMultiDeriv (α + β) (deltaCoord e (x + y) k) := by
  have hek : inner ℂ (e k) (e k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num
  ext φ
  rw [deltaConvDeltaDeriv_apply, distMultiDeriv_deltaCoord, schwartzMultiDeriv_deltaZeroConvDeriv,
    smul_apply, tensorVec_apply, shiftLeftSchwartz_apply, innerProj_apply, inner_smul_right,
    inner_smul_right, hek, mul_one, distMultiDeriv_deltaCoord, add_comm x y]
  simp only [Pi.add_apply, Finset.sum_add_distrib, pow_add, mul_assoc]

/-- Specialization `(δ_x^k ⊛ δ_y^k) ⧆ δ_0^k = δ_{x + y}^k`. -/
theorem deltaConvDelta [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (x y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    deltaConvDeltaDeriv e 0 x 0 y k = deltaCoord e (x + y) k := by
  rw [pro_delta_derivative, add_zero, distMultiDeriv_zero]

/-- General `(Δ₁ ⊛ Δ₂) ⧆ δ_0^k` convolution operation on `S_H'` when `(δ_0^k ⊛ φ) ⧆ Δ₂` lies in
`S_H` for all `φ`. -/
noncomputable def convDeltaZeroOp [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (k : ℕ)
    (Δ₁ : SchwartzDual n H) {Δ₂ : SchwartzDual n H} (hΔ₂ : InConvSubalgebra Δ₂)
    (hrepr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), H),
      ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), H),
        distConvTripleOp (deltaCoord e 0 k) φ hΔ₂ = embedSchwartz s) : SchwartzDual n H :=
  distConvTripleOpDist Δ₁ (deltaCoord e 0 k) hΔ₂ hrepr

/-- Evaluation of `convDeltaZeroOp` given a Schwartz representative `s` of `(δ_0^k ⊛ φ) ⧆ Δ₂`. -/
theorem convDeltaZeroOp_apply_eq [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (k : ℕ)
    (Δ₁ : SchwartzDual n H) {Δ₂ : SchwartzDual n H} (hΔ₂ : InConvSubalgebra Δ₂)
    (hrepr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), H),
      ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), H),
        distConvTripleOp (deltaCoord e 0 k) φ hΔ₂ = embedSchwartz s)
    {φ s : 𝓢(EuclideanSpace ℝ (Fin n), H)}
    (hs : distConvTripleOp (deltaCoord e 0 k) φ hΔ₂ = embedSchwartz s) :
    convDeltaZeroOp e k Δ₁ hΔ₂ hrepr φ = Δ₁ s :=
  distConvTripleOpDist_apply_eq Δ₁ (deltaCoord e 0 k) hΔ₂ hrepr hs

/-- Representation `(δ_0^k ⊛ φ) ⧆ (∑ β ∈ s, c β • D^β δ_y^k) ∈ S_H`. -/
theorem distConvTripleOp_deltaZero_sum [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distConvTripleOp (deltaCoord e 0 k) φ (deltaDerivSum_mem_inConvSubalgebra e s c y k) =
      embedSchwartz (∑ β ∈ s, c β • deltaZeroConvDeriv e β y k φ) := by
  ext ψ
  rw [distConvTripleOp_apply, convSubalgebraElem_sum_left s (fun β ↦
      (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e β y k).smul (c β)),
    map_sum, embedSchwartz_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [convSubalgebraElem_smul_left (c β) (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e β y k),
    map_smul, embedSchwartz_smul, ← distConvTripleOp_apply (deltaCoord e 0 k) φ
      (distMultiDeriv_deltaCoord_mem_inConvSubalgebra e β y k),
    distConvTripleOp_deltaZero_deriv]; rfl

/-- `(Δ₁ ⊛ Δ₂) ⧆ δ_0^k` for arbitrary finite linear combinations of `D^α δ_x^k` and
`D^β δ_y^k`. -/
theorem convDeltaZeroOp_deltaSum_eq [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (s₁ s₂ : Finset (Fin n → ℕ)) (c₁ c₂ : (Fin n → ℕ) → ℂ) (x y : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    convDeltaZeroOp e k (∑ α ∈ s₁, c₁ α • distMultiDeriv α (deltaCoord e x k))
        (deltaDerivSum_mem_inConvSubalgebra e s₂ c₂ y k)
        (fun φ ↦ ⟨∑ β ∈ s₂, c₂ β • deltaZeroConvDeriv e β y k φ,
          distConvTripleOp_deltaZero_sum e s₂ c₂ y k φ⟩) =
      ∑ α ∈ s₁, ∑ β ∈ s₂, (c₁ α * c₂ β) • distMultiDeriv (α + β) (deltaCoord e (x + y) k) := by
  ext φ
  rw [convDeltaZeroOp_apply_eq _ _ _ _ _ (distConvTripleOp_deltaZero_sum e s₂ c₂ y k φ)]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h := congrArg (fun Λ : SchwartzDual n H ↦ Λ φ) (pro_delta_derivative e α x β y k)
  rw [deltaConvDeltaDeriv_apply] at h; rw [map_smul, smul_eq_mul, h]; ring

end ProDeltaDerivative

/-! ### Section 2 Associativity Identities -/

section AssociativityEquations

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Triple convolution associativity for Dirac deltas:
`(((δ_x^k ⊛ δ_y^k) ⧆ δ_0^k) ⧆ ψ₁) ⊛ ψ₂ = (δ_x^k ⧆ ((δ_y^k ⊛ δ_0^k) ⧆ \tilde ψ₁)\tilde) ⊛ ψ₂`. -/
theorem eq_conv_asso_1 [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (x y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (deltaConvDeltaDeriv e 0 x 0 y k) ψ₁ ψ₂ =
      distTripleConv (deltaCoord e x k)
        (reflectCLM _ H (deltaZeroConvDeriv e 0 y k (reflectCLM _ H ψ₁))) ψ₂ := by
  have hek : inner ℂ (e k) (e k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num
  rw [deltaConvDelta, distTripleConv_deltaCoord_eq, distTripleConv_deltaCoord_eq]
  congr 2; ext z
  simp only [shiftedConjProj_apply, reflectCLM_apply, deltaZeroConvDeriv_apply, Pi.zero_apply,
    Finset.sum_const_zero, pow_zero, one_smul, schwartzMultiDeriv_zero,
    ContinuousLinearMap.id_apply, inner_smul_left, inner_conj_symm, hek, mul_one]
  congr 2; abel

/-- First mixed associativity identity:
`(δ_y^k ⧆ ((δ_0^k ⧆ ψ₁) ⊛ f₁)) ⊛ f₂ = ((((δ_y^k ⊛ δ_0^k) ⧆ \tilde ψ₁)\tilde) * f₁) ⊙ f₂`. -/
theorem eq_conv_asso_2 [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (y : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ψ₁ f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (deltaCoord e y k)
        (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e 0 k) ψ₁ f₁) f₂ =
      embedSchwartz (scalarVecConv (hilbertConv
        (reflectCLM _ H (deltaZeroConvDeriv e 0 y k (reflectCLM _ H ψ₁))) f₁) f₂) := by
  rw [convSubalgebraElem_deltaCoord_eq, distTripleConv_deltaCoord_eq]
  congr 2; ext z
  rw [shiftedConjProj_apply, scalarVecConv_apply, hilbertConv_apply,
    inner_integral_left (e k) (integrable_smul_sub_left (shiftedConjProj e 0 k ψ₁) f₁ (z - y))]
  simp only [shiftedConjProj_apply, sub_zero, inner_smul_left, inner_conj_symm, reflectCLM_apply,
    deltaZeroConvDeriv_apply, Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_smul,
    schwartzMultiDeriv_zero, ContinuousLinearMap.id_apply, inner_smul_right]
  conv_rhs => rw [← MeasureTheory.integral_add_right_eq_self _ y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [show -(y + -(u + y)) = u by abel, show z - (u + y) = z - y - u by abel]

/-- Derivative associativity identity:
`(D^α δ_x^k ⧆ ((δ_0^k ⧆ ψ₁) ⊛ f₁)) ⊛ f₂ = ((((D^α δ_x^k ⊛ δ_0^k) ⧆ \tilde ψ₁)\tilde) * f₁) ⊙ f₂`. -/
theorem eq_conv_asso_3 [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (α : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ψ₁ f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (distMultiDeriv α (deltaCoord e x k))
        (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e 0 k) ψ₁ f₁) f₂ =
      embedSchwartz (scalarVecConv (hilbertConv
        (reflectCLM _ H (deltaZeroConvDeriv e α x k (reflectCLM _ H ψ₁))) f₁) f₂) := by
  rw [← distMultiDeriv_distTripleConv_eq, eq_conv_asso_2, distMultiDeriv_embedSchwartz,
    schwartzMultiDeriv_scalarVecConv_left]
  congr 2; rw [schwartzMultiDeriv_hilbertConv_left, schwartzMultiDeriv_reflectCLM, ← map_smul]
  congr 2; rw [schwartzMultiDeriv_deltaZeroConvDeriv, add_zero, deltaZeroConvDeriv_def]; simp

/-- Derivative-delta composition associativity identity:
`(D^α δ_x^k ⧆ ((D^β δ_y^k ⊛ δ_0^k) ⧆ \tilde f₁)\tilde) ⊛ f₂ =
  (((D^α δ_x^k ⊛ D^β δ_y^k) ⧆ δ_0^k) ⧆ f₁) ⊛ f₂`. -/
theorem eq_conv_asso_4 [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (α : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (β : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (distMultiDeriv α (deltaCoord e x k))
        (reflectCLM _ H (deltaZeroConvDeriv e β y k (reflectCLM _ H f₁))) f₂ =
      distTripleConv (deltaConvDeltaDeriv e α x β y k) f₁ f₂ := by
  have hmid : reflectCLM _ H (deltaZeroConvDeriv e β y k (reflectCLM _ H f₁)) =
      schwartzMultiDeriv β (reflectCLM _ H (deltaZeroConvDeriv e 0 y k (reflectCLM _ H f₁))) := by
    have h1 : deltaZeroConvDeriv e β y k (reflectCLM _ H f₁) = (-1 : ℂ) ^ (∑ j : Fin n, β j) •
        schwartzMultiDeriv β (deltaZeroConvDeriv e 0 y k (reflectCLM _ H f₁)) := by
      rw [schwartzMultiDeriv_deltaZeroConvDeriv, add_zero, deltaZeroConvDeriv_def]; simp
    rw [h1, map_smul, schwartzMultiDeriv_reflectCLM]
  rw [hmid, distTripleConv_schwartzMultiDeriv_middle, ← distMultiDeriv_add, add_comm β α,
    distMultiDeriv_add, ← distMultiDeriv_distTripleConv_eq, ← distMultiDeriv_distTripleConv_eq,
    ← eq_conv_asso_1, deltaConvDelta, distMultiDeriv_distTripleConv_eq,
    distMultiDeriv_distTripleConv_eq, ← distMultiDeriv_add, pro_delta_derivative]

end AssociativityEquations

/-! ### Step 4 and Step 6 Convolution Identities -/

section Step4AndStep6

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem isOrthoTo_deltaSum (e : HilbertBasis ℕ ℂ H) (s : Finset (Fin n → ℕ))
    (c : (Fin n → ℕ) → ℂ) (x : EuclideanSpace ℝ (Fin n)) {k l : ℕ} (hlk : l ≠ k) :
    IsOrthoTo (∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e x k)) (e l) := fun φ ↦ by
  simp only [sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun α _ ↦ by
    rw [distMultiDeriv_isOrthoTo α (isOrthoTo_deltaCoord e x hlk) φ, mul_zero]

/-- `(Δ ⊛ δ_0^k) ⧆ δ_0^k = Δ` for any `Δ ∈ S_H'` orthogonal to `e l` (`l ≠ k`). -/
theorem convDeltaZeroOp_delta_zero_self_of_isOrthoTo [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    {k : ℕ} {Δ : SchwartzDual n H} (hΔ : ∀ l, l ≠ k → IsOrthoTo Δ (e l)) :
    convDeltaZeroOp e k Δ (deltaCoord_mem_inConvSubalgebra e 0 k)
        (fun φ ↦ ⟨deltaZeroConvDeriv e 0 0 k φ, conv_delta_zero_apply e 0 k φ⟩) = Δ := by
  ext φ; rw [convDeltaZeroOp_apply_eq _ _ _ _ _ (conv_delta_zero_apply e 0 k φ)]
  have h0 : deltaZeroConvDeriv e 0 0 k φ = tensorVec (innerProj (e k) φ) (e k) := by ext z; simp
  rw [h0]; exact (apply_eq_apply_proj_of_isOrthoTo e hΔ φ).symm

/-- For `Δ = ∑ α ∈ s, c α • D^α δ_x^k`, `(Δ ⊛ δ_0^k) ⧆ δ_0^k = Δ`. -/
theorem delta_sum_conv_delta_zero_self [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    convDeltaZeroOp e k (∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e x k))
        (deltaCoord_mem_inConvSubalgebra e 0 k)
        (fun φ ↦ ⟨deltaZeroConvDeriv e 0 0 k φ, conv_delta_zero_apply e 0 k φ⟩) =
      ∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e x k) :=
  convDeltaZeroOp_delta_zero_self_of_isOrthoTo e fun _ hlk ↦ isOrthoTo_deltaSum e s c x hlk

private theorem tensorVec_innerProj_scalarVecConv [CompleteSpace H] (u : H)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    tensorVec (innerProj u (scalarVecConv h g)) u =
      scalarVecConv h (tensorVec (innerProj u g) u) := by
  ext t; simp only [tensorVec_apply, innerProj_apply, scalarVecConv_apply]
  rw [inner_integral_right u (integrable_smul_sub_left h g t), ← integral_smul_const]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun z ↦ by simp [inner_smul_right, smul_smul])

/-- Projection invariance under orthogonal complement vanishing: if `Δ ⊥ e l` for all `l ≠ k`,
then `(Δ ⧆ ψ₁) ⊛ ψ₂ = (Δ ⧆ (⟨ψ₁, e_k⟩ e_k)) ⊛ ψ₂`. -/
theorem distTripleConv_eq_proj_of_isOrthoTo [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    {k : ℕ} {Δ : SchwartzDual n H} (hΔ : ∀ l, l ≠ k → IsOrthoTo Δ (e l))
    (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Δ ψ₁ ψ₂ = distTripleConv Δ (tensorVec (innerProj (e k) ψ₁) (e k)) ψ₂ := by
  ext φ; rw [distTripleConv_apply, distTripleConv_apply, apply_eq_apply_proj_of_isOrthoTo e hΔ,
    tensorVec_innerProj_scalarVecConv]; congr 2

/-- Associativity projection identity for `Δ = ∑ α ∈ s, c α • D^α δ_x^k`:
`(Δ ⧆ ψ₁) ⊛ ψ₂ = (Δ ⧆ ((δ_0^k ⊛ ψ₁) ⧆ δ_0^k)) ⊛ ψ₂`. -/
theorem eq_conv_asso_step4 [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e x k)) ψ₁ ψ₂ =
      distTripleConv (∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e x k))
        (tensorVec (innerProj (e k) ψ₁) (e k)) ψ₂ :=
  distTripleConv_eq_proj_of_isOrthoTo e (fun _ hlk ↦ isOrthoTo_deltaSum e s c x hlk) ψ₁ ψ₂

private theorem distTripleConv_constDist_apply [CompleteSpace H] (u : H)
    (g h φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (constDist u) g h φ =
      (∫ y, inner ℂ u (g y)) * ∫ v, inner ℂ (∫ w, h w) (φ v) := by
  let η := hilbertConv φ (reflectCLM _ H h)
  have hint_prod₁ : Integrable (Function.uncurry fun x w : EuclideanSpace ℝ (Fin n) ↦
      η w * inner ℂ u (g (w - x))) :=
    integrable_prod_of_bound_sub
      ((η.continuous.comp continuous_snd).mul
        (continuous_const.inner (g.continuous.comp (continuous_snd.sub continuous_fst))))
      (η.integrable.norm.mul_const ‖u‖) g.integrable.norm fun x w ↦ by
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  have hint_prod₂ : Integrable (Function.uncurry fun w v : EuclideanSpace ℝ (Fin n) ↦
      inner ℂ (h (v - w)) (φ v)) :=
    integrable_prod_of_bound_sub
      ((h.continuous.comp (continuous_snd.sub continuous_fst)).inner
        (φ.continuous.comp continuous_snd))
      φ.integrable.norm h.integrable.norm fun _ _ ↦
        (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  have hη : ∫ w, η w = ∫ v, inner ℂ (∫ w, h w) (φ v) := by
    have h1 : ∀ w, η w = ∫ v, inner ℂ (h (v - w)) (φ v) := fun w ↦ by
      simp only [η, hilbertConv_apply, reflectCLM_apply, neg_sub]
    simp_rw [h1]; rw [integral_integral_swap hint_prod₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [integral_sub_left_eq_self (fun w ↦ inner ℂ (h w) (φ v)) (μ := volume) v,
      inner_integral_left (φ v) h.integrable]
  have hL : ∫ x, inner ℂ u (scalarVecConv η (reflectCLM _ H g) x) =
      ∫ x, ∫ w, η w * inner ℂ u (g (w - x)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [scalarVecConv_apply]
    have hsub : (fun w ↦ η w • (reflectCLM _ H g) (x - w)) = fun w ↦ η w • g (w - x) := by
      ext w; simp [reflectCLM_apply, neg_sub]
    rw [hsub, inner_integral_right u (integrable_smul_sub_right η g x)]
    simp only [inner_smul_right]
  rw [distTripleConv_apply, constDist_apply, hL, integral_integral_swap hint_prod₁]
  have hswap : (fun w ↦ ∫ x, η w * inner ℂ u (g (w - x))) = fun w ↦ η w * ∫ y, inner ℂ u (g y) :=
    funext fun w ↦ by
      rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ inner ℂ u (g y)) (μ := volume) w]
  rw [hswap, integral_mul_const, hη, mul_comm]

/-- Integral-vector triple convolution identity:
`((∫ ⟨e_k, f(z)⟩ e_k dz) ⧆ ψ₁) ⊛ ψ₂ = (e_k ⧆ f) ⊛ ((δ_x^k ⧆ ψ₁) ⊛ ψ₂)`
(with `inner ℂ (f z) (e k)` matching the first-argument-linear pairing `⟨e_k, f(z)⟩`). -/
theorem distTripleConv_integral_vec_eq [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (f ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (constDist ((∫ z, inner ℂ (f z) (e k)) • e k)) ψ₁ ψ₂ =
      distTripleConv (constDist (e k)) f
        (convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e x k) ψ₁ ψ₂) := by
  have hint_prod : Integrable (Function.uncurry fun w z : EuclideanSpace ℝ (Fin n) ↦
      inner ℂ (ψ₁ (z - x)) (e k) • ψ₂ (w - z)) :=
    integrable_prod_of_bound_sub
      (((ψ₁.continuous.comp (continuous_snd.sub continuous_const)).inner continuous_const).smul
        (ψ₂.continuous.comp (continuous_fst.sub continuous_snd)))
      (((measurePreserving_sub_right volume x).integrable_comp_of_integrable
        ψ₁.integrable.norm).mul_const ‖e k‖)
      (reflectCLM _ H ψ₂).integrable.norm fun w z ↦ by
        rw [norm_smul, reflectCLM_apply, neg_sub]
        exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  have hint_h : ∫ w, convSubalgebraElem (deltaCoord_mem_inConvSubalgebra e x k) ψ₁ ψ₂ w =
      (∫ z, inner ℂ (ψ₁ z) (e k)) • ∫ w, ψ₂ w := by
    simp_rw [convSubalgebraElem_deltaCoord_eq, scalarVecConv_apply, shiftedConjProj_apply]
    rw [integral_integral_swap hint_prod]
    have hinner : (fun z ↦ ∫ w, inner ℂ (ψ₁ (z - x)) (e k) • ψ₂ (w - z)) =
        fun z ↦ inner ℂ (ψ₁ (z - x)) (e k) • ∫ w, ψ₂ w := by
      ext z; rw [integral_smul, integral_sub_right_eq_self (fun w ↦ ψ₂ w) (μ := volume) z]
    rw [hinner, integral_smul_const,
      integral_sub_right_eq_self (fun z ↦ inner ℂ (ψ₁ z) (e k)) (μ := volume) x]
  have hconj : ∀ (a : 𝓢(EuclideanSpace ℝ (Fin n), H)) (b : H)
      (g : 𝓢(EuclideanSpace ℝ (Fin n), H)),
      ∫ v, inner ℂ ((∫ z, inner ℂ (a z) (e k)) • b) (g v) =
        (∫ z, inner ℂ (e k) (a z)) * ∫ v, inner ℂ b (g v) := fun a b g ↦ by
    simp_rw [inner_smul_left, integral_const_mul]
    congr 1; rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ inner_conj_symm _ _)
  ext φ
  rw [distTripleConv_constDist_apply, distTripleConv_constDist_apply, hint_h,
    hconj f (e k) ψ₁, hconj ψ₁ (∫ w, ψ₂ w) φ]
  ring

end Step4AndStep6

end Papers.arxiv_2610_36957
