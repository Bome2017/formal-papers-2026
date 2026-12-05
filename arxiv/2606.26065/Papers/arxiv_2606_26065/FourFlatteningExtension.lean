module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_26065.CompactOperatorExtension

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Papers.arxiv_2606_26065.FourFlatteningChaos

/-!
# Compact-Operator Extension of Theorem `thm:four-abstract` (Decoupled Case)

Extends the finite-rank four-flattening second-chaos inequality of
`Papers.arxiv_2606_26065.FourFlatteningChaos` to separable real Hilbert spaces with Schatten
flattenings `F₁, F₂, F₃, F₄ ∈ 𝔖_r` (`2 ≤ r`), proving Theorem `thm:four-abstract`
(`\eqref{eq:abstract-bound}`) in the decoupled case and providing the shared `L^p(Ω; 𝒦(𝒞, ℰ))`
compact-operator limit infrastructure.

## Main declarations

* `Papers.arxiv_2606_26065.norm_sub_finiteCompressionDecoupledChaos_le`,
  `Papers.arxiv_2606_26065.eLpNorm_opNorm_finiteCompressionDecoupledChaos_le`:
  common-subspace difference and uniform `L^p` bounds for decoupled finite-rank compressions.
* `Papers.arxiv_2606_26065.HasFourFlatteningSchatten`,
  `Papers.arxiv_2606_26065.hasFourFlatteningSchatten_mono`,
  `Papers.arxiv_2606_26065.hasFourFlatteningSchatten_add_exists`,
  `Papers.arxiv_2606_26065.hasFourFlatteningSchatten_sub_exists`,
  `Papers.arxiv_2606_26065.hasFourFlatteningSchatten_smul_exists`: Schatten `r`-class predicate
  and closure operations on four-flattening systems.
* `Papers.arxiv_2606_26065.decoupledChaosLp`,
  `Papers.arxiv_2606_26065.decoupledChaosOperator`,
  `Papers.arxiv_2606_26065.memLp_decoupledChaosOperator`,
  `Papers.arxiv_2606_26065.tendsto_decoupledChaosOperator_of_compression`,
  `Papers.arxiv_2606_26065.eLpNorm_opNorm_decoupledChaos_le`,
  `Papers.arxiv_2606_26065.eLpNorm_opNorm_decoupledChaos_sub_le`:
  decoupled second-chaos compact-operator extension (`\label{thm:four-abstract}`,
  `\eqref{eq:abstract-bound}`).

## Source correspondence

Formalizes Theorem `\label{thm:four-abstract}` (`\eqref{eq:abstract-bound}`) of Section 2.1 in
`zgq123456.tex` (`arXiv:2606.26065`) in the decoupled case.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.OperatorIdealFamily
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

/-- Local normed additive commutative group instance on compact operators. -/
local instance instNormedCompactOp {𝒞₀ ℰ₀ : Type*} [NormedAddCommGroup 𝒞₀]
    [InnerProductSpace ℝ 𝒞₀] [NormedAddCommGroup ℰ₀] [InnerProductSpace ℝ ℰ₀] :
    NormedAddCommGroup ↥(compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀) :=
  @Submodule.normedAddCommGroup ℝ (𝒞₀ →L[ℝ] ℰ₀) _ _ _ (compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀)

/-! ### 1. Common-Subspace Difference Bound and Shared `L^p` Limit Helpers -/

section CommonSubspaceHelpers

private lemma orthonormal_elim0 {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    Orthonormal ℝ (Fin.elim0 : Fin 0 → U) :=
  orthonormal_iff_ite.mpr fun i ↦ i.elim0

private lemma fdSpan {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ}
    (v : Fin n → U) : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range v)

private lemma schatten_gauge_lt_top {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {r : ℝ} (hr1 : 1 ≤ r) {T : X →L[ℝ] Y} (hT : IsSchatten r hr1 T) :
    (schatten ℝ r hr1).gauge T < ∞ := by
  simpa [operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1 hT

/-- Sum of Schatten `r`-gauges of the difference of two four-flattening systems. -/
def gaugeSubSum {𝒜 ℬ 𝒞 ℰ : Type*} [NormedAddCommGroup 𝒜]
    [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜] [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ]
    [CompleteSpace ℬ] [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ] {r : ℝ} (hr1 : 1 ≤ r)
    {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F₁ : FourFlatteningSystem H₁)
    (F₂ : FourFlatteningSystem H₂) : ℝ :=
  ((schatten ℝ r hr1).gauge (F₁.f1 - F₂.f1)).toReal +
    ((schatten ℝ r hr1).gauge (F₁.f2 - F₂.f2)).toReal +
    ((schatten ℝ r hr1).gauge (F₁.f3 - F₂.f3)).toReal +
    ((schatten ℝ r hr1).gauge (F₁.f4 - F₂.f4)).toReal

lemma gaugeSubSum_def {𝒜 ℬ 𝒞 ℰ : Type*} [NormedAddCommGroup 𝒜]
    [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜] [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ]
    [CompleteSpace ℬ] [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ] {r : ℝ} (hr1 : 1 ≤ r)
    {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F₁ : FourFlatteningSystem H₁)
    (F₂ : FourFlatteningSystem H₂) :
    gaugeSubSum hr1 F₁ F₂ =
      ((schatten ℝ r hr1).gauge (F₁.f1 - F₂.f1)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f2 - F₂.f2)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f3 - F₂.f3)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f4 - F₂.f4)).toReal := by
  unfold gaugeSubSum; rfl

@[simp, grind =]
lemma gaugeSubSum_apply {𝒜 ℬ 𝒞 ℰ : Type*} [NormedAddCommGroup 𝒜]
    [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜] [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ]
    [CompleteSpace ℬ] [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ] {r : ℝ} (hr1 : 1 ≤ r)
    {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F₁ : FourFlatteningSystem H₁)
    (F₂ : FourFlatteningSystem H₂) :
    gaugeSubSum hr1 F₁ F₂ =
      ((schatten ℝ r hr1).gauge (F₁.f1 - F₂.f1)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f2 - F₂.f2)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f3 - F₂.f3)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f4 - F₂.f4)).toReal :=
  gaugeSubSum_def hr1 F₁ F₂

section FiniteCompressionBounds

variable {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
  [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
  [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}

/-- Common-subspace `L^p` operator-norm difference bound for decoupled finite-rank
compressions. -/
theorem norm_sub_finiteCompressionDecoupledChaos_le
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F₁ : FourFlatteningSystem H₁)
    (F₂ : FourFlatteningSystem H₂) {m₁ m₂ m₃ m₄ m₁' m₂' m₃' m₄' : ℕ}
    {a : Fin m₁ → ℋ₁} {b : Fin m₂ → ℋ₂} {c : Fin m₃ → 𝒞} {d : Fin m₄ → ℰ}
    {a' : Fin m₁' → ℋ₁} {b' : Fin m₂' → ℋ₂} {c' : Fin m₃' → 𝒞} {d' : Fin m₄' → ℰ}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c) (hd : Orthonormal ℝ d)
    (ha' : Orthonormal ℝ a') (hb' : Orthonormal ℝ b')
    (hc' : Orthonormal ℝ c') (hd' : Orthonormal ℝ d')
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r := by linarith)
    (hF1 : IsSchatten r hr1 F₁.f1 ∧ IsSchatten r hr1 F₁.f2 ∧
      IsSchatten r hr1 F₁.f3 ∧ IsSchatten r hr1 F₁.f4)
    (hF2 : IsSchatten r hr1 F₂.f1 ∧ IsSchatten r hr1 F₂.f2 ∧
      IsSchatten r hr1 F₂.f3 ∧ IsSchatten r hr1 F₂.f4) :
    let KA := Submodule.span ℝ (Set.range a); let KB := Submodule.span ℝ (Set.range b)
    let KC := Submodule.span ℝ (Set.range c); let KE := Submodule.span ℝ (Set.range d)
    let KA' := Submodule.span ℝ (Set.range a'); let KB' := Submodule.span ℝ (Set.range b')
    let KC' := Submodule.span ℝ (Set.range c'); let KE' := Submodule.span ℝ (Set.range d')
    have : FiniteDimensional ℝ KA := FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
    have : FiniteDimensional ℝ KB := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have : FiniteDimensional ℝ KC := FiniteDimensional.span_of_finite ℝ (Set.finite_range c)
    have : FiniteDimensional ℝ KE := FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
    have : FiniteDimensional ℝ KA' := FiniteDimensional.span_of_finite ℝ (Set.finite_range a')
    have : FiniteDimensional ℝ KB' := FiniteDimensional.span_of_finite ℝ (Set.finite_range b')
    have : FiniteDimensional ℝ KC' := FiniteDimensional.span_of_finite ℝ (Set.finite_range c')
    have : FiniteDimensional ℝ KE' := FiniteDimensional.span_of_finite ℝ (Set.finite_range d')
    (eLpNorm (fun ω ↦ ‖(finiteCompressionDecoupledChaos W1 W2 H₁ a b c d ω : 𝒞 →L[ℝ] ℰ) -
        (finiteCompressionDecoupledChaos W1 W2 H₂ a' b' c' d' ω : 𝒞 →L[ℝ] ℰ)‖)
      (ENNReal.ofReal p) P).toReal ≤ 8 * r *
      (((schatten ℝ r hr1).gauge ((compressionFourFlattening F₁ KA KB KC KE).f1 -
          (compressionFourFlattening F₂ KA' KB' KC' KE').f1)).toReal +
        ((schatten ℝ r hr1).gauge ((compressionFourFlattening F₁ KA KB KC KE).f2 -
          (compressionFourFlattening F₂ KA' KB' KC' KE').f2)).toReal +
        ((schatten ℝ r hr1).gauge ((compressionFourFlattening F₁ KA KB KC KE).f3 -
          (compressionFourFlattening F₂ KA' KB' KC' KE').f3)).toReal +
        ((schatten ℝ r hr1).gauge ((compressionFourFlattening F₁ KA KB KC KE).f4 -
          (compressionFourFlattening F₂ KA' KB' KC' KE').f4)).toReal) := by
  intro KA KB KC KE KA' KB' KC' KE' _ _ _ _ _ _ _ _
  let JA := KA ⊔ KA'; let JB := KB ⊔ KB'; let JC := KC ⊔ KC'; let JE := KE ⊔ KE'
  have _ := KA.finiteDimensional_sup KA'; have _ := KB.finiteDimensional_sup KB'
  have _ := KC.finiteDimensional_sup KC'; have _ := KE.finiteDimensional_sup KE'
  let u := (stdOrthonormalBasis ℝ JA · : _ → ℋ₁)
  let v := (stdOrthonormalBasis ℝ JB · : _ → ℋ₂)
  let w := (stdOrthonormalBasis ℝ JC · : _ → 𝒞)
  let z := (stdOrthonormalBasis ℝ JE · : _ → ℰ)
  have hu := orthonormal_stdOrthonormalBasis_coe JA; have hA := span_stdOrthonormalBasis_coe JA
  have hv := orthonormal_stdOrthonormalBasis_coe JB; have hB := span_stdOrthonormalBasis_coe JB
  have hw := orthonormal_stdOrthonormalBasis_coe JC; have hC := span_stdOrthonormalBasis_coe JC
  have hz := orthonormal_stdOrthonormalBasis_coe JE; have hE := span_stdOrthonormalBasis_coe JE
  let _ : NormedAddCommGroup (𝒞 →L[ℝ] ℰ →L[ℝ] ℝ) := inferInstance
  let Hc := fourLinearFormCompression H₁
      KA.starProjection KB.starProjection KC.starProjection KE.starProjection -
    fourLinearFormCompression H₂
      KA'.starProjection KB'.starProjection KC'.starProjection KE'.starProjection
  have hFd := isSchatten_subFourFlattening (isSchatten_compressionFourFlattening KA KB KC KE hF1)
    (isSchatten_compressionFourFlattening KA' KB' KC' KE' hF2)
  rw [show (fun ω ↦ ‖(finiteCompressionDecoupledChaos W1 W2 H₁ a b c d ω : 𝒞 →L[ℝ] ℰ) -
      (finiteCompressionDecoupledChaos W1 W2 H₂ a' b' c' d' ω : 𝒞 →L[ℝ] ℰ)‖) = fun ω ↦
      ‖finiteRankDecoupledChaos W1 W2 u v (fun i j ↦ finiteCompressionOp Hc w z (u i) (v j)) ω‖
      from funext fun ω ↦ by
    rw [finiteCompressionDecoupledChaos_eq_super _ _ _ ha hb hc hd hu hv hw hz
        (hA.symm ▸ le_sup_left) (hB.symm ▸ le_sup_left) (hC.symm ▸ le_sup_left)
        (hE.symm ▸ le_sup_left), finiteCompressionDecoupledChaos_eq_super _ _ _ ha' hb' hc' hd'
        hu hv hw hz (hA.symm ▸ le_sup_right) (hB.symm ▸ le_sup_right) (hC.symm ▸ le_sup_right)
        (hE.symm ▸ le_sup_right), ← Submodule.coe_sub, ← finiteCompressionDecoupledChaos_sub,
      coe_finiteCompressionDecoupledChaos]]
  simpa only [subFourFlattening_f1, subFourFlattening_f2, subFourFlattening_f3,
    subFourFlattening_f4] using eLpNorm_opNorm_finiteRankDecoupledChaos_le hW1 hW2 hu hv
    (hindep.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (u i))
      (Measurable.of_eval fun j ↦ measurable_pi_apply (v j)))
    hu hv hw hz _ hp hpr hr1 hFd.1 hFd.2.1 hFd.2.2.1 hFd.2.2.2 (fun i j k l ↦ Hc _ _ _ _)
    (fourLinearFormCompression_sub_eq_sum_super H₁ H₂ le_sup_left le_sup_right le_sup_left
      le_sup_right le_sup_left le_sup_right le_sup_left le_sup_right hu hv hw hz hA hB hC hE)
    (fun i j ↦ finiteCompressionOp Hc w z (u i) (v j))
    (fun i j z' ↦ finiteCompressionOp_apply _ w z (u i) (v j) z')

/-- Uniform `L^p` operator-norm bound for a decoupled finite-rank compression. -/
theorem eLpNorm_opNorm_finiteCompressionDecoupledChaos_le
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    {m₁ m₂ m₃ m₄ : ℕ} {a : Fin m₁ → ℋ₁} {b : Fin m₂ → ℋ₂} {c : Fin m₃ → 𝒞} {d : Fin m₄ → ℰ}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c) (hd : Orthonormal ℝ d)
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r := by linarith)
    (hF : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    (eLpNorm (fun ω ↦ ‖(finiteCompressionDecoupledChaos W1 W2 H a b c d ω : 𝒞 →L[ℝ] ℰ)‖)
      (ENNReal.ofReal p) P).toReal ≤ 8 * r * (((schatten ℝ r hr1).gauge F.f1).toReal +
      ((schatten ℝ r hr1).gauge F.f2).toReal + ((schatten ℝ r hr1).gauge F.f3).toReal +
      ((schatten ℝ r hr1).gauge F.f4).toReal) := by
  have _ := fdSpan a; have _ := fdSpan b; have _ := fdSpan c; have _ := fdSpan d
  have h0 := norm_sub_finiteCompressionDecoupledChaos_le hW1 hW2 hindep F (smulFourFlattening 0 F)
    ha hb hc hd orthonormal_elim0 orthonormal_elim0 orthonormal_elim0 orthonormal_elim0
    hp hpr hr1 hF (isSchatten_smulFourFlattening 0 hF)
  simp only [coe_finiteCompressionDecoupledChaos, finiteRankDecoupledChaos_eq_sum,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero, compressionFourFlattening_f1,
    compressionFourFlattening_f2, compressionFourFlattening_f3, compressionFourFlattening_f4,
    smulFourFlattening_f1, smulFourFlattening_f2, smulFourFlattening_f3, smulFourFlattening_f4,
    zero_smul, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at h0 ⊢
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  simpa only [compressionFourFlattening_f1, compressionFourFlattening_f2,
    compressionFourFlattening_f3, compressionFourFlattening_f4] using
    gauge_compressionFourFlattening_sum_le hr1 F (Submodule.span ℝ (Set.range a))
      (Submodule.span ℝ (Set.range b)) (Submodule.span ℝ (Set.range c))
      (Submodule.span ℝ (Set.range d)) hF

end FiniteCompressionBounds

end CommonSubspaceHelpers

section LpLimitHelpers

section

variable {𝒞 ℰ Ω : Type*} [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [MeasurableSpace Ω] {P : Measure Ω}

private lemma eLpNorm_opSubNorm_eq
    {Z₁ Z₂ : Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)} {q : ℝ≥0∞}
    (hm : AEStronglyMeasurable (Z₁ - Z₂) P) :
    eLpNorm (fun ω ↦ ‖(Z₁ ω : 𝒞 →L[ℝ] ℰ) - (Z₂ ω : 𝒞 →L[ℝ] ℰ)‖) q P =
      eLpNorm (Z₁ - Z₂) q P := by
  rw [← eLpNorm_norm _ hm]; rfl

/-- Transfers uniform `L^p` operator-norm bounds along `L^p(Ω; 𝒦(𝒞, ℰ))` convergence. -/
lemma eLpNorm_opNorm_le_of_tendsto
    {Z : ℕ → Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)}
    {L : Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)} {p : ℝ}
    (hp : 2 ≤ p) (hZ : ∀ m, MemLp (Z m) (ENNReal.ofReal p) P) (hL : MemLp L (ENNReal.ofReal p) P)
    (ht : Tendsto (fun m ↦ eLpNorm (Z m - L) (ENNReal.ofReal p) P) atTop (𝓝 0)) {C : ℝ}
    (hC : ∀ m, (eLpNorm (fun ω ↦ ‖(Z m ω : 𝒞 →L[ℝ] ℰ)‖) (ENNReal.ofReal p) P).toReal ≤ C) :
    (eLpNorm (fun ω ↦ ‖(L ω : 𝒞 →L[ℝ] ℰ)‖) (ENNReal.ofReal p) P).toReal ≤ C := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [show (fun ω ↦ ‖(L ω : 𝒞 →L[ℝ] ℰ)‖) = fun ω ↦ ‖L ω‖ from rfl,
    eLpNorm_norm L hL.aestronglyMeasurable]
  have ht_real : Tendsto (fun m ↦ (eLpNorm (Z m - L) (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine ge_of_tendsto (add_zero C ▸ Tendsto.add tendsto_const_nhds ht_real)
    (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 := (hZ m).eLpNorm_ne_top; have h2 := ((hZ m).sub hL).eLpNorm_ne_top
  have hsub := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (eLpNorm_sub_le (f := Z m) (g := Z m - L) hp1)
  rw [ENNReal.toReal_add h1 h2, sub_sub_cancel] at hsub
  linarith [(eLpNorm_norm (Z m) (hZ m).aestronglyMeasurable).symm ▸ hC m]

/-- Transfers an `L^p` norm bound across an almost-everywhere subtraction identity. -/
lemma eLpNorm_opNorm_sub_ae_le {p C : ℝ}
    {L₁ L₂ Lsub : Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)}
    (hsub : Lsub =ᵐ[P] fun ω ↦ L₁ ω - L₂ ω)
    (hle : (eLpNorm (fun ω ↦ ‖(Lsub ω : 𝒞 →L[ℝ] ℰ)‖) (ENNReal.ofReal p) P).toReal ≤ C) :
    (eLpNorm (fun ω ↦ ‖(L₁ ω : 𝒞 →L[ℝ] ℰ) - (L₂ ω : 𝒞 →L[ℝ] ℰ)‖)
      (ENNReal.ofReal p) P).toReal ≤ C :=
  (eLpNorm_congr_ae <| hsub.mono fun _ hω ↦ show ‖(_ : 𝒞 →L[ℝ] ℰ) - _‖ =
    ‖(Lsub _ : 𝒞 →L[ℝ] ℰ)‖ by rw [hω, Submodule.coe_sub]) ▸ hle

end

section

variable {B Ω : Type*} [NormedAddCommGroup B] [MeasurableSpace Ω] {P : Measure Ω}

private lemma memLp_two_ofReal {f : Ω → B} (h : MemLp f (ENNReal.ofReal 2) P) : MemLp f 2 P := by
  simpa only [ENNReal.ofReal_ofNat] using h

/-- Binary operation compatibility of `L^2` limits of sequences. -/
lemma limitLp_bin_ae {op : B → B → B}
    {Lop : Lp B 2 P → Lp B 2 P → Lp B 2 P}
    (hop : ∀ f g : Lp B 2 P, ⇑(Lop f g) =ᵐ[P] fun ω ↦ op (f ω) (g ω))
    (hcont : Continuous fun xy : Lp B 2 P × Lp B 2 P ↦ Lop xy.1 xy.2)
    {Z₁ Z₂ Zc : ℕ → Ω → B} (h1 : ∀ m, MemLp (Z₁ m) 2 P) (h2 : ∀ m, MemLp (Z₂ m) 2 P)
    (hc : ∀ m, MemLp (Zc m) 2 P) {L1 L2 Lc : Lp B 2 P}
    (ht1 : Tendsto (fun m ↦ (h1 m).toLp (Z₁ m)) atTop (𝓝 L1))
    (ht2 : Tendsto (fun m ↦ (h2 m).toLp (Z₂ m)) atTop (𝓝 L2))
    (htc : Tendsto (fun m ↦ (hc m).toLp (Zc m)) atTop (𝓝 Lc))
    (hpt : ∀ m ω, Zc m ω = op (Z₁ m ω) (Z₂ m ω)) :
    (⇑Lc : Ω → B) =ᵐ[P] fun ω ↦ op (L1 ω) (L2 ω) := by
  have heq : (fun m ↦ (hc m).toLp (Zc m)) = fun m ↦ Lop ((h1 m).toLp _) ((h2 m).toLp _) :=
    funext fun m ↦ Lp.ext (by
      filter_upwards [(hc m).coeFn_toLp, hop ((h1 m).toLp _) ((h2 m).toLp _),
        (h1 m).coeFn_toLp, (h2 m).coeFn_toLp] with ω h0 hs x1 x2
      rw [h0, hs, x1, x2, hpt])
  have hlim : Tendsto (fun m ↦ (hc m).toLp (Zc m)) atTop (𝓝 (Lop L1 L2)) := by
    simpa only [Function.comp_def, ← heq] using
      (hcont.tendsto (L1, L2)).comp (ht1.prodMk_nhds ht2)
  rw [tendsto_nhds_unique htc hlim]; exact hop L1 L2

/-- Scalar multiplication compatibility of `L^2` limits of sequences. -/
lemma limitLp_smul_ae [NormedSpace ℝ B] (c : ℝ) {Z Zs : ℕ → Ω → B}
    (h1 : ∀ m, MemLp (Z m) 2 P) (hs : ∀ m, MemLp (Zs m) 2 P) {L1 Ls : Lp B 2 P}
    (ht1 : Tendsto (fun m ↦ (h1 m).toLp (Z m)) atTop (𝓝 L1))
    (hts : Tendsto (fun m ↦ (hs m).toLp (Zs m)) atTop (𝓝 Ls))
    (hpt : ∀ m ω, Zs m ω = c • Z m ω) : (⇑Ls : Ω → B) =ᵐ[P] fun ω ↦ c • L1 ω := by
  have heq : (fun m ↦ (hs m).toLp (Zs m)) = fun m ↦ c • (h1 m).toLp (Z m) :=
    funext fun m ↦ Lp.ext (by
      filter_upwards [(hs m).coeFn_toLp, Lp.coeFn_smul c ((h1 m).toLp _), (h1 m).coeFn_toLp]
        with ω h0 hsm x1; rw [h0, hsm, Pi.smul_apply, x1, hpt])
  rw [tendsto_nhds_unique hts (heq ▸ ht1.const_smul c)]
  exact (Lp.coeFn_smul c L1).mono fun _ ↦ id

end

end LpLimitHelpers

/-! ### 2. Schatten Predicate and Canonical Finite-Rank Exhaustion Engine -/

section SchattenPredicate

variable {𝒜 ℬ 𝒞 ℰ : Type*}
  [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]

/-- Predicate expressing that all four flattenings of `H` lie in the Schatten `r`-class. -/
def HasFourFlatteningSchatten {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (r : ℝ)
    (F : FourFlatteningSystem H) : Prop := ∃ hr1 : 1 ≤ r,
  IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧ IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4

@[simp] lemma hasFourFlatteningSchatten_iff {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} {r : ℝ}
    {F : FourFlatteningSystem H} : HasFourFlatteningSchatten r F ↔ ∃ hr1 : 1 ≤ r,
      IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
        IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4 := Iff.rfl

lemma hasFourFlatteningSchatten_mono {r q : ℝ} (hrq : r ≤ q) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F : FourFlatteningSystem H} (h : HasFourFlatteningSchatten r F) :
    HasFourFlatteningSchatten q F :=
  let ⟨hr1, h1, h2, h3, h4⟩ := h; let hq1 := hr1.trans hrq
  ⟨hq1, finiteSubmodule_schatten_le_of_le _ _ hr1 hq1 hrq h1,
    finiteSubmodule_schatten_le_of_le _ _ hr1 hq1 hrq h2,
    finiteSubmodule_schatten_le_of_le _ _ hr1 hq1 hrq h3,
    finiteSubmodule_schatten_le_of_le _ _ hr1 hq1 hrq h4⟩

private lemma join_schatten {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ} {F₁ : FourFlatteningSystem H₁}
    {F₂ : FourFlatteningSystem H₂} (h₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (h₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂) :
    ∃ (r : ℝ) (_ : 2 ≤ r) (hr1 : 1 ≤ r),
      (IsSchatten r hr1 F₁.f1 ∧ IsSchatten r hr1 F₁.f2 ∧
        IsSchatten r hr1 F₁.f3 ∧ IsSchatten r hr1 F₁.f4) ∧
      (IsSchatten r hr1 F₂.f1 ∧ IsSchatten r hr1 F₂.f2 ∧
        IsSchatten r hr1 F₂.f3 ∧ IsSchatten r hr1 F₂.f4) :=
  let ⟨r₁, hr₁, hF₁⟩ := h₁; let ⟨r₂, _, hF₂⟩ := h₂
  ⟨max r₁ r₂, le_max_of_le_left hr₁, (hasFourFlatteningSchatten_mono (le_max_left r₁ r₂) hF₁).1,
    (hasFourFlatteningSchatten_mono (le_max_left r₁ r₂) hF₁).2,
    (hasFourFlatteningSchatten_mono (le_max_right r₁ r₂) hF₂).2⟩

lemma hasFourFlatteningSchatten_sub_exists {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F₁ : FourFlatteningSystem H₁} {F₂ : FourFlatteningSystem H₂}
    (h₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (h₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂) :
    ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (subFourFlattening F₁ F₂) :=
  let ⟨r, hr, hr1, a, b⟩ := join_schatten h₁ h₂; ⟨r, hr, hr1, isSchatten_subFourFlattening a b⟩

lemma hasFourFlatteningSchatten_add_exists {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F₁ : FourFlatteningSystem H₁} {F₂ : FourFlatteningSystem H₂}
    (h₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (h₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂) :
    ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (addFourFlattening F₁ F₂) :=
  let ⟨r, hr, hr1, a, b⟩ := join_schatten h₁ h₂; ⟨r, hr, hr1, isSchatten_addFourFlattening a b⟩

lemma hasFourFlatteningSchatten_smul_exists (c : ℝ) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F : FourFlatteningSystem H} (h : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (smulFourFlattening c F) :=
  let ⟨r, hr, hr1, hF⟩ := h; ⟨r, hr, hr1, isSchatten_smulFourFlattening c hF⟩

end SchattenPredicate

section ChaosExtensionHelpers

section CanonBasisHelpers

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [SeparableSpace U]

/-- Canonical finite-rank exhaustion dimensions for a separable Hilbert space `U`. -/
def canonDim : ℕ → ℕ := Classical.choose (exists_finiteRankProjection_exhaustion U)

/-- Canonical finite-rank orthonormal frames exhausting a separable Hilbert space `U`. -/
def canonBasis (m : ℕ) : Fin (canonDim U m) → U :=
  Classical.choose (Classical.choose_spec (exists_finiteRankProjection_exhaustion U)) m

lemma orthonormal_canonBasis (m : ℕ) : Orthonormal ℝ (canonBasis U m) :=
  (Classical.choose_spec (Classical.choose_spec (exists_finiteRankProjection_exhaustion U))).1 m

/-- Finite-dimensional subspace spanned by `canonBasis U m`. -/
def canonSpan (m : ℕ) : Submodule ℝ U := Submodule.span ℝ (Set.range (canonBasis U m))

lemma canonSpan_def (m : ℕ) :
    canonSpan U m = Submodule.span ℝ (Set.range (canonBasis U m)) := by
  unfold canonSpan; rfl

end CanonBasisHelpers

scoped instance instFiniteDimensionalCanonSpan {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [SeparableSpace U] (m : ℕ) :
    FiniteDimensional ℝ (canonSpan U m) :=
  canonSpan_def U m ▸ fdSpan (canonBasis U m)

lemma tendsto_canonSpan_starProjection (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [SeparableSpace U] (u : U) :
    Tendsto (fun m ↦ (canonSpan U m).starProjection u) atTop (𝓝 u) :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_finiteRankProjection_exhaustion U))).2.2 (canonSpan U)
      (fun m ↦ canonSpan_def U m) u

private lemma tendsto_proj_of_sum {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mU : ℕ → ℕ} {u : ∀ m, Fin (mU m) → U} (hu : ∀ m, Orthonormal ℝ (u m))
    [∀ m, (Submodule.span ℝ (Set.range (u m))).HasOrthogonalProjection]
    (hKU : ∀ x : U, Tendsto (fun m ↦ ∑ i : Fin (mU m), ⟪x, u m i⟫ • u m i) atTop (𝓝 x))
    (x : U) : Tendsto (fun m ↦ (Submodule.span ℝ (Set.range (u m))).starProjection x)
      atTop (𝓝 x) := by
  simpa only [starProjection_span_orthonormal_apply (hu _)] using hKU x

/-- `L^q` (`0 < q`) membership of a finite double sum of products of isonormal variables. -/
lemma memLp_doubleSum_isonormal {U V B Ω : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : U →ₗ[ℝ] (Ω → ℝ)} {W2 : V →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) {m₁ m₂ : ℕ}
    (a : Fin m₁ → U) (b : Fin m₂ → V) (c : Fin m₁ → Fin m₂ → ℝ) (K : Fin m₁ → Fin m₂ → B)
    {q : ℝ} (hq : 0 < q) : MemLp (fun ω ↦
      ∑ i : Fin m₁, ∑ j : Fin m₂, (W1 (a i) ω * W2 (b j) ω - c i j) • K i j)
      (ENNReal.ofReal q) P := by
  let _ := hW1.isProbabilityMeasure
  have _ : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q))
      (ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos hq,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; ring⟩
  exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (K i j)).comp_memLp' (((hW1.memLp (a i)
      ENNReal.ofReal_ne_top).fun_mul (p := ENNReal.ofReal (2 * q)) (q := ENNReal.ofReal (2 * q))
      (hW2.memLp (b j) ENNReal.ofReal_ne_top)).sub (memLp_const _))

private lemma schatten_gauge_sub_le {U V : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {r : ℝ} (hr1 : 1 ≤ r) (T₁ T₂ T : U →L[ℝ] V) (h1 : IsSchatten r hr1 T₁)
    (h2 : IsSchatten r hr1 T₂) (hT : IsSchatten r hr1 T) :
    ((schatten ℝ r hr1).gauge (T₁ - T₂)).toReal ≤ ((schatten ℝ r hr1).gauge (T₁ - T)).toReal +
      ((schatten ℝ r hr1).gauge (T₂ - T)).toReal := by
  have h1T := (schatten_gauge_lt_top hr1 (Submodule.sub_mem _ h1 hT)).ne
  have hT2 := (schatten_gauge_lt_top hr1 (Submodule.sub_mem _ hT h2)).ne
  rw [show T₁ - T₂ = (T₁ - T) + (T - T₂) by abel]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1T, hT2⟩)
    ((schatten ℝ r hr1).gauge_add_le _ _)).trans_eq ?_
  rw [ENNReal.toReal_add h1T hT2, ← neg_sub T₂ T, (schatten ℝ r hr1).gauge_neg]

/-- `L^2(Ω; 𝒦(𝒞, ℰ))` limit of a Cauchy sequence in
`Lp ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) 2 P`. -/
def limitLpCompact {𝒞 ℰ Ω : Type*} [NormedAddCommGroup 𝒞]
    [InnerProductSpace ℝ 𝒞] [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
    [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)} (hZ2 : ∀ m, MemLp (Z m) 2 P)
    (hC : CauchySeq fun m ↦ (hZ2 m).toLp (Z m)) :
    Lp ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) 2 P :=
  let _ : CompleteSpace ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) := completeSpace_compactOperator
  Classical.choose (cauchySeq_tendsto_of_complete hC)

lemma tendsto_limitLpCompact {𝒞 ℰ Ω : Type*} [NormedAddCommGroup 𝒞]
    [InnerProductSpace ℝ 𝒞] [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
    [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)} (hZ2 : ∀ m, MemLp (Z m) 2 P)
    (hC : CauchySeq fun m ↦ (hZ2 m).toLp (Z m)) :
    Tendsto (fun m ↦ (hZ2 m).toLp (Z m)) atTop (𝓝 (limitLpCompact hZ2 hC)) :=
  let _ : CompleteSpace ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) := completeSpace_compactOperator
  Classical.choose_spec (cauchySeq_tendsto_of_complete hC)

section CanonEngine

variable {𝒜 ℬ 𝒞 ℰ Ω : Type*}
  [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
  [SeparableSpace 𝒜] [SeparableSpace ℬ] [SeparableSpace 𝒞] [SeparableSpace ℰ]
  [MeasurableSpace Ω] {P : Measure Ω}

private lemma add4_reassoc (a1 b1 a2 b2 a3 b3 a4 b4 : ℝ) :
    ((a1 + b1) + (a2 + b2)) + (a3 + b3) + (a4 + b4) =
      (a1 + b1) + ((a2 + b2) + ((a3 + b3) + (a4 + b4))) := by ring

private lemma tendsto_compression_sub_eLpNorm_zero {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) {r : ℝ} (hr1 : 1 ≤ r) (hr : 2 ≤ r)
    (hF : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4)
    (KA : ℕ → Submodule ℝ 𝒜) [∀ m, FiniteDimensional ℝ (KA m)]
    (KB : ℕ → Submodule ℝ ℬ) [∀ m, FiniteDimensional ℝ (KB m)]
    (KC : ℕ → Submodule ℝ 𝒞) [∀ m, FiniteDimensional ℝ (KC m)]
    (KE : ℕ → Submodule ℝ ℰ) [∀ m, FiniteDimensional ℝ (KE m)]
    (hKA : ∀ a, Tendsto (fun m ↦ (KA m).starProjection a) atTop (𝓝 a))
    (hKB : ∀ b, Tendsto (fun m ↦ (KB m).starProjection b) atTop (𝓝 b))
    (hKC : ∀ c, Tendsto (fun m ↦ (KC m).starProjection c) atTop (𝓝 c))
    (hKE : ∀ e, Tendsto (fun m ↦ (KE m).starProjection e) atTop (𝓝 e)) :
    Tendsto (fun mn : ℕ × ℕ ↦ gaugeSubSum hr1
      (compressionFourFlattening F (KA mn.1) (KB mn.1) (KC mn.1) (KE mn.1))
      (compressionFourFlattening F (canonSpan 𝒜 mn.2) (canonSpan ℬ mn.2)
        (canonSpan 𝒞 mn.2) (canonSpan ℰ mn.2))) atTop (𝓝 0) := by
  have ht1 := tendsto_flattening_finiteCompression hr F (schatten_gauge_lt_top hr1 hF.1)
    (schatten_gauge_lt_top hr1 hF.2.1) (schatten_gauge_lt_top hr1 hF.2.2.1)
    (schatten_gauge_lt_top hr1 hF.2.2.2) KA KB KC KE hKA hKB hKC hKE
    (fun m ↦ compressionFourFlattening F (KA m) (KB m) (KC m) (KE m))
  have ht2 := tendsto_flattening_finiteCompression hr F (schatten_gauge_lt_top hr1 hF.1)
    (schatten_gauge_lt_top hr1 hF.2.1) (schatten_gauge_lt_top hr1 hF.2.2.1)
    (schatten_gauge_lt_top hr1 hF.2.2.2) (canonSpan 𝒜) (canonSpan ℬ) (canonSpan 𝒞) (canonSpan ℰ)
    (tendsto_canonSpan_starProjection 𝒜) (tendsto_canonSpan_starProjection ℬ)
    (tendsto_canonSpan_starProjection 𝒞) (tendsto_canonSpan_starProjection ℰ)
    (fun m ↦ compressionFourFlattening F (canonSpan 𝒜 m) (canonSpan ℬ m)
      (canonSpan 𝒞 m) (canonSpan ℰ m))
  have hlim := ((ht1.1.comp tendsto_fst).add (ht2.1.comp tendsto_snd)).add
    (((ht1.2.1.comp tendsto_fst).add (ht2.2.1.comp tendsto_snd)).add
      (((ht1.2.2.1.comp tendsto_fst).add (ht2.2.2.1.comp tendsto_snd)).add
        ((ht1.2.2.2.comp tendsto_fst).add (ht2.2.2.2.comp tendsto_snd))))
  simp only [add_zero, Function.comp_def] at hlim; rw [Filter.prod_atTop_atTop_eq] at hlim
  refine squeeze_zero (fun _ ↦ by rw [gaugeSubSum_def]; positivity) (fun mn ↦ ?_) hlim
  have hc1 := isSchatten_compressionFourFlattening (KA mn.1) (KB mn.1) (KC mn.1) (KE mn.1) hF
  have hc2 := isSchatten_compressionFourFlattening (canonSpan 𝒜 mn.2) (canonSpan ℬ mn.2)
    (canonSpan 𝒞 mn.2) (canonSpan ℰ mn.2) hF
  have h1 := schatten_gauge_sub_le hr1 _ _ F.f1 hc1.1 hc2.1 hF.1
  have h2 := schatten_gauge_sub_le hr1 _ _ F.f2 hc1.2.1 hc2.2.1 hF.2.1
  have h3 := schatten_gauge_sub_le hr1 _ _ F.f3 hc1.2.2.1 hc2.2.2.1 hF.2.2.1
  have h4 := schatten_gauge_sub_le hr1 _ _ F.f4 hc1.2.2.2 hc2.2.2.2 hF.2.2.2
  rw [gaugeSubSum_def]
  simp only [compressionFourFlattening_f1, compressionFourFlattening_f2,
    compressionFourFlattening_f3, compressionFourFlattening_f4] at h1 h2 h3 h4 ⊢
  exact (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq
    (add4_reassoc _ _ _ _ _ _ _ _)

/-- Strong convergence in `L^p(Ω; 𝒦(𝒞, ℰ))` of general finite-rank compressions via comparison
with the canonical exhaustion. -/
lemma tendsto_of_compression_common {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) {r : ℝ} (hr1 : 1 ≤ r)
    (hF : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4)
    (KA : ℕ → Submodule ℝ 𝒜) [∀ m, FiniteDimensional ℝ (KA m)]
    (KB : ℕ → Submodule ℝ ℬ) [∀ m, FiniteDimensional ℝ (KB m)]
    (KC : ℕ → Submodule ℝ 𝒞) [∀ m, FiniteDimensional ℝ (KC m)]
    (KE : ℕ → Submodule ℝ ℰ) [∀ m, FiniteDimensional ℝ (KE m)]
    (hKA : ∀ a, Tendsto (fun m ↦ (KA m).starProjection a) atTop (𝓝 a))
    (hKB : ∀ b, Tendsto (fun m ↦ (KB m).starProjection b) atTop (𝓝 b))
    (hKC : ∀ c, Tendsto (fun m ↦ (KC m).starProjection c) atTop (𝓝 c))
    (hKE : ∀ e, Tendsto (fun m ↦ (KE m).starProjection e) atTop (𝓝 e))
    {p : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r)
    {Z_m Z_c : ℕ → Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)}
    {L : Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)}
    (hZ_m : ∀ m, MemLp (Z_m m) (ENNReal.ofReal p) P)
    (hZ_c : ∀ m, MemLp (Z_c m) (ENNReal.ofReal p) P) (hL : MemLp L (ENNReal.ofReal p) P)
    (hcanon : Tendsto (fun m ↦ eLpNorm (Z_c m - L) (ENNReal.ofReal p) P) atTop (𝓝 0))
    (C_fac : ℝ)
    (hdiff : ∀ m,
      (eLpNorm (fun ω ↦ ‖(Z_m m ω : 𝒞 →L[ℝ] ℰ) - (Z_c m ω : 𝒞 →L[ℝ] ℰ)‖)
        (ENNReal.ofReal p) P).toReal ≤
      C_fac * r *
        gaugeSubSum hr1 (compressionFourFlattening F (KA m) (KB m) (KC m) (KE m))
          (compressionFourFlattening F (canonSpan 𝒜 m) (canonSpan ℬ m)
            (canonSpan 𝒞 m) (canonSpan ℰ m))) :
    Tendsto (fun m ↦
      (eLpNorm (fun ω ↦ ‖(Z_m m ω : 𝒞 →L[ℝ] ℰ) - (L ω : 𝒞 →L[ℝ] ℰ)‖)
        (ENNReal.ofReal p) P).toReal)
      atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcomp := tendsto_compression_sub_eLpNorm_zero F hr1 (hp.trans hpr) hF KA KB KC KE
    hKA hKB hKC hKE
  have hdiag : Tendsto (fun m ↦ (m, m)) atTop (atTop : Filter (ℕ × ℕ)) :=
    Filter.prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ (tendsto_id.prodMk tendsto_id)
  have hdiff_R : Tendsto (fun m ↦ (eLpNorm (Z_m m - Z_c m) (ENNReal.ofReal p) P).toReal)
      atTop (𝓝 0) := squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun m ↦ (eLpNorm_opSubNorm_eq ((hZ_m m).sub (hZ_c m)).aestronglyMeasurable).symm ▸ hdiff m)
    (by simpa only [Function.comp_def, mul_zero] using (hcomp.comp hdiag).const_mul (C_fac * r))
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ ?_) (add_zero (0 : ℝ) ▸
    hdiff_R.add (by simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcanon))
  rw [eLpNorm_opSubNorm_eq ((hZ_m m).sub hL).aestronglyMeasurable,
    show Z_m m - L = (Z_m m - Z_c m) + (Z_c m - L) from (sub_add_sub_cancel _ _ _).symm]
  have h1 := ((hZ_m m).sub (hZ_c m)).eLpNorm_ne_top; have h2 := ((hZ_c m).sub hL).eLpNorm_ne_top
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (eLpNorm_add_le hp1)

private lemma cauchySeq_canon_Lp
    {Z : ℕ → Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)} {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H)
    (hZ_mem : ∀ {q : ℝ}, 0 < q → ∀ m, MemLp (Z m) (ENNReal.ofReal q) P)
    (C_fac : ℝ) {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r)
    (hF : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4)
    (hsub : ∀ mn : ℕ × ℕ,
      (eLpNorm (fun ω ↦ ‖(Z mn.1 ω : 𝒞 →L[ℝ] ℰ) - (Z mn.2 ω : 𝒞 →L[ℝ] ℰ)‖)
        (ENNReal.ofReal p) P).toReal ≤
      C_fac * r * gaugeSubSum hr1
        (compressionFourFlattening F (canonSpan 𝒜 mn.1) (canonSpan ℬ mn.1)
          (canonSpan 𝒞 mn.1) (canonSpan ℰ mn.1))
        (compressionFourFlattening F (canonSpan 𝒜 mn.2) (canonSpan ℬ mn.2)
          (canonSpan 𝒞 mn.2) (canonSpan ℰ mn.2))) :
    have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    CauchySeq fun m ↦ (hZ_mem (by linarith : 0 < p) m).toLp (Z m) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hz : Tendsto (fun mn : ℕ × ℕ ↦ C_fac * r * gaugeSubSum hr1
      (compressionFourFlattening F (canonSpan 𝒜 mn.1) (canonSpan ℬ mn.1)
        (canonSpan 𝒞 mn.1) (canonSpan ℰ mn.1))
      (compressionFourFlattening F (canonSpan 𝒜 mn.2) (canonSpan ℬ mn.2)
        (canonSpan 𝒞 mn.2) (canonSpan ℰ mn.2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_compression_sub_eLpNorm_zero F hr1 (hp.trans hpr) hF
      (canonSpan 𝒜) (canonSpan ℬ) (canonSpan 𝒞) (canonSpan ℰ)
      (tendsto_canonSpan_starProjection 𝒜) (tendsto_canonSpan_starProjection ℬ)
      (tendsto_canonSpan_starProjection 𝒞) (tendsto_canonSpan_starProjection ℰ)).const_mul
      (C_fac * r)
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  refine (squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun mn ↦ (eLpNorm_opSubNorm_eq
    ((hZ_mem (by linarith) mn.1).sub (hZ_mem (by linarith) mn.2)).aestronglyMeasurable).symm ▸
    hsub mn) hz).congr fun mn ↦ ?_
  rw [dist_eq_norm, ← MemLp.toLp_sub (hZ_mem (by linarith) mn.1) (hZ_mem (by linarith) mn.2),
    Lp.norm_toLp _ ((hZ_mem (by linarith) mn.1).sub (hZ_mem (by linarith) mn.2))]

/-- `L^2` Cauchyness of the canonical compression sequence under `HasFourFlatteningSchatten`. -/
lemma cauchySeq_canon_L2
    {Z : ℕ → Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)} {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H)
    (hZ_mem : ∀ {q : ℝ}, 0 < q → ∀ m, MemLp (Z m) (ENNReal.ofReal q) P)
    (C_fac : ℝ) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    (hsub : ∀ {r : ℝ} (hr1 : 1 ≤ r), IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
        IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4 → 2 ≤ r → ∀ mn : ℕ × ℕ,
      (eLpNorm (fun ω ↦ ‖(Z mn.1 ω : 𝒞 →L[ℝ] ℰ) - (Z mn.2 ω : 𝒞 →L[ℝ] ℰ)‖)
        (ENNReal.ofReal 2) P).toReal ≤
        C_fac * r *
          gaugeSubSum hr1
            (compressionFourFlattening F (canonSpan 𝒜 mn.1) (canonSpan ℬ mn.1)
              (canonSpan 𝒞 mn.1) (canonSpan ℰ mn.1))
            (compressionFourFlattening F (canonSpan 𝒜 mn.2) (canonSpan ℬ mn.2)
              (canonSpan 𝒞 mn.2) (canonSpan ℰ mn.2))) :
    CauchySeq fun m ↦ (ENNReal.ofReal_ofNat 2 ▸ hZ_mem zero_lt_two m : MemLp (Z m) 2 P).toLp
      (Z m) := by
  obtain ⟨r, hr, hr1, hF⟩ := hSch
  have hz : Tendsto (fun mn : ℕ × ℕ ↦ C_fac * r * gaugeSubSum hr1
      (compressionFourFlattening F (canonSpan 𝒜 mn.1) (canonSpan ℬ mn.1)
        (canonSpan 𝒞 mn.1) (canonSpan ℰ mn.1))
      (compressionFourFlattening F (canonSpan 𝒜 mn.2) (canonSpan ℬ mn.2)
        (canonSpan 𝒞 mn.2) (canonSpan ℰ mn.2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_compression_sub_eLpNorm_zero F hr1 (by linarith) hF
      (canonSpan 𝒜) (canonSpan ℬ) (canonSpan 𝒞) (canonSpan ℰ)
      (tendsto_canonSpan_starProjection 𝒜) (tendsto_canonSpan_starProjection ℬ)
      (tendsto_canonSpan_starProjection 𝒞) (tendsto_canonSpan_starProjection ℰ)).const_mul
      (C_fac * r)
  have hZ2 : ∀ m, MemLp (Z m) 2 P := fun m ↦ ENNReal.ofReal_ofNat 2 ▸ hZ_mem zero_lt_two m
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  refine (squeeze_zero (f := fun mn : ℕ × ℕ ↦ (eLpNorm (Z mn.1 - Z mn.2) 2 P).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun mn ↦ ?_) hz).congr fun mn ↦ ?_
  · rw [← ENNReal.ofReal_ofNat 2, ← eLpNorm_opSubNorm_eq
      ((hZ_mem zero_lt_two mn.1).sub (hZ_mem zero_lt_two mn.2)).aestronglyMeasurable]
    exact hsub hr1 hF hr mn
  · rw [dist_eq_norm, ← MemLp.toLp_sub (hZ2 mn.1) (hZ2 mn.2),
      Lp.norm_toLp _ ((hZ2 mn.1).sub (hZ2 mn.2))]

/-- Simultaneous `L^p` membership and convergence to the `L^2` limit `L2` for `2 ≤ p ≤ r`. -/
lemma memLp_and_tendsto_canon [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)}
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hZ_mem : ∀ {q : ℝ}, 0 < q → ∀ m, MemLp (Z m) (ENNReal.ofReal q) P) (C_fac : ℝ)
    {L2 : Lp ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) 2 P}
    (hL2 : Tendsto (fun m ↦ (ENNReal.ofReal_ofNat 2 ▸ hZ_mem zero_lt_two m :
      MemLp (Z m) 2 P).toLp (Z m)) atTop (𝓝 L2))
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r) (hF : IsSchatten r hr1 F.f1 ∧
      IsSchatten r hr1 F.f2 ∧ IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4)
    (hsub : ∀ mn : ℕ × ℕ,
      (eLpNorm (fun ω ↦ ‖(Z mn.1 ω : 𝒞 →L[ℝ] ℰ) - (Z mn.2 ω : 𝒞 →L[ℝ] ℰ)‖)
        (ENNReal.ofReal p) P).toReal ≤
      C_fac * r *
        gaugeSubSum hr1
          (compressionFourFlattening F (canonSpan 𝒜 mn.1) (canonSpan ℬ mn.1)
            (canonSpan 𝒞 mn.1) (canonSpan ℰ mn.1))
          (compressionFourFlattening F (canonSpan 𝒜 mn.2) (canonSpan ℬ mn.2)
            (canonSpan 𝒞 mn.2) (canonSpan ℰ mn.2))) :
    MemLp (⇑L2) (ENNReal.ofReal p) P ∧
      Tendsto (fun m ↦ eLpNorm (Z m - ⇑L2) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  let _ : CompleteSpace ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) := completeSpace_compactOperator
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  obtain ⟨Lp_lim, hLp_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_canon_Lp F hZ_mem C_fac hp hpr hr1 hF hsub)
  have h_eLp_p : Tendsto (fun m ↦ eLpNorm (Z m - ⇑Lp_lim) (ENNReal.ofReal p) P) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun m ↦ (hZ_mem (by linarith) m).toLp (Z m))
      (⇑Lp_lim) (Lp.memLp Lp_lim)).1
      ((Lp.toLp_coeFn Lp_lim (Lp.memLp Lp_lim)) ▸ hLp_lim)).congr'
      (Filter.Eventually.of_forall fun m ↦
        eLpNorm_congr_ae ((hZ_mem (by linarith) m).coeFn_toLp.sub EventuallyEq.rfl))
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp
  have hLp_2_mem : MemLp (⇑Lp_lim) 2 P := (Lp.memLp Lp_lim).mono_exponent h2p
  have hae : (⇑L2 : Ω → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) =ᵐ[P] ⇑Lp_lim := by
    rw [tendsto_nhds_unique hL2 ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Z _ (⇑Lp_lim) hLp_2_mem).2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_eLp_p
        (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le h2p)))]
    exact hLp_2_mem.coeFn_toLp
  exact ⟨(Lp.memLp Lp_lim).ae_eq hae.symm, h_eLp_p.congr' (Filter.Eventually.of_forall fun m ↦
    eLpNorm_congr_ae (EventuallyEq.rfl.sub hae.symm))⟩

end CanonEngine

end ChaosExtensionHelpers

/-! ### 3. Decoupled Second-Chaos Extension (`thm:four-abstract`) -/

section DecoupledExtension

/-- `L^q` (`0 < q`) membership of `finiteCompressionDecoupledChaos`. -/
lemma memLp_finiteCompressionDecoupledChaos {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂]
    [InnerProductSpace ℝ ℋ₂] [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)} (hW1 : IsIsonormalProcess W1 P)
    (hW2 : IsIsonormalProcess W2 P) (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ) {m₁ m₂ m₃ m₄ : ℕ}
    (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ)
    {q : ℝ} (hq : 0 < q) :
    MemLp (fun ω ↦ finiteCompressionDecoupledChaos W1 W2 H a b c d ω) (ENNReal.ofReal q) P := by
  let K i j : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
    ⟨finiteCompressionOp H c d (a i) (b j),
      isCompactOperator_finiteCompressionOp H c d (a i) (b j)⟩
  rw [show (fun ω ↦ finiteCompressionDecoupledChaos W1 W2 H a b c d ω) = fun ω ↦
      ∑ i : Fin m₁, ∑ j : Fin m₂, (W1 (a i) ω * W2 (b j) ω - 0) • K i j from
    funext fun _ ↦ Subtype.ext <| by
      simp [K, coe_finiteCompressionDecoupledChaos, finiteRankDecoupledChaos_eq_sum]]
  exact memLp_doubleSum_isonormal hW1 hW2 a b (fun _ _ ↦ 0) K hq

variable {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
  [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
  [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
  [SeparableSpace ℋ₁] [SeparableSpace ℋ₂] [SeparableSpace 𝒞] [SeparableSpace ℰ]
  [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}

private def canonDecoupledSeq (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ))
    (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ) (m : ℕ) (ω : Ω) :
    ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
  finiteCompressionDecoupledChaos W1 W2 H
    (canonBasis ℋ₁ m) (canonBasis ℋ₂ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω

private lemma cauchySeq_canonDecoupledSeq_L2 (hW1 : IsIsonormalProcess W1 P)
    (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    CauchySeq fun m ↦ (memLp_two_ofReal
      (memLp_finiteCompressionDecoupledChaos hW1 hW2 H _ _ _ _ zero_lt_two)).toLp
        (canonDecoupledSeq W1 W2 H m) :=
  let _ := hW1.isProbabilityMeasure
  cauchySeq_canon_L2 F (fun _ _ ↦ memLp_finiteCompressionDecoupledChaos hW1 hW2 H _ _ _ _ ‹_›)
    8 hSch fun hr1 hF hr mn ↦ norm_sub_finiteCompressionDecoupledChaos_le hW1 hW2 hindep F F
      (orthonormal_canonBasis ℋ₁ mn.1) (orthonormal_canonBasis ℋ₂ mn.1)
      (orthonormal_canonBasis 𝒞 mn.1) (orthonormal_canonBasis ℰ mn.1)
      (orthonormal_canonBasis ℋ₁ mn.2) (orthonormal_canonBasis ℋ₂ mn.2)
      (orthonormal_canonBasis 𝒞 mn.2) (orthonormal_canonBasis ℰ mn.2) le_rfl hr hr1 hF hF

/-- `L²(Ω; 𝒦(𝒞, ℰ))` class representing the decoupled second-chaos extension. -/
def decoupledChaosLp (hW1 : IsIsonormalProcess W1 P)
    (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    Lp ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) 2 P :=
  limitLpCompact _ (cauchySeq_canonDecoupledSeq_L2 hW1 hW2 hindep F hSch)

/-- Canonical finite-rank compressions converge in `L²(Ω; 𝒦(𝒞, ℰ))` to `decoupledChaosLp`. -/
lemma tendsto_canonDecoupled_toLp (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    (hmem : ∀ m, MemLp (fun ω ↦ finiteCompressionDecoupledChaos W1 W2 H
      (canonBasis ℋ₁ m) (canonBasis ℋ₂ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω) 2 P) :
    Tendsto (fun m ↦ (hmem m).toLp _) atTop (𝓝 (decoupledChaosLp hW1 hW2 hindep F hSch)) := by
  unfold decoupledChaosLp
  exact tendsto_limitLpCompact _ (cauchySeq_canonDecoupledSeq_L2 hW1 hW2 hindep F hSch)

/-- Compact-operator-valued decoupled second-chaos extension `Z_H : Ω → 𝒦(𝒞, ℰ)` constructed by
`L²(Ω; 𝒦(𝒞, ℰ))` completion of finite-rank compressions. -/
def decoupledChaosOperator (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) (ω : Ω) :
    ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) := decoupledChaosLp hW1 hW2 hindep F hSch ω

lemma decoupledChaosOperator_def (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    decoupledChaosOperator hW1 hW2 hindep F hSch = ⇑(decoupledChaosLp hW1 hW2 hindep F hSch) := by
  unfold decoupledChaosOperator; rfl

@[simp, grind =]
lemma decoupledChaosOperator_apply (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) (ω : Ω) :
    decoupledChaosOperator hW1 hW2 hindep F hSch ω =
      decoupledChaosLp hW1 hW2 hindep F hSch ω :=
  congrFun (decoupledChaosOperator_def hW1 hW2 hindep F hSch) ω

section DecoupledTheorems

variable (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
  (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)

/-- Strong `P`-a.e. measurability of `decoupledChaosOperator`. -/
theorem aestronglyMeasurable_decoupledChaosOperator {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    AEStronglyMeasurable (decoupledChaosOperator hW1 hW2 hindep F hSch) P := by
  rw [decoupledChaosOperator_def]; exact Lp.aestronglyMeasurable _

private lemma memLp_and_tendsto_canonDecoupled {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r) (hF : IsSchatten r hr1 F.f1 ∧
      IsSchatten r hr1 F.f2 ∧ IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    MemLp (decoupledChaosOperator hW1 hW2 hindep F hSch) (ENNReal.ofReal p) P ∧ Tendsto (fun m ↦
      eLpNorm (canonDecoupledSeq W1 W2 H m - decoupledChaosOperator hW1 hW2 hindep F hSch)
        (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  let _ := hW1.isProbabilityMeasure
  rw [decoupledChaosOperator_def]
  exact memLp_and_tendsto_canon F (fun _ _ ↦ memLp_finiteCompressionDecoupledChaos hW1 hW2 H
      _ _ _ _ ‹_›) 8 (tendsto_limitLpCompact _ _) hp hpr hr1 hF fun mn ↦
    norm_sub_finiteCompressionDecoupledChaos_le hW1 hW2 hindep F F
      (orthonormal_canonBasis ℋ₁ mn.1) (orthonormal_canonBasis ℋ₂ mn.1)
      (orthonormal_canonBasis 𝒞 mn.1) (orthonormal_canonBasis ℰ mn.1)
      (orthonormal_canonBasis ℋ₁ mn.2) (orthonormal_canonBasis ℋ₂ mn.2)
      (orthonormal_canonBasis 𝒞 mn.2) (orthonormal_canonBasis ℰ mn.2) hp hpr hr1 hF hF

/-- `L^p(Ω; 𝒦(𝒞, ℰ))` membership of `decoupledChaosOperator` for `2 ≤ p ≤ r`. -/
theorem memLp_decoupledChaosOperator {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r)
    (hr1 : 1 ≤ r := by linarith) (hf1 : IsSchatten r hr1 F.f1) (hf2 : IsSchatten r hr1 F.f2)
    (hf3 : IsSchatten r hr1 F.f3) (hf4 : IsSchatten r hr1 F.f4) :
    MemLp (decoupledChaosOperator hW1 hW2 hindep F hSch) (ENNReal.ofReal p) P :=
  (memLp_and_tendsto_canonDecoupled hW1 hW2 hindep F hSch hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩).1

/-- Any strongly-convergent sequence of finite-rank orthonormal compressions converges in
`L^p(Ω; 𝒦(𝒞, ℰ))` (`2 ≤ p ≤ r`) to `decoupledChaosOperator`. -/
theorem tendsto_decoupledChaosOperator_of_compression
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r)
    (hr1 : 1 ≤ r := by linarith) (hf1 : IsSchatten r hr1 F.f1) (hf2 : IsSchatten r hr1 F.f2)
    (hf3 : IsSchatten r hr1 F.f3) (hf4 : IsSchatten r hr1 F.f4) {mA mB mC mE : ℕ → ℕ}
    (a : ∀ m, Fin (mA m) → ℋ₁) (b : ∀ m, Fin (mB m) → ℋ₂)
    (c : ∀ m, Fin (mC m) → 𝒞) (d : ∀ m, Fin (mE m) → ℰ)
    (ha : ∀ m, Orthonormal ℝ (a m)) (hb : ∀ m, Orthonormal ℝ (b m))
    (hc : ∀ m, Orthonormal ℝ (c m)) (hd : ∀ m, Orthonormal ℝ (d m))
    (hKA : ∀ x : ℋ₁, Tendsto (fun m ↦ ∑ i : Fin (mA m), ⟪x, a m i⟫ • a m i) atTop (𝓝 x))
    (hKB : ∀ y : ℋ₂, Tendsto (fun m ↦ ∑ j : Fin (mB m), ⟪y, b m j⟫ • b m j) atTop (𝓝 y))
    (hKC : ∀ z : 𝒞, Tendsto (fun m ↦ ∑ k : Fin (mC m), ⟪z, c m k⟫ • c m k) atTop (𝓝 z))
    (hKE : ∀ w : ℰ, Tendsto (fun m ↦ ∑ l : Fin (mE m), ⟪w, d m l⟫ • d m l) atTop (𝓝 w)) :
    Tendsto (fun m ↦ (eLpNorm (fun ω ↦
      ‖(finiteCompressionDecoupledChaos W1 W2 H (a m) (b m) (c m) (d m) ω : 𝒞 →L[ℝ] ℰ) -
        (decoupledChaosOperator hW1 hW2 hindep F hSch ω : 𝒞 →L[ℝ] ℰ)‖)
      (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
  let _ := hW1.isProbabilityMeasure
  have ⟨hL, hc0⟩ :=
    memLp_and_tendsto_canonDecoupled hW1 hW2 hindep F hSch hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩
  have _ := fun m ↦ fdSpan (a m); have _ := fun m ↦ fdSpan (b m)
  have _ := fun m ↦ fdSpan (c m); have _ := fun m ↦ fdSpan (d m)
  exact tendsto_of_compression_common F hr1 ⟨hf1, hf2, hf3, hf4⟩ _ _ _ _
    (tendsto_proj_of_sum ha hKA) (tendsto_proj_of_sum hb hKB) (tendsto_proj_of_sum hc hKC)
    (tendsto_proj_of_sum hd hKE) hp hpr
    (fun m ↦ memLp_finiteCompressionDecoupledChaos hW1 hW2 H _ _ _ _ (by linarith))
    (fun m ↦ memLp_finiteCompressionDecoupledChaos hW1 hW2 H _ _ _ _ (by linarith)) hL hc0 8
    fun m ↦ norm_sub_finiteCompressionDecoupledChaos_le hW1 hW2 hindep F F (ha m) (hb m) (hc m)
      (hd m) (orthonormal_canonBasis ℋ₁ m) (orthonormal_canonBasis ℋ₂ m)
      (orthonormal_canonBasis 𝒞 m) (orthonormal_canonBasis ℰ m)
      hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩ ⟨hf1, hf2, hf3, hf4⟩

/-- **Theorem `thm:four-abstract`, `\eqref{eq:abstract-bound}` (decoupled case):** for `2 ≤ p ≤ r`
and `F₁, F₂, F₃, F₄ ∈ 𝔖_r`, `‖ ‖Z_H‖_{𝒞 → ℰ} ‖_{L^p(Ω)} ≤ 8 * r * ∑_{j=1}^4 ‖F_j‖_{𝔖_r}`. -/
theorem eLpNorm_opNorm_decoupledChaos_le {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r := by linarith)
    (hf1 : IsSchatten r hr1 F.f1) (hf2 : IsSchatten r hr1 F.f2)
    (hf3 : IsSchatten r hr1 F.f3) (hf4 : IsSchatten r hr1 F.f4) :
    (eLpNorm (fun ω ↦ ‖((decoupledChaosOperator hW1 hW2 hindep F hSch ω :
      ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ)‖) (ENNReal.ofReal p) P).toReal ≤
      8 * r * (((schatten ℝ r hr1).gauge F.f1).toReal + ((schatten ℝ r hr1).gauge F.f2).toReal +
        ((schatten ℝ r hr1).gauge F.f3).toReal + ((schatten ℝ r hr1).gauge F.f4).toReal) :=
  let _ := hW1.isProbabilityMeasure
  let ⟨hmemL, ht⟩ :=
    memLp_and_tendsto_canonDecoupled hW1 hW2 hindep F hSch hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩
  eLpNorm_opNorm_le_of_tendsto hp
    (fun _ ↦ memLp_finiteCompressionDecoupledChaos hW1 hW2 H _ _ _ _ (by linarith)) hmemL ht
    fun m ↦ eLpNorm_opNorm_finiteCompressionDecoupledChaos_le hW1 hW2 hindep F
      (orthonormal_canonBasis ℋ₁ m) (orthonormal_canonBasis ℋ₂ m)
      (orthonormal_canonBasis 𝒞 m) (orthonormal_canonBasis ℰ m) hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩

private lemma memLp_canonDecoupledSeq_sys (hW1 : IsIsonormalProcess W1 P)
    (hW2 : IsIsonormalProcess W2 P) {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ}
    (_ : FourFlatteningSystem H) (m : ℕ) :
    MemLp (fun ω ↦ finiteCompressionDecoupledChaos W1 W2 H
      (canonBasis ℋ₁ m) (canonBasis ℋ₂ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω) 2 P :=
  memLp_two_ofReal (memLp_finiteCompressionDecoupledChaos hW1 hW2 H
    (canonBasis ℋ₁ m) (canonBasis ℋ₂ m) (canonBasis 𝒞 m) (canonBasis ℰ m) zero_lt_two)

/-- Additivity of `decoupledChaosOperator` almost everywhere. -/
theorem decoupledChaosOperator_add_ae {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
    (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂)
    (hSchAdd : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (addFourFlattening F₁ F₂) :=
      hasFourFlatteningSchatten_add_exists hSch₁ hSch₂) :
    decoupledChaosOperator hW1 hW2 hindep (addFourFlattening F₁ F₂) hSchAdd =ᵐ[P]
      fun ω ↦ decoupledChaosOperator hW1 hW2 hindep F₁ hSch₁ ω +
        decoupledChaosOperator hW1 hW2 hindep F₂ hSch₂ ω := by
  simp only [decoupledChaosOperator_def]
  exact limitLp_bin_ae (op := (· + ·)) Lp.coeFn_add continuous_add
    (memLp_canonDecoupledSeq_sys hW1 hW2 F₁) (memLp_canonDecoupledSeq_sys hW1 hW2 F₂)
    (memLp_canonDecoupledSeq_sys hW1 hW2 (addFourFlattening F₁ F₂))
    (tendsto_canonDecoupled_toLp hW1 hW2 hindep F₁ hSch₁ (memLp_canonDecoupledSeq_sys hW1 hW2 F₁))
    (tendsto_canonDecoupled_toLp hW1 hW2 hindep F₂ hSch₂ (memLp_canonDecoupledSeq_sys hW1 hW2 F₂))
    (tendsto_canonDecoupled_toLp hW1 hW2 hindep (addFourFlattening F₁ F₂) hSchAdd
      (memLp_canonDecoupledSeq_sys hW1 hW2 (addFourFlattening F₁ F₂)))
    fun m ω ↦ finiteCompressionDecoupledChaos_add W1 W2 H₁ H₂
      (canonBasis ℋ₁ m) (canonBasis ℋ₂ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω

/-- Subtraction linearity of `decoupledChaosOperator` almost everywhere. -/
theorem decoupledChaosOperator_sub_ae {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
    (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂)
    (hSchSub : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (subFourFlattening F₁ F₂) :=
      hasFourFlatteningSchatten_sub_exists hSch₁ hSch₂) :
    decoupledChaosOperator hW1 hW2 hindep (subFourFlattening F₁ F₂) hSchSub =ᵐ[P]
      fun ω ↦ decoupledChaosOperator hW1 hW2 hindep F₁ hSch₁ ω -
        decoupledChaosOperator hW1 hW2 hindep F₂ hSch₂ ω := by
  simp only [decoupledChaosOperator_def]
  exact limitLp_bin_ae (op := (· - ·)) Lp.coeFn_sub continuous_sub
    (memLp_canonDecoupledSeq_sys hW1 hW2 F₁) (memLp_canonDecoupledSeq_sys hW1 hW2 F₂)
    (memLp_canonDecoupledSeq_sys hW1 hW2 (subFourFlattening F₁ F₂))
    (tendsto_canonDecoupled_toLp hW1 hW2 hindep F₁ hSch₁ (memLp_canonDecoupledSeq_sys hW1 hW2 F₁))
    (tendsto_canonDecoupled_toLp hW1 hW2 hindep F₂ hSch₂ (memLp_canonDecoupledSeq_sys hW1 hW2 F₂))
    (tendsto_canonDecoupled_toLp hW1 hW2 hindep (subFourFlattening F₁ F₂) hSchSub
      (memLp_canonDecoupledSeq_sys hW1 hW2 (subFourFlattening F₁ F₂)))
    fun m ω ↦ finiteCompressionDecoupledChaos_sub W1 W2 H₁ H₂
      (canonBasis ℋ₁ m) (canonBasis ℋ₂ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω

/-- Scalar homogeneity of `decoupledChaosOperator` almost everywhere. -/
theorem decoupledChaosOperator_smul_ae (c : ℝ) {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    (hSchSmul : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (smulFourFlattening c F) :=
      hasFourFlatteningSchatten_smul_exists c hSch) :
    decoupledChaosOperator hW1 hW2 hindep (smulFourFlattening c F) hSchSmul =ᵐ[P]
      fun ω ↦ c • decoupledChaosOperator hW1 hW2 hindep F hSch ω := by
  simp only [decoupledChaosOperator_def]
  exact limitLp_smul_ae c
    (memLp_canonDecoupledSeq_sys hW1 hW2 F)
    (memLp_canonDecoupledSeq_sys hW1 hW2 (smulFourFlattening c F))
    (tendsto_canonDecoupled_toLp hW1 hW2 hindep F hSch (memLp_canonDecoupledSeq_sys hW1 hW2 F))
    (tendsto_canonDecoupled_toLp hW1 hW2 hindep (smulFourFlattening c F) hSchSmul
      (memLp_canonDecoupledSeq_sys hW1 hW2 (smulFourFlattening c F)))
    fun m ω ↦ finiteCompressionDecoupledChaos_smul W1 W2 c H
      (canonBasis ℋ₁ m) (canonBasis ℋ₂ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω

/-- Continuous extension bound (`thm:four-abstract`) on decoupled differences. -/
theorem eLpNorm_opNorm_decoupledChaos_sub_le {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
    (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂) {p r : ℝ} (hp : 2 ≤ p)
    (hpr : p ≤ r) (hr1 : 1 ≤ r := by linarith) (hf1 : IsSchatten r hr1 (F₁.f1 - F₂.f1))
    (hf2 : IsSchatten r hr1 (F₁.f2 - F₂.f2)) (hf3 : IsSchatten r hr1 (F₁.f3 - F₂.f3))
    (hf4 : IsSchatten r hr1 (F₁.f4 - F₂.f4)) :
    (eLpNorm (fun ω ↦ ‖((decoupledChaosOperator hW1 hW2 hindep F₁ hSch₁ ω :
        ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ) -
      ((decoupledChaosOperator hW1 hW2 hindep F₂ hSch₂ ω :
        ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ)‖) (ENNReal.ofReal p) P).toReal ≤
      8 * r * (((schatten ℝ r hr1).gauge (F₁.f1 - F₂.f1)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f2 - F₂.f2)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f3 - F₂.f3)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f4 - F₂.f4)).toReal) :=
  eLpNorm_opNorm_sub_ae_le
      (decoupledChaosOperator_sub_ae hW1 hW2 hindep F₁ F₂ hSch₁ hSch₂ _) <| by
    simpa only [subFourFlattening_f1, subFourFlattening_f2, subFourFlattening_f3,
      subFourFlattening_f4] using eLpNorm_opNorm_decoupledChaos_le hW1 hW2 hindep
      (subFourFlattening F₁ F₂) (hasFourFlatteningSchatten_sub_exists hSch₁ hSch₂) hp hpr hr1
      ((subFourFlattening_f1 F₁ F₂).symm ▸ hf1) ((subFourFlattening_f2 F₁ F₂).symm ▸ hf2)
      ((subFourFlattening_f3 F₁ F₂).symm ▸ hf3) ((subFourFlattening_f4 F₁ F₂).symm ▸ hf4)

end DecoupledTheorems

end DecoupledExtension

end Papers.arxiv_2606_26065
