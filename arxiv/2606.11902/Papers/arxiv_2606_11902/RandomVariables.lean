module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Pawlowitsch, Stefan Schrott,
   Daniel Toneian, "Delta-Epsilon-Common Knowledge and Quantitative Agreement Theorems",
   arXiv:2606.11902 (v1), https://arxiv.org/abs/2606.11902. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11902.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique

/-!
# Nielsen's Agreement Theorem and Global $\varepsilon$-Common Information

This module formalizes Sections 4.1 and 4.2 of Pawlowitsch, Schrott, and Toneian
(`arXiv:2606.11902v1`), developing Nielsen's agreement theorem for conditional expectations on
common-knowledge sets and the global $L^2$ quantitative agreement theorem under $\varepsilon$-common
information under standard Lean axioms.

## Main declarations

- **Nielsen's agreement theorem**: `theo_aumann_nielsen`, showing that for an integrable random
  variable $X$, $\mu[X \mid G_i] = \mu[X \mid G_1 \sqcap G_2]$ almost surely on the common
  knowledge set of $\mu[X \mid G_i]$ for $i \in \{1, 2\}$, and hence $\mu[X \mid G_1] =
  \mu[X \mid G_2]$ almost surely on their intersection.
- **Global quantitative agreement**: `lemma_hilbert`, `theo_globalaumann`, `theo_globalaumann_zero`,
  and `theo_globalaumann_of_isCommonInfo`, establishing the Hilbert-space bound and showing that if
  $\mu[X \mid G_1]$ and $\mu[X \mid G_2]$ are $\varepsilon$-common information, then
  $\mathbb{E}[(\mu[X \mid G_1] - \mu[X \mid G_2])^2] \le 2 \sqrt{\varepsilon \,
  \mathrm{Var}[X; \mu]}$.

## Source correspondence

Source file: `arxiv_version.tex` (`arXiv:2606.11902v1`):

- Section 4.1: `\label{theo:aumann_nielsen}`: `theo_aumann_nielsen`.
- Section 4.2:
  - `\label{lemma:hilbert}`: `lemma_hilbert`.
  - `\label{theo:globalaumann}`: `theo_globalaumann`, `theo_globalaumann_zero`,
    `theo_globalaumann_of_isCommonInfo`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology symmDiff

namespace Papers.arxiv_2606_11902

/-! ### Section 4.1: Nielsen's Agreement Theorem for Random Variables -/

section NielsenAgreement

private theorem condExp_ae_eq_condExp_inf_of_rvCommonKnowledgeSet {Ω : Type*}
    {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG₁ : G₁ ≤ m₀) {X : Ω → ℝ} (hX : Integrable X μ) :
    ∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₁]) →
      (μ[X | G₁]) ω = (μ[X | G₁ ⊓ G₂]) ω := by
  let K : Set Ω := rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₁])
  have hKm : MeasurableSet[G₁ ⊓ G₂] K := rvCommonKnowledgeSet_measurableSet hG₁ (μ[X | G₁])
  have hKind : Measurable[G₁ ⊓ G₂] (K.indicator (μ[X | G₁])) :=
    rvCommonKnowledgeSet_measurable_indicator hG₁ (μ[X | G₁])
  have hinf_le : G₁ ⊓ G₂ ≤ m₀ := inf_le_left.trans hG₁
  have hKm₀ : MeasurableSet[m₀] K := hinf_le K hKm
  let f₁ : Ω → ℝ := K.indicator (μ[X | G₁])
  let f₂ : Ω → ℝ := K.indicator (μ[X | G₁ ⊓ G₂])
  have hf₁_sm : StronglyMeasurable[G₁ ⊓ G₂] f₁ := hKind.stronglyMeasurable
  have hf₂_sm : StronglyMeasurable[G₁ ⊓ G₂] f₂ := stronglyMeasurable_condExp.indicator hKm
  have hf₁_int : Integrable f₁ μ := integrable_condExp.indicator hKm₀
  have hf₂_int : Integrable f₂ μ := integrable_condExp.indicator hKm₀
  have hset : ∀ s : Set Ω, MeasurableSet[G₁ ⊓ G₂] s →
      ∫ ω in s, f₁ ω ∂μ = ∫ ω in s, f₂ ω ∂μ := by
    intro s hs
    have hsK : MeasurableSet[G₁ ⊓ G₂] (s ∩ K) := hs.inter hKm
    have hsK₁ : MeasurableSet[G₁] (s ∩ K) := (inf_le_left : G₁ ⊓ G₂ ≤ G₁) (s ∩ K) hsK
    rw [setIntegral_indicator hKm₀, setIntegral_indicator hKm₀,
      setIntegral_condExp hG₁ hX hsK₁, ← setIntegral_condExp hinf_le hX hsK]
  have hce₁ : f₁ =ᵐ[μ] μ[f₁ | G₁ ⊓ G₂] :=
    (condExp_of_stronglyMeasurable hinf_le hf₁_sm hf₁_int).symm.eventuallyEq
  have hce₂ : f₂ =ᵐ[μ] μ[f₁ | G₁ ⊓ G₂] :=
    ae_eq_condExp_of_forall_setIntegral_eq hinf_le hf₁_int
      (fun _ _ _ ↦ hf₂_int.integrableOn) (fun s hs _ ↦ (hset s hs).symm)
      hf₂_sm.aestronglyMeasurable
  filter_upwards [hce₁.trans hce₂.symm] with ω hω hωK
  have hω' := hω; dsimp only [f₁, f₂] at hω'
  rw [Set.indicator_of_mem hωK, Set.indicator_of_mem hωK] at hω'; exact hω'

/-- Nielsen's agreement theorem: for an integrable random variable $X$ and sub-$\sigma$-algebras
$G_1, G_2 \le m_0$, the conditional expectation $\mu[X \mid G_i]$ agrees $\mu$-almost surely with
$\mu[X \mid G_1 \sqcap G_2]$ on the common knowledge event $K(\mu[X \mid G_i])$, and hence
$\mu[X \mid G_1] = \mu[X \mid G_2]$ $\mu$-almost surely on
$K(\mu[X \mid G_1]) \cap K(\mu[X \mid G_2])$ (`\label{theo:aumann_nielsen}`). -/
theorem theo_aumann_nielsen {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hX : Integrable X μ) :
    (∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₁]) →
      (μ[X | G₁]) ω = (μ[X | G₁ ⊓ G₂]) ω) ∧
    (∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₂]) →
      (μ[X | G₂]) ω = (μ[X | G₁ ⊓ G₂]) ω) ∧
    (∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₁]) ∩
        rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₂]) →
      (μ[X | G₁]) ω = (μ[X | G₂]) ω) := by
  have h1 := condExp_ae_eq_condExp_inf_of_rvCommonKnowledgeSet (G₂ := G₂) hG₁ hX
  have h2_raw := condExp_ae_eq_condExp_inf_of_rvCommonKnowledgeSet (G₂ := G₁) hG₂ hX
  have h2 : ∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₂]) →
      (μ[X | G₂]) ω = (μ[X | G₁ ⊓ G₂]) ω := by
    rw [rvCommonKnowledgeSet_comm μ G₁ G₂ (μ[X | G₂]), inf_comm G₁ G₂]; exact h2_raw
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h1, h2] with ω hω1 hω2 ⟨hmem1, hmem2⟩
  exact (hω1 hmem1).trans (hω2 hmem2).symm

end NielsenAgreement

/-! ### Section 4.2: Common Information and $\varepsilon$-Common Information -/

section GlobalAgreement

private theorem integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  memLp_one_iff_integrable.1 (hf.mul hg)

private theorem integral_mul_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  let A : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  let B : ℝ := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hf2_int := hf.integrable_sq
  have hg2_int := hg.integrable_sq
  have hfg_int := integrable_mul_of_memLp_two hf hg
  have hA_sq : A ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))
  have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))
  by_cases hAB : A * B = 0
  · rw [hAB]
    have h_zero_mul : ∀ {u v : Ω → ℝ}, MemLp u 2 μ → MemLp v 2 μ →
        ∫ ω, u ω ^ 2 ∂μ = 0 → ∫ ω, u ω * v ω ∂μ ≤ 0 := by
      intro u v hu _ hu0
      have hae : (fun ω ↦ u ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _)
          hu.integrable_sq).1 hu0
      have hprod0 : (fun ω ↦ u ω * v ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with ω hω
        have h0 : u ω ^ 2 = 0 := hω; simp [sq_eq_zero_iff.1 h0]
      rw [integral_congr_ae hprod0, integral_zero]
    rcases mul_eq_zero.1 hAB with hA0 | hB0
    · exact h_zero_mul hf hg (by rw [← hA_sq, hA0, sq, mul_zero])
    · simpa only [mul_comm] using h_zero_mul hg hf (by rw [← hB_sq, hB0, sq, mul_zero])
  · have hAB_pos : 0 < A * B :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hAB)
    have h_nonneg : 0 ≤ ∫ ω, (B * f ω - A * g ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have h_exp : (fun ω ↦ (B * f ω - A * g ω) ^ 2) =
        fun ω ↦ (B ^ 2 * f ω ^ 2 + A ^ 2 * g ω ^ 2) - 2 * A * B * (f ω * g ω) := by
      ext ω; ring
    have h_sub := integral_sub ((hf2_int.const_mul (B ^ 2)).add (hg2_int.const_mul (A ^ 2)))
      (hfg_int.const_mul (2 * A * B))
    have h_add := integral_add (hf2_int.const_mul (B ^ 2)) (hg2_int.const_mul (A ^ 2))
    simp only [Pi.add_apply, integral_const_mul] at h_sub h_add
    rw [h_exp, h_sub, h_add, ← hA_sq, ← hB_sq] at h_nonneg
    nlinarith

private theorem sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  let A : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  let B : ℝ := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hf2_int := hf.integrable_sq
  have hg2_int := hg.integrable_sq
  have hfg_int := integrable_mul_of_memLp_two hf hg
  have h_exp : (fun ω ↦ (f ω + g ω) ^ 2) =
      fun ω ↦ (f ω ^ 2 + g ω ^ 2) + 2 * (f ω * g ω) := by ext ω; ring
  have hcs := integral_mul_le_sqrt_integral_sq hf hg
  have h_sq_le : ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤ (A + B) ^ 2 := by
    have h_add1 := integral_add (hf2_int.add hg2_int) (hfg_int.const_mul 2)
    have h_add2 := integral_add hf2_int hg2_int
    simp only [Pi.add_apply, integral_const_mul] at h_add1 h_add2
    rw [h_exp, h_add1, h_add2,
      (Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))).symm,
      (Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))).symm]
    nlinarith
  have h_sqrt := Real.sqrt_le_sqrt h_sq_le
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h_sqrt

/-- Hilbert-space inner-product bound on the $L^2$-distance between two conditional
expectations (`\label{lemma:hilbert}`). -/
theorem lemma_hilbert {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ ≤
      Real.sqrt (∫ ω, ((μ[X | G₁]) ω + (μ[X | G₂]) ω -
        (μ[μ[X | G₁] | G₂]) ω - (μ[μ[X | G₂] | G₁]) ω) ^ 2 ∂μ) *
      Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := by
  let Y₁ : Ω → ℝ := μ[X | G₁]
  let Y₂ : Ω → ℝ := μ[X | G₂]
  let Z₁₂ : Ω → ℝ := μ[Y₁ | G₂]
  let Z₂₁ : Ω → ℝ := μ[Y₂ | G₁]
  have hY₁ : MemLp Y₁ 2 μ := hX.condExp one_le_two
  have hY₂ : MemLp Y₂ 2 μ := hX.condExp one_le_two
  have hZ₁₂ : MemLp Z₁₂ 2 μ := hY₁.condExp one_le_two
  have hZ₂₁ : MemLp Z₂₁ 2 μ := hY₂.condExp one_le_two
  have h11 := (integral_mul_condExp_eq_integral_condExp_mul hG₁ hX hX).symm
  have h22 := (integral_mul_condExp_eq_integral_condExp_mul hG₂ hX hX).symm
  have h12 := integral_mul_condExp hG₂ hY₁ hX
  have h21 := integral_mul_condExp hG₁ hY₂ hX
  have i11 := integrable_mul_of_memLp_two hY₁ hY₁
  have i22 := integrable_mul_of_memLp_two hY₂ hY₂
  have i12 := integrable_mul_of_memLp_two hY₁ hY₂
  have i21 := integrable_mul_of_memLp_two hY₂ hY₁
  have j1 := integrable_mul_of_memLp_two hX hY₁
  have j2 := integrable_mul_of_memLp_two hX hY₂
  have j12 := integrable_mul_of_memLp_two hZ₁₂ hX
  have j21 := integrable_mul_of_memLp_two hZ₂₁ hX
  have h_lhs : (fun ω ↦ (Y₁ ω - Y₂ ω) ^ 2) =
      fun ω ↦ ((Y₁ ω * Y₁ ω + Y₂ ω * Y₂ ω) - Y₁ ω * Y₂ ω) - Y₂ ω * Y₁ ω := by ext ω; ring
  have h_rhs : (fun ω ↦ (Y₁ ω + Y₂ ω - Z₁₂ ω - Z₂₁ ω) * X ω) =
      fun ω ↦ ((X ω * Y₁ ω + X ω * Y₂ ω) - Z₁₂ ω * X ω) - Z₂₁ ω * X ω := by ext ω; ring
  have hl_sub1 := integral_sub ((i11.add i22).sub i12) i21
  have hl_sub2 := integral_sub (i11.add i22) i12
  have hl_add := integral_add i11 i22
  have hr_sub1 := integral_sub ((j1.add j2).sub j12) j21
  have hr_sub2 := integral_sub (j1.add j2) j12
  have hr_add := integral_add j1 j2
  simp only [Pi.sub_apply, Pi.add_apply] at hl_sub1 hl_sub2 hl_add hr_sub1 hr_sub2 hr_add
  have h_eq : ∫ ω, (Y₁ ω - Y₂ ω) ^ 2 ∂μ =
      ∫ ω, (Y₁ ω + Y₂ ω - Z₁₂ ω - Z₂₁ ω) * X ω ∂μ := by
    rw [h_lhs, hl_sub1, hl_sub2, hl_add, h11, h22, h12, h21,
      ← hr_add, ← hr_sub2, ← hr_sub1, ← h_rhs]
  rw [h_eq]
  exact integral_mul_le_sqrt_integral_sq (((hY₁.add hY₂).sub hZ₁₂).sub hZ₂₁) hX

private theorem condExp_sub_const_ae_eq {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {Y : Ω → ℝ} (hY : Integrable Y μ) (c : ℝ) :
    μ[fun ω ↦ Y ω - c | G] =ᵐ[μ] fun ω ↦ (μ[Y | G]) ω - c := by
  have hsub := condExp_sub hY (integrable_const c) G
  have hconst : μ[fun _ : Ω ↦ c | G] = fun _ ↦ c := condExp_const hG c
  filter_upwards [hsub] with ω hω
  change (μ[Y - fun _ ↦ c | G]) ω = (μ[Y | G]) ω - c
  rw [hω, Pi.sub_apply, hconst]

/-- Global quantitative Aumann agreement theorem: if both posteriors $\mu[X \mid G_1]$ and
$\mu[X \mid G_2]$ are $\varepsilon$-common information, then their expected squared difference is
at most $2 \sqrt{\varepsilon \, \mathrm{Var}[X; \mu]}$ (`\label{theo:globalaumann}`). -/
theorem theo_globalaumann {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : IsEpsCommonInfo μ G₁ G₂ ε (μ[X | G₁]))
    (h₂ : IsEpsCommonInfo μ G₁ G₂ ε (μ[X | G₂])) :
    ∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ ≤ 2 * Real.sqrt (ε * Var[X; μ]) := by
  let m : ℝ := ∫ ω, X ω ∂μ
  let X₀ : Ω → ℝ := fun ω ↦ X ω - m
  have hX₀ : MemLp X₀ 2 μ := hX.sub (memLp_const m)
  have hX_int : Integrable X μ := hX.integrable one_le_two
  have hce1 := condExp_sub_const_ae_eq hG₁ hX_int m
  have hce2 := condExp_sub_const_ae_eq hG₂ hX_int m
  have hce12 : μ[μ[X₀ | G₁] | G₂] =ᵐ[μ] fun ω ↦ (μ[μ[X | G₁] | G₂]) ω - m :=
    (condExp_congr_ae hce1).trans (condExp_sub_const_ae_eq hG₂ integrable_condExp m)
  have hce21 : μ[μ[X₀ | G₂] | G₁] =ᵐ[μ] fun ω ↦ (μ[μ[X | G₂] | G₁]) ω - m :=
    (condExp_congr_ae hce2).trans (condExp_sub_const_ae_eq hG₁ integrable_condExp m)
  have hlhs : ∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ =
      ∫ ω, ((μ[X₀ | G₁]) ω - (μ[X₀ | G₂]) ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hce1, hce2] with ω hω1 hω2; rw [hω1, hω2]; ring
  let f : Ω → ℝ := fun ω ↦ (μ[X | G₁]) ω - (μ[μ[X | G₁] | G₂]) ω
  let g : Ω → ℝ := fun ω ↦ (μ[X | G₂]) ω - (μ[μ[X | G₂] | G₁]) ω
  have hcomb : ∫ ω, ((μ[X₀ | G₁]) ω + (μ[X₀ | G₂]) ω -
        (μ[μ[X₀ | G₁] | G₂]) ω - (μ[μ[X₀ | G₂] | G₁]) ω) ^ 2 ∂μ =
      ∫ ω, (f ω + g ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hce1, hce2, hce12, hce21] with ω hω1 hω2 hω12 hω21
    rw [hω1, hω2, hω12, hω21]; dsimp [f, g]; ring
  have hvar : ∫ ω, X₀ ω ^ 2 ∂μ = Var[X; μ] := (variance_eq_integral hX.aemeasurable).symm
  have hhilb := lemma_hilbert hG₁ hG₂ hX₀
  rw [← hlhs, hcomb, hvar] at hhilb
  have hf_mem : MemLp f 2 μ :=
    (hX.condExp one_le_two).sub ((hX.condExp one_le_two).condExp one_le_two)
  have hg_mem : MemLp g 2 μ :=
    (hX.condExp one_le_two).sub ((hX.condExp one_le_two).condExp one_le_two)
  have htri := sqrt_integral_add_sq_le hf_mem hg_mem
  have hf_le : ∫ ω, f ω ^ 2 ∂μ ≤ ε := by
    rw [← integral_condVar_eq_integral_sq_sub hG₂ (hX.condExp one_le_two)]
    exact (isEpsInformed_iff _ _ _ _).1 ((isEpsCommonInfo_iff _ _ _ _ _).1 h₁).2
  have hg_le : ∫ ω, g ω ^ 2 ∂μ ≤ ε := by
    rw [← integral_condVar_eq_integral_sq_sub hG₁ (hX.condExp one_le_two)]
    exact (isEpsInformed_iff _ _ _ _).1 ((isEpsCommonInfo_iff _ _ _ _ _).1 h₂).1
  have h_sum_le : Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤ 2 * Real.sqrt ε := by
    have h1 := Real.sqrt_le_sqrt hf_le; have h2 := Real.sqrt_le_sqrt hg_le; linarith
  have h_mul := mul_le_mul_of_nonneg_right h_sum_le (Real.sqrt_nonneg (Var[X; μ]))
  rw [mul_assoc, ← Real.sqrt_mul hε (Var[X; μ])] at h_mul
  exact hhilb.trans h_mul

/-- When $\varepsilon = 0$ in `theo_globalaumann`, the two conditional expectations agree
$\mu$-almost surely. -/
theorem theo_globalaumann_zero {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (h₁ : IsEpsCommonInfo μ G₁ G₂ 0 (μ[X | G₁]))
    (h₂ : IsEpsCommonInfo μ G₁ G₂ 0 (μ[X | G₂])) :
    μ[X | G₁] =ᵐ[μ] μ[X | G₂] := by
  have hle := theo_globalaumann hG₁ hG₂ hX le_rfl h₁ h₂
  rw [zero_mul, Real.sqrt_zero, mul_zero] at hle
  have hint : Integrable (fun ω ↦ ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2) μ :=
    ((hX.condExp one_le_two).sub (hX.condExp one_le_two)).integrable_sq
  have heq0 : ∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ = 0 :=
    le_antisymm hle (integral_nonneg fun ω ↦ sq_nonneg _)
  have hae0 : (fun ω ↦ ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _) hint).1 heq0
  exact hae0.mono fun ω hω ↦ sub_eq_zero.1 (sq_eq_zero_iff.1 hω)

/-- Under completeness of $G_1$ and $G_2$, if both posteriors $\mu[X \mid G_1]$ and
$\mu[X \mid G_2]$ are common information, they agree $\mu$-almost surely. -/
theorem theo_globalaumann_of_isCommonInfo {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    [IsCompleteSigmaAlgebra μ G₁] [IsCompleteSigmaAlgebra μ G₂]
    {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (h₁ : IsCommonInfo μ G₁ G₂ (μ[X | G₁]))
    (h₂ : IsCommonInfo μ G₁ G₂ (μ[X | G₂])) :
    μ[X | G₁] =ᵐ[μ] μ[X | G₂] := by
  have hm₁ : Measurable[m₀] (μ[X | G₁]) := stronglyMeasurable_condExp.measurable.mono hG₁ le_rfl
  have hm₂ : Measurable[m₀] (μ[X | G₂]) := stronglyMeasurable_condExp.measurable.mono hG₂ le_rfl
  rw [← isEpsCommonInfo_zero_iff_isCommonInfo hG₁ hG₂ hm₁ (hX.condExp one_le_two)] at h₁
  rw [← isEpsCommonInfo_zero_iff_isCommonInfo hG₁ hG₂ hm₂ (hX.condExp one_le_two)] at h₂
  exact theo_globalaumann_zero hG₁ hG₂ hX h₁ h₂

end GlobalAgreement

end Papers.arxiv_2606_11902
