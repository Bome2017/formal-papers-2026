module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.Graphoid
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Conditional Independence Semi-Graphoid Rules, Pi-Systems, and Mean Equivalences

Random-variable conditional independence tools over arbitrary measurable spaces using
`ProbabilityTheory.SubsigmaCondIndep`, together with Dawid's semi-graphoid rules (Table 1 of
`cit_for_llms.tex`), pi-system extension lemmas, conditional-expectation invariance, and the
equivalence between conditional independence and conditional mean independence for finite
categorical variables.

## Main declarations

* `Papers.arxiv_2609_00946.subsigmaCondIndep_comap_iff_condIndepFun`: bridge to Mathlib's
  `CondIndepFun` on standard Borel ambient spaces.
* `Papers.arxiv_2609_00946.subsigmaCondIndep_redundancy_iff`, `condIndep_redundancy_iff`,
  `condIndep_decomposition_right`, `condIndep_weak_union_right`,
  `condIndep_contraction_left`: Dawid's semi-graphoid axioms (Table 1).
* `Papers.arxiv_2609_00946.subsigmaCondIndep_of_piSystem`,
  `Papers.arxiv_2609_00946.subsigmaCondIndep_generateFrom_piSystem_iff`,
  `Papers.arxiv_2609_00946.countable_generatePiSystem`: pi-system extensions without assuming
  standard Borel structure on the ambient probability space.
* `Papers.arxiv_2609_00946.condExp_eq_of_subsigmaCondIndep`,
  `Papers.arxiv_2609_00946.condExp_comp_eq_of_condIndep`: conditional expectation invariance
  from `SubsigmaCondIndep`.
* `Papers.arxiv_2609_00946.catIndicatorVec`,
  `Papers.arxiv_2609_00946.subsigmaCondIndep_comap_fin_iff_condExp_catIndicatorVec`: reduced
  categorical indicator representation and CI/CMI equivalence.

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Table 1 (`\label{tab:dawid_ci_statements}`,
  L1005-1017): Dawid's redundancy, decomposition, weak union, and contraction rules for conditional
  independence.
* `cit_for_llms.tex` (`arXiv:2609.00946v1`), L728-739:
  equivalence between conditional independence and conditional mean independence for finite
  categorical $Y$.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_00946

section BridgesAndDawid

/-- Pullback of a composition `f ∘ g` generates a sub-σ-algebra of the pullback of `g`. -/
lemma comap_comp_le {Ω β δ : Type*} [mβ : MeasurableSpace β] [mδ : MeasurableSpace δ]
    {f : β → δ} (hf : Measurable f) (g : Ω → β) :
    mδ.comap (f ∘ g) ≤ mβ.comap g := by
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

variable {Ω α β γ δ : Type*} [mΩ : MeasurableSpace Ω]
  [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
  [mγ : MeasurableSpace γ] [mδ : MeasurableSpace δ]

/-- On a standard Borel ambient space `Ω`, `SubsigmaCondIndep` of pullback σ-algebras coincides
with Mathlib's `CondIndepFun`. -/
theorem subsigmaCondIndep_comap_iff_condIndepFun [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    SubsigmaCondIndep (mγ.comap Z) (mα.comap X) (mβ.comap Y) μ ↔
      CondIndepFun (mγ.comap Z) hZ.comap_le X Y μ := by
  rw [condIndepFun_iff_condIndep,
    subsigmaCondIndep_iff_condIndep hZ.comap_le hX.comap_le hY.comap_le]

/-- Dawid's Lemma 4.1 (redundancy) at the sub-σ-algebra level: `m₁ ⊥ m₂ | m'` iff
`m₁ ⊥ (m₂ ⊔ m') | m'`. -/
theorem subsigmaCondIndep_redundancy_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) :
    SubsigmaCondIndep m' m₁ m₂ μ ↔ SubsigmaCondIndep m' m₁ (m₂ ⊔ m') μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono_right le_sup_left⟩
  exact SubsigmaCondIndep.sup_right hm' hm₁ hm₂ hm' h
    (subsigmaCondIndep_of_le_right (sup_le hm₂ hm') hm₁ le_sup_right)

/-- Dawid's Lemma 4.1 (redundancy) for random variables: `A ⊥ B | C ↔ A ⊥ (B, C) | C`. -/
theorem condIndep_redundancy_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    SubsigmaCondIndep (mγ.comap C) (mα.comap A) (mβ.comap B) μ ↔
      SubsigmaCondIndep (mγ.comap C) (mα.comap A)
        ((mβ.prod mγ).comap fun ω ↦ (B ω, C ω)) μ := by
  rw [MeasurableSpace.comap_prodMk B C]
  exact subsigmaCondIndep_redundancy_iff hC.comap_le hA.comap_le hB.comap_le

/-- Dawid's Lemma 4.2(i) (right decomposition): `A ⊥ B | C → A ⊥ (f ∘ B) | C`. -/
theorem condIndep_decomposition_right {μ : Measure Ω} {m' : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β} {f : β → δ} (hf : Measurable f)
    (h : SubsigmaCondIndep m' (mα.comap A) (mβ.comap B) μ) :
    SubsigmaCondIndep m' (mα.comap A) (mδ.comap (f ∘ B)) μ :=
  h.mono_right (comap_comp_le hf B)

/-- Dawid's Lemma 4.2(i) (left decomposition): `A ⊥ B | C → (f ∘ A) ⊥ B | C`. -/
theorem condIndep_decomposition_left {μ : Measure Ω} {m' : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β} {f : α → δ} (hf : Measurable f)
    (h : SubsigmaCondIndep m' (mα.comap A) (mβ.comap B) μ) :
    SubsigmaCondIndep m' (mδ.comap (f ∘ A)) (mβ.comap B) μ :=
  h.mono_left (comap_comp_le hf A)

/-- Dawid's Lemma 4.2(ii) (right weak union): `A ⊥ B | m' → A ⊥ B | (m' ⊔ σ(f ∘ B))`. -/
theorem condIndep_weak_union_right {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → α} {B : Ω → β} (hA : Measurable A) (hB : Measurable B)
    {f : β → δ} (hf : Measurable f)
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    (h : SubsigmaCondIndep m' (mα.comap A) (mβ.comap B) μ) :
    SubsigmaCondIndep (m' ⊔ mδ.comap (f ∘ B)) (mα.comap A) (mβ.comap B) μ := by
  have hle : mδ.comap (f ∘ B) ≤ mβ.comap B := comap_comp_le hf B
  have h' : SubsigmaCondIndep m' (mα.comap A) (mβ.comap B ⊔ mδ.comap (f ∘ B)) μ := by
    rwa [sup_of_le_left hle]
  exact h'.weak_union_sup hm' hA.comap_le hB.comap_le (hle.trans hB.comap_le)

/-- Dawid's Lemma 4.2(ii) (left weak union): `A ⊥ B | m' → A ⊥ B | (m' ⊔ σ(f ∘ A))`. -/
theorem condIndep_weak_union_left {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → α} {B : Ω → β} (hA : Measurable A) (hB : Measurable B)
    {f : α → δ} (hf : Measurable f)
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    (h : SubsigmaCondIndep m' (mα.comap A) (mβ.comap B) μ) :
    SubsigmaCondIndep (m' ⊔ mδ.comap (f ∘ A)) (mα.comap A) (mβ.comap B) μ :=
  (condIndep_weak_union_right (mΩ := mΩ) hB hA hf hm' h.symm).symm

/-- Dawid's Lemma 4.3 (left contraction): `A ⊥ B | C` and `D ⊥ B | (A, C)` imply
`(A, D) ⊥ B | C`. -/
theorem condIndep_contraction_left {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → α} {B : Ω → β} {D : Ω → δ}
    (hA : Measurable A) (hB : Measurable B) (hD : Measurable D)
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    (hAB : SubsigmaCondIndep m' (mα.comap A) (mβ.comap B) μ)
    (hDB : SubsigmaCondIndep (mα.comap A ⊔ m') (mδ.comap D) (mβ.comap B) μ) :
    SubsigmaCondIndep m' ((mα.prod mδ).comap fun ω ↦ (A ω, D ω)) (mβ.comap B) μ := by
  rw [MeasurableSpace.comap_prodMk A D]
  exact SubsigmaCondIndep.sup_left hm' hA.comap_le hD.comap_le hB.comap_le hAB hDB

/-- Dawid's Lemma 4.3 (right contraction): `A ⊥ B | C` and `A ⊥ D | (B, C)` imply
`A ⊥ (B, D) | C`. -/
theorem condIndep_contraction_right {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → α} {B : Ω → β} {D : Ω → δ}
    (hA : Measurable A) (hB : Measurable B) (hD : Measurable D)
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    (hAB : SubsigmaCondIndep m' (mα.comap A) (mβ.comap B) μ)
    (hAD : SubsigmaCondIndep (mβ.comap B ⊔ m') (mα.comap A) (mδ.comap D) μ) :
    SubsigmaCondIndep m' (mα.comap A) ((mβ.prod mδ).comap fun ω ↦ (B ω, D ω)) μ := by
  rw [MeasurableSpace.comap_prodMk B D]
  exact SubsigmaCondIndep.sup_right hm' hA.comap_le hB.comap_le hD.comap_le hAB hAD

/-- Any random variable measurable with respect to `m'` is conditionally independent of any
measurable random variable given `m'`. -/
lemma condIndep_of_measurable_left {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → α} {B : Ω → β} (hB : Measurable B)
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hA : Measurable[m'] A) :
    SubsigmaCondIndep m' (mα.comap A) (mβ.comap B) μ :=
  subsigmaCondIndep_of_le_left hm' hA.comap_le hB.comap_le

/-- Any measurable random variable is conditionally independent of an `m'`-measurable random
variable given `m'`. -/
lemma condIndep_of_measurable_right {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → α} {B : Ω → β} (hA : Measurable A)
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hB : Measurable[m'] B) :
    SubsigmaCondIndep m' (mα.comap A) (mβ.comap B) μ :=
  subsigmaCondIndep_of_le_right hm' hA.comap_le hB.comap_le

end BridgesAndDawid

section PiSystemExtension

variable {Ω : Type*}

private lemma indicator_one_integrable {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] {s : Set Ω} (hs : @MeasurableSet Ω mΩ s) :
    Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator hs

private lemma condExp_indicator_le_one {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] {s : Set Ω} (hs : @MeasurableSet Ω mΩ s) {m' : MeasurableSpace Ω}
    (hm' : m' ≤ mΩ) :
    (0 : Ω → ℝ) ≤ᵐ[μ] μ[s.indicator (fun _ ↦ (1 : ℝ)) | m'] ∧
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | m'] ≤ᵐ[μ] (1 : Ω → ℝ) := by
  refine ⟨condExp_nonneg (Eventually.of_forall fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω), ?_⟩
  have hm_le := condExp_mono (m := m') (μ := μ)
    ((integrable_const (1 : ℝ)).indicator hs) (integrable_const (1 : ℝ))
    (Eventually.of_forall fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  exact hm_le.trans (EventuallyEq.le (EventuallyEq.of_eq (condExp_const (μ := μ) hm' (1 : ℝ))))

private lemma condExp_indicator_mul_integrable {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] {s t : Set Ω} (hs : @MeasurableSet Ω mΩ s) (ht : @MeasurableSet Ω mΩ t)
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ) :
    Integrable (μ[s.indicator (fun _ ↦ (1 : ℝ)) | m'] *
      μ[t.indicator (fun _ ↦ (1 : ℝ)) | m']) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (((stronglyMeasurable_condExp (μ := μ) (m := m')).mul
      (stronglyMeasurable_condExp (μ := μ) (m := m'))).mono hm').aestronglyMeasurable
    ?_
  obtain ⟨hs0, hs1⟩ := condExp_indicator_le_one (mΩ := mΩ) (μ := μ) hs hm'
  obtain ⟨ht0, ht1⟩ := condExp_indicator_le_one (mΩ := mΩ) (μ := μ) ht hm'
  filter_upwards [hs0, hs1, ht0, ht1] with ω hωs0 hωs1 hωt0 hωt1
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hωs0, abs_of_nonneg hωt0]
  calc μ[s.indicator (fun _ ↦ (1 : ℝ)) | m'] ω * μ[t.indicator (fun _ ↦ (1 : ℝ)) | m'] ω
      ≤ 1 * 1 := mul_le_mul hωs1 hωt1 hωt0 zero_le_one
    _ = 1 := one_mul 1

private lemma condExp_indicator_inter_left_induction {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {t₂ : Set Ω} (ht₂ : @MeasurableSet Ω mΩ t₂)
    {m' m₁ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ)
    {P₁ : Set (Set Ω)} (h_eq₁ : m₁ = MeasurableSpace.generateFrom P₁) (h_pi₁ : IsPiSystem P₁)
    (h_base : ∀ t₁ ∈ P₁,
      μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m']) :
    ∀ ⦃t₁ : Set Ω⦄, MeasurableSet[m₁] t₁ →
      μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m'] := by
  let g₂ : Ω → ℝ := μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m']
  have hg₂_meas : StronglyMeasurable[m'] g₂ := stronglyMeasurable_condExp
  refine fun t₁ ht₁ ↦ MeasurableSpace.induction_on_inter h_eq₁ h_pi₁ ?_ h_base ?_ ?_ t₁ ht₁
  · simp only [Set.empty_inter, Set.indicator_empty]
    have h0 : μ[(0 : Ω → ℝ) | m'] = 0 := condExp_zero
    filter_upwards with ω; change μ[(0 : Ω → ℝ) | m'] ω = _ * _; simp [h0]
  · intro s hs h_ih
    have hsΩ : MeasurableSet[mΩ] s := hm₁ s hs
    have h_diff_inter :
        (sᶜ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) =
          t₂.indicator (fun _ ↦ (1 : ℝ)) - (s ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hωs : ω ∈ s <;> by_cases hωt : ω ∈ t₂ <;> simp [hωs, hωt]
    have h_diff_s :
        sᶜ.indicator (fun _ ↦ (1 : ℝ)) =
          (fun _ ↦ (1 : ℝ)) - s.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hωs : ω ∈ s <;> simp [hωs]
    have h1 : μ[(sᶜ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        g₂ - μ[(s ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] := by
      rw [h_diff_inter]
      exact condExp_sub (indicator_one_integrable (mΩ := mΩ) ht₂)
        (indicator_one_integrable (mΩ := mΩ) (hsΩ.inter ht₂)) m'
    have h2 : μ[sᶜ.indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        (fun _ ↦ (1 : ℝ)) - μ[s.indicator (fun _ ↦ (1 : ℝ)) | m'] := by
      rw [h_diff_s]
      refine (condExp_sub (integrable_const (μ := μ) (1 : ℝ))
        (indicator_one_integrable (mΩ := mΩ) hsΩ) m').trans ?_
      exact EventuallyEq.sub
        (EventuallyEq.of_eq (condExp_const (μ := μ) hm' (1 : ℝ))) EventuallyEq.rfl
    filter_upwards [h1, h_ih, h2] with ω hω1 hωih hω2
    simp only [Pi.mul_apply, Pi.sub_apply] at hω1 hωih hω2 ⊢
    rw [hω1, hωih, hω2]
    ring
  · intro f hdisj hf h_ih
    have hfΩ : ∀ i, MeasurableSet[mΩ] (f i) := fun i ↦ hm₁ _ (hf i)
    have hUΩ : MeasurableSet[mΩ] (⋃ i, f i) := MeasurableSet.iUnion (m := mΩ) hfΩ
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm'
      (fun _ _ _ ↦ (integrable_condExp (μ := μ) (m := m')).integrableOn)
      (fun _ _ _ ↦ (condExp_indicator_mul_integrable (mΩ := mΩ) hUΩ ht₂ hm').integrableOn)
      (fun u hu _ ↦ ?_)
      (stronglyMeasurable_condExp (μ := μ) (m := m')).aestronglyMeasurable
      ((stronglyMeasurable_condExp (μ := μ) (m := m')).mul hg₂_meas).aestronglyMeasurable
    have hL : ∫ ω in u, μ[((⋃ i, f i) ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] ω ∂μ =
        ∑' i, ∫ ω in u, μ[(f i ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] ω ∂μ := by
      rw [setIntegral_condExp hm'
        (indicator_one_integrable (mΩ := mΩ) (hUΩ.inter ht₂)) hu, Set.iUnion_inter]
      have h_eq : ∀ ω, ((⋃ i, (f i ∩ t₂)).indicator (fun _ ↦ (1 : ℝ))) ω =
          ∑' i, (f i ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) ω := by
        intro ω
        by_cases hω : ∃ i, ω ∈ f i ∩ t₂
        · rcases hω with ⟨i₀, hi₀⟩
          rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i₀, hi₀⟩), tsum_eq_single i₀]
          · simp [hi₀]
          · intro i hi
            have hnot : ω ∉ f i ∩ t₂ := fun ⟨hfi, _⟩ ↦
              Set.disjoint_left.mp (hdisj hi) hfi hi₀.1
            simp [hnot]
        · have hnot : ∀ i, ω ∉ f i ∩ t₂ := fun i h ↦ hω ⟨i, h⟩
          simp [Set.mem_iUnion, hnot]
      have h_eq_fn : (⋃ i, (f i ∩ t₂)).indicator (fun _ ↦ (1 : ℝ)) =
          fun ω ↦ ∑' i, (f i ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) ω := funext h_eq
      rw [h_eq_fn]
      have h_sum_int : ∀ i, IntegrableOn ((f i ∩ t₂).indicator (fun _ ↦ (1 : ℝ))) u μ :=
        fun i ↦ (indicator_one_integrable (mΩ := mΩ) ((hfΩ i).inter ht₂)).integrableOn
      have h_sum_ne_top :
          (∑' i, ∫⁻ ω in u, ‖(f i ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) ω‖ₑ ∂μ) ≠ ∞ := by
        rw [← lintegral_tsum fun i ↦ (h_sum_int i).aestronglyMeasurable.eNorm]
        refine ne_of_lt ((lintegral_mono (μ := μ.restrict u) (g := fun _ ↦ (1 : ℝ≥0∞))
          fun ω ↦ ?_).trans_lt ?_)
        · by_cases hω : ∃ i, ω ∈ f i ∩ t₂
          · rcases hω with ⟨i₀, hi₀⟩
            rw [tsum_eq_single i₀]
            · simp [hi₀]
            · intro i hi
              have hnot : ω ∉ f i ∩ t₂ := fun ⟨hfi, _⟩ ↦
                Set.disjoint_left.mp (hdisj hi) hfi hi₀.1
              simp [hnot]
          · have hnot : ∀ i, ω ∉ f i ∩ t₂ := fun i h ↦ hω ⟨i, h⟩
            simp [hnot]
        · simp
      rw [integral_tsum (fun i ↦ (h_sum_int i).aestronglyMeasurable) h_sum_ne_top]
      refine tsum_congr fun i ↦ ?_
      exact (setIntegral_condExp hm'
        (indicator_one_integrable (mΩ := mΩ) ((hfΩ i).inter ht₂)) hu).symm
    have hR : ∫ ω in u, (μ[(⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) | m'] * g₂) ω ∂μ =
        ∑' i, ∫ ω in u, (μ[(f i).indicator (fun _ ↦ (1 : ℝ)) | m'] * g₂) ω ∂μ := by
      have h_lhs :
          ∫ ω in u, (μ[(⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) | m'] * g₂) ω ∂μ =
            ∫ ω in u, ((⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) ω ∂μ := by
        have hind_mul : (⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) * g₂ =
            (⋃ i, f i).indicator g₂ := by
          ext ω; by_cases hω : ω ∈ ⋃ i, f i <;> simp [hω]
        have h_int_ug : Integrable ((⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) μ := by
          rw [hind_mul]; exact (integrable_condExp (μ := μ) (m := m')).indicator hUΩ
        have hpull := condExp_mul_of_aestronglyMeasurable_right (m := m')
          hg₂_meas.aestronglyMeasurable h_int_ug (indicator_one_integrable (mΩ := mΩ) hUΩ)
        rw [← setIntegral_condExp hm' h_int_ug hu]
        exact setIntegral_congr_ae (hm' u hu) (hpull.mono fun ω hω _ ↦ hω.symm)
      have h_rhs : ∀ i,
          ∫ ω in u, (μ[(f i).indicator (fun _ ↦ (1 : ℝ)) | m'] * g₂) ω ∂μ =
            ∫ ω in u, ((f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) ω ∂μ := by
        intro i
        have hind_mul : (f i).indicator (fun _ ↦ (1 : ℝ)) * g₂ = (f i).indicator g₂ := by
          ext ω; by_cases hω : ω ∈ f i <;> simp [hω]
        have h_int_fg : Integrable ((f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) μ := by
          rw [hind_mul]; exact (integrable_condExp (μ := μ) (m := m')).indicator (hfΩ i)
        have hpull := condExp_mul_of_aestronglyMeasurable_right (m := m')
          hg₂_meas.aestronglyMeasurable h_int_fg (indicator_one_integrable (mΩ := mΩ) (hfΩ i))
        rw [← setIntegral_condExp hm' h_int_fg hu]
        exact setIntegral_congr_ae (hm' u hu) (hpull.mono fun ω hω _ ↦ hω.symm)
      rw [h_lhs]
      simp_rw [h_rhs]
      have h_ind_eq : ∀ ω, ((⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) ω =
          ∑' i, ((f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) ω := by
        intro ω
        by_cases hω : ∃ i, ω ∈ f i
        · rcases hω with ⟨i₀, hi₀⟩
          rw [Pi.mul_apply, Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i₀, hi₀⟩), one_mul,
            tsum_eq_single i₀]
          · simp [hi₀]
          · intro i hi
            have hnot : ω ∉ f i := fun hfi ↦ Set.disjoint_left.mp (hdisj hi) hfi hi₀
            simp [Pi.mul_apply, hnot]
        · have hnot : ∀ i, ω ∉ f i := fun i h ↦ hω ⟨i, h⟩
          simp [Pi.mul_apply, Set.mem_iUnion, hnot]
      have h_ind_fn : (⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) * g₂ =
          fun ω ↦ ∑' i, ((f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) ω := funext h_ind_eq
      rw [h_ind_fn]
      have h_int_term : ∀ i, Integrable ((f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) μ := fun i ↦ by
        have hind_mul : (f i).indicator (fun _ ↦ (1 : ℝ)) * g₂ = (f i).indicator g₂ := by
          ext ω; by_cases hω : ω ∈ f i <;> simp [hω]
        rw [hind_mul]
        exact (integrable_condExp (μ := μ) (m := m')).indicator (hfΩ i)
      have h_sum_ne_top :
          (∑' i, ∫⁻ ω in u, ‖((f i).indicator (fun _ ↦ (1 : ℝ)) * g₂) ω‖ₑ ∂μ) ≠ ∞ := by
        rw [← lintegral_tsum fun i ↦ (h_int_term i).restrict.aestronglyMeasurable.eNorm]
        refine ne_of_lt ((lintegral_mono (μ := μ.restrict u) (g := fun ω ↦ ‖g₂ ω‖ₑ)
          fun ω ↦ ?_).trans_lt ?_)
        · by_cases hω : ∃ i, ω ∈ f i
          · rcases hω with ⟨i₀, hi₀⟩
            rw [tsum_eq_single i₀]
            · simp [Pi.mul_apply, hi₀]
            · intro i hi
              have hnot : ω ∉ f i := fun hfi ↦ Set.disjoint_left.mp (hdisj hi) hfi hi₀
              simp [Pi.mul_apply, hnot]
          · have hnot : ∀ i, ω ∉ f i := fun i h ↦ hω ⟨i, h⟩
            simp [Pi.mul_apply, hnot]
        · exact ((integrable_condExp (μ := μ) (m := m')).integrableOn (s := u)).2
      refine integral_tsum (fun i ↦ (h_int_term i).integrableOn.aestronglyMeasurable) h_sum_ne_top
    rw [hL, hR]
    exact tsum_congr fun i ↦ setIntegral_congr_ae (hm' u hu) ((h_ih i).mono fun ω hω _ ↦ hω)

/-- **Pi-system extension for `SubsigmaCondIndep`**: if `m₁ = generateFrom P₁` and
`m₂ = generateFrom P₂` for π-systems `P₁, P₂`, it suffices to check the conditional-expectation
indicator factorization on `P₁ × P₂` (with no standard Borel assumption on `Ω`). -/
theorem subsigmaCondIndep_of_piSystem {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {P₁ P₂ : Set (Set Ω)} (h_eq₁ : m₁ = MeasurableSpace.generateFrom P₁) (h_pi₁ : IsPiSystem P₁)
    (h_eq₂ : m₂ = MeasurableSpace.generateFrom P₂) (h_pi₂ : IsPiSystem P₂)
    (h_base : ∀ t₁ ∈ P₁, ∀ t₂ ∈ P₂,
      μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m']) :
    SubsigmaCondIndep m' m₁ m₂ μ := by
  have step1 : ∀ t₂ ∈ P₂, ∀ ⦃t₁ : Set Ω⦄, MeasurableSet[m₁] t₁ →
      μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m'] :=
    fun t₂ ht₂ ↦ condExp_indicator_inter_left_induction
      (hm₂ t₂ (h_eq₂ ▸ MeasurableSpace.measurableSet_generateFrom ht₂)) hm' hm₁ h_eq₁ h_pi₁
      (fun t₁ ht₁ ↦ h_base t₁ ht₁ t₂ ht₂)
  intro t₁ ht₁ t₂ ht₂
  have step2 := condExp_indicator_inter_left_induction (hm₁ t₁ ht₁) hm' hm₂ h_eq₂ h_pi₂
    (fun t₂' ht₂' ↦ by
      rw [Set.inter_comm, mul_comm]
      exact step1 t₂' ht₂' ht₁) ht₂
  rw [Set.inter_comm, mul_comm]
  exact step2

/-- Equivalence form of `subsigmaCondIndep_of_piSystem`. -/
theorem subsigmaCondIndep_generateFrom_piSystem_iff {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {P₁ P₂ : Set (Set Ω)} (h_eq₁ : m₁ = MeasurableSpace.generateFrom P₁) (h_pi₁ : IsPiSystem P₁)
    (h_eq₂ : m₂ = MeasurableSpace.generateFrom P₂) (h_pi₂ : IsPiSystem P₂) :
    SubsigmaCondIndep m' m₁ m₂ μ ↔ ∀ t₁ ∈ P₁, ∀ t₂ ∈ P₂,
      μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m'] :=
  ⟨fun h _ ht₁ _ ht₂ ↦
      h (h_eq₁ ▸ MeasurableSpace.measurableSet_generateFrom ht₁)
        (h_eq₂ ▸ MeasurableSpace.measurableSet_generateFrom ht₂),
    subsigmaCondIndep_of_piSystem hm' hm₁ hm₂ h_eq₁ h_pi₁ h_eq₂ h_pi₂⟩

/-- The π-system generated by a countable family of sets is countable. -/
lemma countable_generatePiSystem {α : Type*} {S : Set (Set α)} (hS : S.Countable) :
    (generatePiSystem S).Countable := by
  have hsub : generatePiSystem S ⊆ {t : Set α | ∃ T : Finset S, t = ⋂ x ∈ T, (x : Set α)} := by
    intro t ht
    induction ht using generatePiSystem_induction with
    | base s hs => exact ⟨{⟨s, hs⟩}, by simp⟩
    | inter u v _ _ _ hu hv =>
      rcases hu with ⟨Tu, rfl⟩
      rcases hv with ⟨Tv, rfl⟩
      refine ⟨Tu ∪ Tv, ?_⟩
      ext a
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      exact ⟨fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x),
        fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩⟩
  have : Countable S := hS.to_subtype
  have h_rng : Set.Countable {t : Set α | ∃ T : Finset S, t = ⋂ x ∈ T, (x : Set α)} := by
    refine (Set.countable_range (fun T : Finset S ↦ ⋂ x ∈ T, (x : Set α))).mono ?_
    rintro t ⟨T, rfl⟩
    exact ⟨T, rfl⟩
  exact h_rng.mono hsub

end PiSystemExtension

section CondExpInvariance

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma condExp_eq_of_tendsto_eLpNorm {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ}
    {f : Ω → E} {Xn : ℕ → Ω → E} (hf_int : Integrable f μ) (hXn_int : ∀ n, Integrable (Xn n) μ)
    {mA mB : MeasurableSpace Ω}
    (h_ce : ∀ n, μ[Xn n | mA] =ᵐ[μ] μ[Xn n | mB])
    (hL1 : Tendsto (fun n ↦ eLpNorm (Xn n - f) 1 μ) atTop (𝓝 0)) :
    μ[f | mA] =ᵐ[μ] μ[f | mB] := by
  have h_bound (n : ℕ) :
      eLpNorm (μ[f | mA] - μ[f | mB]) 1 μ ≤
        eLpNorm (Xn n - f) 1 μ + eLpNorm (Xn n - f) 1 μ := by
    have h_tri :
        eLpNorm (μ[f | mA] - μ[f | mB]) 1 μ ≤
          eLpNorm (μ[f | mA] - μ[Xn n | mA]) 1 μ +
            eLpNorm (μ[Xn n | mB] - μ[f | mB]) 1 μ := by
      have h_eq : μ[f | mA] - μ[f | mB] =ᵐ[μ]
          (μ[f | mA] - μ[Xn n | mA]) + (μ[Xn n | mB] - μ[f | mB]) := by
        filter_upwards [h_ce n] with ω hω
        simp only [Pi.sub_apply, Pi.add_apply] at hω ⊢
        rw [hω]; abel
      exact (eLpNorm_congr_ae h_eq).trans_le (eLpNorm_add_le le_rfl)
    have hA : eLpNorm (μ[f | mA] - μ[Xn n | mA]) 1 μ ≤ eLpNorm (Xn n - f) 1 μ := by
      have h1 : eLpNorm (μ[f | mA] - μ[Xn n | mA]) 1 μ = eLpNorm (μ[f - Xn n | mA]) 1 μ :=
        eLpNorm_congr_ae (condExp_sub hf_int (hXn_int n) mA).symm
      have h2 : eLpNorm (f - Xn n) 1 μ = eLpNorm (Xn n - f) 1 μ := by
        simpa [neg_sub] using eLpNorm_neg (Xn n - f) 1 μ
      rw [h1, ← h2]
      exact eLpNorm_condExp_le_eLpNorm _ le_rfl
    have hB : eLpNorm (μ[Xn n | mB] - μ[f | mB]) 1 μ ≤ eLpNorm (Xn n - f) 1 μ := by
      have h1 : eLpNorm (μ[Xn n | mB] - μ[f | mB]) 1 μ = eLpNorm (μ[Xn n - f | mB]) 1 μ :=
        eLpNorm_congr_ae (condExp_sub (hXn_int n) hf_int mB).symm
      rw [h1]
      exact eLpNorm_condExp_le_eLpNorm _ le_rfl
    exact h_tri.trans (add_le_add hA hB)
  have h2_lim :
      Tendsto (fun n ↦ eLpNorm (Xn n - f) 1 μ + eLpNorm (Xn n - f) 1 μ) atTop (𝓝 0) := by
    simpa using hL1.add hL1
  have h_zero : eLpNorm (μ[f | mA] - μ[f | mB]) 1 μ = 0 :=
    le_antisymm (ge_of_tendsto' h2_lim h_bound) bot_le
  filter_upwards [(eLpNorm_eq_zero_iff (μ := μ) one_ne_zero).1 h_zero] with ω hω
  exact sub_eq_zero.1 hω

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma tendsto_eLpNorm_sub_of_bounded_ae [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {fn : ℕ → Ω → E} {f : Ω → E} {C : ℝ} (hC : 0 ≤ C)
    (hfn_meas : ∀ n, AEStronglyMeasurable (fn n) μ)
    (hfn_bd : ∀ n ω, ‖fn n ω‖ ≤ C) (hf_bd : ∀ ω, ‖f ω‖ ≤ C)
    (htend : ∀ ω, Tendsto (fun n ↦ fn n ω) atTop (𝓝 (f ω))) :
    Tendsto (fun n ↦ eLpNorm (fn n - f) 1 μ) atTop (𝓝 0) := by
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (l := atTop) (q := 1)
    ENNReal.one_ne_top (Eventually.of_forall hfn_meas)
    (bound := fun _ : Ω ↦ (2 * C))
    (memLp_one_iff_integrable.mpr (integrable_const (2 * C))) (C := 1)
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall htend)
  have h_le : ‖fn k ω - f ω‖ ≤ 2 * C := by
    calc ‖fn k ω - f ω‖
        ≤ ‖fn k ω‖ + ‖f ω‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hfn_bd k ω) (hf_bd ω)
      _ = 2 * C := by ring
  rw [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 * C), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h_le

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma tendsto_eLpNorm_trunc_sub [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω}
    {f : Ω → E} (hf_int : Integrable f μ)
    (h_meas : ∀ n : ℕ, AEStronglyMeasurable (({ω : Ω | ‖f ω‖ ≤ (n : ℝ)}).indicator f) μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (({ω : Ω | ‖f ω‖ ≤ (n : ℝ)}).indicator f - f) 1 μ)
      atTop (𝓝 0) := by
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (l := atTop) (q := 1)
    ENNReal.one_ne_top (Eventually.of_forall h_meas)
    (bound := f) (memLp_one_iff_integrable.mpr hf_int) (C := 1)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ ?_)
  · have hle : ‖({ω' : Ω | ‖f ω'‖ ≤ (n : ℝ)}).indicator f ω - f ω‖ ≤ ‖f ω‖ := by
      by_cases hω : ‖f ω‖ ≤ (n : ℝ) <;> simp [hω]
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle
  · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖f ω‖) fun n hn ↦ ?_
    have hω : ‖f ω‖ ≤ (n : ℝ) := (Nat.le_ceil ‖f ω‖).trans (Nat.cast_le.mpr hn)
    simp [hω]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma const_smul_indicator_integrable {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {t : Set Ω} (ht : @MeasurableSet Ω mΩ t) (c : E) :
    Integrable (t.indicator (fun _ ↦ c)) μ :=
  (integrable_const c).indicator ht

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma const_aestronglyMeasurable {mΩ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (c : E) :
    AEStronglyMeasurable[m] (fun _ : Ω ↦ c) μ :=
  (stronglyMeasurable_const : StronglyMeasurable[m] fun _ : Ω ↦ c).aestronglyMeasurable

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma bounded_integrable_of_aestronglyMeasurable {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {g : Ω → E} {C : ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_bd : ∀ ω, ‖g ω‖ ≤ C) :
    Integrable g μ :=
  Integrable.mono' (integrable_const C) hg_meas (Eventually.of_forall hg_bd)

/-- Conditioning an `m₂`-strongly measurable integrable function on `m₁ ⊔ m'` agrees a.e. with
conditioning on `m'` whenever `SubsigmaCondIndep m' m₁ m₂ μ`. -/
theorem condExp_eq_of_subsigmaCondIndep {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {f : Ω → E} (hf_int : Integrable f μ)
    {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hCI : SubsigmaCondIndep m' m₁ m₂ μ) (hf_meas : StronglyMeasurable[m₂] f) :
    μ[f | m₁ ⊔ m'] =ᵐ[μ] μ[f | m'] := by
  have h_ind : ∀ (t : Set Ω), MeasurableSet[m₂] t → ∀ c : E,
      μ[t.indicator (fun _ ↦ c) | m₁ ⊔ m'] =ᵐ[μ] μ[t.indicator (fun _ ↦ c) | m'] := by
    intro t ht c
    have htΩ : MeasurableSet[mΩ] t := hm₂ t ht
    have h_ind_eq : t.indicator (fun _ ↦ c) =
        (t.indicator (fun _ ↦ (1 : ℝ))) • (fun _ ↦ c) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [hω]
    have h_int_ind := indicator_one_integrable (mΩ := mΩ) (μ := μ) htΩ
    have h_int_smul : Integrable ((t.indicator (fun _ ↦ (1 : ℝ))) • (fun _ ↦ c)) μ := by
      rw [← h_ind_eq]; exact const_smul_indicator_integrable (mΩ := mΩ) htΩ c
    have h1 := condExp_smul_of_aestronglyMeasurable_right (m := m₁ ⊔ m')
      h_int_ind h_int_smul (const_aestronglyMeasurable (mΩ := mΩ) (m₁ ⊔ m') μ c)
    have h2 := condExp_smul_of_aestronglyMeasurable_right (m := m')
      h_int_ind h_int_smul (const_aestronglyMeasurable (mΩ := mΩ) m' μ c)
    have h_real := (subsigmaCondIndep_iff_condExp_indicator_eq hm' hm₂ hm₁).mp hCI.symm ht
    rw [h_ind_eq]
    filter_upwards [h1, h2, h_real] with ω hω1 hω2 hωr
    rw [hω1, hω2]
    change μ[t.indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] ω • c =
      μ[t.indicator (fun _ ↦ (1 : ℝ)) | m'] ω • c
    rw [hωr]
  have h_simple_int : ∀ (s : @SimpleFunc Ω m₂ E), Integrable (s : Ω → E) μ := fun s ↦
    bounded_integrable_of_aestronglyMeasurable (mΩ := mΩ)
      (s.stronglyMeasurable.mono hm₂).aestronglyMeasurable fun ω ↦
      Finset.single_le_sum (f := fun c ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _) (s.mem_range_self ω)
  have h_simple : ∀ (s : @SimpleFunc Ω m₂ E),
      μ[s | m₁ ⊔ m'] =ᵐ[μ] μ[s | m'] := by
    intro s
    induction s using SimpleFunc.induction with
    | @const c t ht =>
      dsimp only [SimpleFunc.coe_const, SimpleFunc.coe_piecewise]
      exact h_ind t ht c
    | @add f₁ f₂ _ h1 h2 =>
      have hf₁_int := h_simple_int f₁
      have hf₂_int := h_simple_int f₂
      have h_add : ((f₁ + f₂ : @SimpleFunc Ω m₂ E) : Ω → E) = (f₁ : Ω → E) + (f₂ : Ω → E) := rfl
      rw [h_add]
      exact (condExp_add hf₁_int hf₂_int (m₁ ⊔ m')).trans
        ((h1.add h2).trans (condExp_add hf₁_int hf₂_int m').symm)
  have h_bdd : ∀ {g : Ω → E} {C : ℝ}, 0 ≤ C → StronglyMeasurable[m₂] g → (∀ ω, ‖g ω‖ ≤ C) →
      μ[g | m₁ ⊔ m'] =ᵐ[μ] μ[g | m'] := by
    intro g C hC hg_meas hg_bd
    let gn : ℕ → @SimpleFunc Ω m₂ E := fun k ↦ hg_meas.approxBounded C k
    have hg_int := bounded_integrable_of_aestronglyMeasurable (mΩ := mΩ) (μ := μ)
      (hg_meas.mono hm₂).aestronglyMeasurable hg_bd
    have hgn_int := fun k ↦ h_simple_int (gn k)
    have h_l1 := tendsto_eLpNorm_sub_of_bounded_ae (mΩ := mΩ) hC
      (fun k ↦ (hgn_int k).aestronglyMeasurable)
      (fun k ω ↦ hg_meas.norm_approxBounded_le hC k ω) hg_bd
      (fun ω ↦ hg_meas.tendsto_approxBounded_of_norm_le (hg_bd ω))
    exact condExp_eq_of_tendsto_eLpNorm hg_int hgn_int (fun k ↦ h_simple (gn k)) h_l1
  let fn : ℕ → Ω → E := fun n ↦ ({ω : Ω | ‖f ω‖ ≤ (n : ℝ)}).indicator f
  have hfn_set : ∀ n : ℕ, MeasurableSet[m₂] {ω : Ω | ‖f ω‖ ≤ (n : ℝ)} := fun n ↦
    hf_meas.norm.measurable measurableSet_Iic
  have hfn_meas : ∀ n : ℕ, StronglyMeasurable[m₂] (fn n) := fun n ↦ hf_meas.indicator (hfn_set n)
  have hfn_int : ∀ n : ℕ, Integrable (fn n) μ := fun n ↦ hf_int.indicator (hm₂ _ (hfn_set n))
  have h_l1 := tendsto_eLpNorm_trunc_sub (mΩ := mΩ) hf_int fun n ↦ (hfn_int n).aestronglyMeasurable
  refine condExp_eq_of_tendsto_eLpNorm hf_int hfn_int (fun n ↦ h_bdd (Nat.cast_nonneg n)
    (hfn_meas n) fun ω ↦ ?_) h_l1
  by_cases hω : ‖f ω‖ ≤ (n : ℝ)
  · simp [fn, hω]
  · simp [fn, hω, Nat.cast_nonneg]

/-- Conditioning an `(m₂ ⊔ m')`-strongly measurable integrable function on `m₁ ⊔ m'` agrees a.e.
with conditioning on `m'` whenever `SubsigmaCondIndep m' m₁ m₂ μ`. -/
theorem condExp_eq_of_subsigmaCondIndep_sup {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {f : Ω → E} (hf_int : Integrable f μ)
    {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hCI : SubsigmaCondIndep m' m₁ m₂ μ) (hf_meas : StronglyMeasurable[m₂ ⊔ m'] f) :
    μ[f | m₁ ⊔ m'] =ᵐ[μ] μ[f | m'] := by
  have hCI' := (subsigmaCondIndep_redundancy_iff (mΩ := mΩ) hm' hm₁ hm₂).mp hCI
  exact condExp_eq_of_subsigmaCondIndep hf_int hm' hm₁ (sup_le hm₂ hm') hCI' hf_meas

/-- Random-variable conditional expectation invariance: if `X ⊥ Y | Z`, then
`𝔼[f(Y) | X, Z] = 𝔼[f(Y) | Z]` a.e. -/
theorem condExp_comp_eq_of_condIndep {mΩ : MeasurableSpace Ω} {α β γ : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hCI : SubsigmaCondIndep (mγ.comap Z) (mα.comap X) (mβ.comap Y) μ)
    {f : β → E} (hf : StronglyMeasurable f) (hf_int : Integrable (fun ω ↦ f (Y ω)) μ) :
    μ[fun ω ↦ f (Y ω) | mα.comap X ⊔ mγ.comap Z] =ᵐ[μ]
      μ[fun ω ↦ f (Y ω) | mγ.comap Z] :=
  condExp_eq_of_subsigmaCondIndep hf_int hZ.comap_le hX.comap_le hY.comap_le hCI
    (hf.comp_measurable (Measurable.of_comap_le le_rfl))

end CondExpInvariance

section CategoricalIndicators

/-- Reduced category indicator vector in `EuclideanSpace ℝ (Fin K)` for a categorical outcome in
`Fin (K + 1)` with baseline class `0`, mapping `0` to `0` and `k.succ` to `e_k`. -/
noncomputable def catIndicatorVec (K : ℕ) (y : Fin (K + 1)) : EuclideanSpace ℝ (Fin K) :=
  (EuclideanSpace.equiv (Fin K) ℝ).symm fun k ↦ if y = k.succ then (1 : ℝ) else 0

/-- Coordinate evaluation of `catIndicatorVec`. -/
@[simp, grind =]
lemma catIndicatorVec_apply (K : ℕ) (y : Fin (K + 1)) (k : Fin K) :
    catIndicatorVec K y k = if y = k.succ then (1 : ℝ) else 0 := by
  simp [catIndicatorVec]

/-- Baseline class `0` maps to `0` under `catIndicatorVec`. -/
@[simp]
lemma catIndicatorVec_zero (K : ℕ) : catIndicatorVec K 0 = 0 := by
  ext k
  simp [(Fin.succ_ne_zero k).symm]

/-- Non-baseline class `k.succ` maps to the `k`-th standard basis vector. -/
lemma catIndicatorVec_succ (K : ℕ) (k : Fin K) :
    catIndicatorVec K k.succ = EuclideanSpace.single k (1 : ℝ) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj, ne_comm.mp hj, Fin.succ_inj]

/-- `catIndicatorVec K` is injective on `Fin (K + 1)`. -/
lemma catIndicatorVec_injective (K : ℕ) : Function.Injective (catIndicatorVec K) := by
  intro y₁ y₂ hy
  rcases Fin.eq_zero_or_eq_succ y₁ with rfl | ⟨k₁, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ y₂ with rfl | ⟨k₂, rfl⟩
    · rfl
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v k₂) hy
      simp at this
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v k₁) hy
    simp [eq_comm] at this
    exact this.symm

/-- `catIndicatorVec K` is measurable. -/
lemma measurable_catIndicatorVec (K : ℕ) : Measurable (catIndicatorVec K) :=
  measurable_of_countable _

/-- The Euclidean norm of `catIndicatorVec K y` is at most `1`. -/
lemma norm_catIndicatorVec_le_one (K : ℕ) (y : Fin (K + 1)) : ‖catIndicatorVec K y‖ ≤ 1 := by
  rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨k, rfl⟩
  · simp
  · rw [catIndicatorVec_succ, EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- Any composition `catIndicatorVec K ∘ Y` on a finite measure space is integrable. -/
lemma integrable_catIndicatorVec_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (K : ℕ) {Y : Ω → Fin (K + 1)} (hY : Measurable Y) :
    Integrable (fun ω ↦ catIndicatorVec K (Y ω)) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((measurable_catIndicatorVec K).comp hY).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_catIndicatorVec_le_one K (Y ω))

private lemma integrable_catIndicatorVec_comp_m {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    (K : ℕ) {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y) :
    Integrable (fun ω ↦ catIndicatorVec K (Y ω)) μ :=
  integrable_catIndicatorVec_comp K hY

private lemma condExp_finsetSum_m {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    {ι : Type*} (F : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ F, Integrable (g i) μ) (m : MeasurableSpace Ω) :
    μ[∑ i ∈ F, g i | m] =ᵐ[μ] ∑ i ∈ F, μ[g i | m] :=
  condExp_finsetSum hg m

private lemma preimage_singleton_indicator_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {K : ℕ} {Y : Ω → Fin (K + 1)}
    (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y) (y : Fin (K + 1)) :
    Integrable ((Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator (hY (measurableSet_singleton _))

private lemma condExp_proj_catIndicatorVec_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {K : ℕ} {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    (m₁ m' : MeasurableSpace Ω)
    (h_cmi : μ[fun ω ↦ catIndicatorVec K (Y ω) | m₁ ⊔ m'] =ᵐ[μ]
      μ[fun ω ↦ catIndicatorVec K (Y ω) | m']) (k : Fin K) :
    μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] =ᵐ[μ]
      μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m'] := by
  have h_int := integrable_catIndicatorVec_comp_m (mΩ := mΩ) (μ := μ) K hY
  have h_eq_proj : (Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) =
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) ∘
        (fun ω ↦ catIndicatorVec K (Y ω)) := by
    ext ω
    by_cases hω : Y ω = k.succ <;> simp [hω]
  rw [h_eq_proj]
  refine ((ContinuousLinearMap.comp_condExp_comm (m := m₁ ⊔ m') h_int
    (EuclideanSpace.proj (𝕜 := ℝ) k)).symm.trans ?_).trans
    (ContinuousLinearMap.comp_condExp_comm (m := m') h_int (EuclideanSpace.proj (𝕜 := ℝ) k))
  filter_upwards [h_cmi] with ω hω
  simp only [Function.comp_apply, hω]

private lemma condExp_preimage_zero_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {K : ℕ} {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {m₁ m' : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm' : m' ≤ mΩ)
    (h_sing_succ : ∀ k : Fin K,
      μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] =ᵐ[μ]
        μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m']) :
    μ[(Y ⁻¹' {0}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] =ᵐ[μ]
      μ[(Y ⁻¹' {0}).indicator (fun _ ↦ (1 : ℝ)) | m'] := by
  have h_sum_eq : (Y ⁻¹' {0}).indicator (fun _ ↦ (1 : ℝ)) =
      (fun _ ↦ (1 : ℝ)) - ∑ k : Fin K, (Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    rcases Fin.eq_zero_or_eq_succ (Y ω) with h0 | ⟨k₀, hk₀⟩
    · simp [h0, (Fin.succ_ne_zero _).symm]
    · have h_sum : (∑ k : Fin K, (Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) ω) = 1 := by
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀]
        · intro k _ hk; simp [hk₀, Fin.succ_inj.ne.mpr hk.symm]
        · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
      simp [hk₀, h_sum]
  have h_int_succ : ∀ k : Fin K,
      Integrable ((Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ))) μ :=
    fun k ↦ preimage_singleton_indicator_integrable (mΩ := mΩ) hY k.succ
  have h_int_sum :
      Integrable (∑ k : Fin K, (Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ))) μ := by
    rw [show (∑ k : Fin K, (Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ))) =
        fun ω ↦ ∑ k : Fin K, (Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) ω from
      by ext ω; simp]
    exact integrable_finsetSum Finset.univ fun k _ ↦ h_int_succ k
  rw [h_sum_eq]
  have hA := condExp_sub (integrable_const (μ := μ) (1 : ℝ)) h_int_sum (m₁ ⊔ m')
  have hB := condExp_sub (integrable_const (μ := μ) (1 : ℝ)) h_int_sum m'
  have hA_sum := condExp_finsetSum_m (mΩ := mΩ) Finset.univ (fun k _ ↦ h_int_succ k) (m₁ ⊔ m')
  have hB_sum := condExp_finsetSum_m (mΩ := mΩ) Finset.univ (fun k _ ↦ h_int_succ k) m'
  have hA_one : μ[(fun _ : Ω ↦ (1 : ℝ)) | m₁ ⊔ m'] = fun _ ↦ 1 :=
    condExp_const (μ := μ) (sup_le hm₁ hm') (1 : ℝ)
  have hB_one : μ[(fun _ : Ω ↦ (1 : ℝ)) | m'] = fun _ ↦ 1 := condExp_const (μ := μ) hm' (1 : ℝ)
  have h_sum_ae :
      (∑ k : Fin K, μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m']) =ᵐ[μ]
        ∑ k : Fin K, μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m'] := by
    have h_all : ∀ᵐ ω ∂μ, ∀ k : Fin K,
        μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] ω =
          μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m'] ω :=
      ae_all_iff.mpr h_sing_succ
    filter_upwards [h_all] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hω k
  filter_upwards [hA, hB, hA_sum, hB_sum, h_sum_ae] with ω h1 h2 h3 h4 h5
  simp only [Pi.sub_apply, hA_one, hB_one] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5]

/-- For a finite categorical variable `Y : Ω → Fin (K + 1)`, conditional independence
`m₁ ⊥ Y | m'` is equivalent to conditional mean independence of its reduced indicator vector
`catIndicatorVec K ∘ Y`. -/
theorem subsigmaCondIndep_comap_fin_iff_condExp_catIndicatorVec
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {K : ℕ} {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {m' m₁ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) :
    SubsigmaCondIndep m' m₁ ((inferInstance : MeasurableSpace (Fin (K + 1))).comap Y) μ ↔
      μ[fun ω ↦ catIndicatorVec K (Y ω) | m₁ ⊔ m'] =ᵐ[μ]
        μ[fun ω ↦ catIndicatorVec K (Y ω) | m'] := by
  have hmY : (inferInstance : MeasurableSpace (Fin (K + 1))).comap Y ≤ mΩ := hY.comap_le
  have h_int := integrable_catIndicatorVec_comp_m (mΩ := mΩ) (μ := μ) K hY
  constructor
  · intro hCI
    exact condExp_eq_of_subsigmaCondIndep h_int hm' hm₁ hmY hCI
      ((measurable_catIndicatorVec K).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  · intro h_cmi
    refine SubsigmaCondIndep.symm ?_
    rw [subsigmaCondIndep_iff_condExp_indicator_eq hm' hmY hm₁]
    rintro _ ⟨s, -, rfl⟩
    have h_sing_succ : ∀ k : Fin K,
        μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] =ᵐ[μ]
          μ[(Y ⁻¹' {k.succ}).indicator (fun _ ↦ (1 : ℝ)) | m'] :=
      condExp_proj_catIndicatorVec_eq (mΩ := mΩ) hY m₁ m' h_cmi
    have h_sing_zero :
        μ[(Y ⁻¹' {0}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] =ᵐ[μ]
          μ[(Y ⁻¹' {0}).indicator (fun _ ↦ (1 : ℝ)) | m'] :=
      condExp_preimage_zero_eq (mΩ := mΩ) hY hm₁ hm' h_sing_succ
    have h_sing : ∀ y : Fin (K + 1),
        μ[(Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] =ᵐ[μ]
          μ[(Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) | m'] := fun y ↦ by
      rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨k, rfl⟩
      · exact h_sing_zero
      · exact h_sing_succ k
    classical
    let F : Finset (Fin (K + 1)) := s.toFinset
    have h_ind_s : (Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) =
        ∑ y ∈ F, (Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : Y ω ∈ s
      · have hωF : Y ω ∈ F := Set.mem_toFinset.mpr hω
        have h_sum : ∑ y ∈ F, (Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
          rw [Finset.sum_eq_single (Y ω)]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro hnot; exact absurd hωF hnot
        simp [hω, h_sum]
      · have h_sum : ∑ y ∈ F, (Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hne : Y ω ≠ y := fun h ↦ hω (h ▸ Set.mem_toFinset.mp hy)
          simp [hne]
        simp [hω, h_sum]
    have h_int_y : ∀ y ∈ F, Integrable ((Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) μ :=
      fun y _ ↦ preimage_singleton_indicator_integrable (mΩ := mΩ) (μ := μ) hY y
    rw [h_ind_s]
    refine (condExp_finsetSum_m (mΩ := mΩ) F h_int_y (m₁ ⊔ m')).trans ?_
    refine EventuallyEq.trans ?_ (condExp_finsetSum_m (mΩ := mΩ) F h_int_y m').symm
    have h_all : ∀ᵐ ω ∂μ, ∀ y : Fin (K + 1),
        μ[(Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m'] ω =
          μ[(Y ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) | m'] ω :=
      ae_all_iff.mpr h_sing
    filter_upwards [h_all] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun y _ ↦ hω y

end CategoricalIndicators

end Papers.arxiv_2609_00946
