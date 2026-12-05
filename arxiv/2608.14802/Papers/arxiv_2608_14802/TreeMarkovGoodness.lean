module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_14802.TreeMarkovMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Independent Spin-Flip Evolution and Quasilocal Gibbsianness on Regular Trees

Site-wise independent symmetric spin-flip Markov evolution `μ^l_t = π_t ∘ₘ μ^l`, two-layer local
expectation and cylinder formulas, strict positivity on finite cylinders, good/bad configurations
and quasilocal Gibbsianness, and single-site reduction together with uniform convergence of
finite-volume single-site conditional probabilities to continuous quasilocal kernels under standard
Lean axioms (`arXiv:2608.14802v1`).

## Main declarations

- `Papers.arxiv_2608_14802.IsLocalOn`, `Papers.arxiv_2608_14802.IsLocalFunc`,
  `Papers.arxiv_2608_14802.concatConfig`, `Papers.arxiv_2608_14802.IsExhaustingSeq`
- `Papers.arxiv_2608_14802.spinFlipKernel`, `Papers.arxiv_2608_14802.timeEvolvedTreeMeasure`,
  `Papers.arxiv_2608_14802.integral_timeEvolvedTreeMeasure_comp_restrict`,
  `Papers.arxiv_2608_14802.integral_timeEvolvedTreeMeasure_of_isLocalOn`,
  `Papers.arxiv_2608_14802.timeEvolvedTreeMeasure_real_cylinder_pos`
- `Papers.arxiv_2608_14802.goodnessOscSet`, `Papers.arxiv_2608_14802.IsGoodConfig`,
  `Papers.arxiv_2608_14802.IsBadConfig`, `Papers.arxiv_2608_14802.IsQuasilocallyGibbs`
- `Papers.arxiv_2608_14802.singleSiteCondProb`, `Papers.arxiv_2608_14802.singleSiteOscSet`,
  `Papers.arxiv_2608_14802.isGoodConfig_iff_singleSite`,
  `Papers.arxiv_2608_14802.ballSingleSiteCondProb`,
  `Papers.arxiv_2608_14802.quasilocalSingleSiteKernel`,
  `Papers.arxiv_2608_14802.tendstoUniformly_ballSingleSiteCondProb`,
  `Papers.arxiv_2608_14802.continuous_quasilocalSingleSiteKernel`,
  `Papers.arxiv_2608_14802.quasilocalSingleSiteKernel_mem_simplex`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`: `\label{eq: Definition time evolved measure}`, and
`\label{rk: Goodness implies Gibbs}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal

/-! ### 1. Local Observables, Configuration Concatenation, and Exhausting Sequences -/

section LocalObservables
variable {V S : Type*}

private theorem measurableSet_fintype_pi [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {ι : Type*} [Finite ι] (B : Set (ι → S)) : MeasurableSet B := by
  classical
  cases nonempty_fintype S; cases nonempty_fintype ι
  have hsing : ∀ τ : ι → S, MeasurableSet ({τ} : Set (ι → S)) := fun τ ↦ by
    rw [show ({τ} : Set (ι → S)) = Set.univ.pi (fun i ↦ {τ i}) by ext η; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (τ i)
  rw [show B = ⋃ τ ∈ Finset.univ.filter (· ∈ B), ({τ} : Set (ι → S)) by ext; simp]
  exact Finset.measurableSet_biUnion _ fun τ _ ↦ hsing τ

private theorem measurableSet_eval_eq [MeasurableSpace S] [MeasurableSingletonClass S]
    (x : V) (a : S) : MeasurableSet {σ : V → S | σ x = a} :=
  (measurableSet_singleton a).preimage (measurable_pi_apply x)

private theorem tendsto_finsetSum {ι α : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (h j (Finset.mem_insert_self j t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- A real-valued observable `φ : (V → S) → ℝ` is local on `Λ : Finset V` when measurable with
respect to `MeasureTheory.cylinderEvents Λ`. -/
def IsLocalOn [MeasurableSpace S] (Λ : Finset V) (φ : (V → S) → ℝ) : Prop :=
  @Measurable (V → S) ℝ (MeasureTheory.cylinderEvents (Λ : Set V)) _ φ
theorem IsLocalOn.mono [MeasurableSpace S] {Λ₁ Λ₂ : Finset V} (h : Λ₁ ⊆ Λ₂)
    {φ : (V → S) → ℝ} (hφ : IsLocalOn Λ₁ φ) : IsLocalOn Λ₂ φ :=
  Measurable.mono hφ (cylinderEvents_mono (Finset.coe_subset.mpr h)) le_rfl
theorem IsLocalOn.measurable [MeasurableSpace S] {Λ : Finset V} {φ : (V → S) → ℝ}
    (hφ : IsLocalOn Λ φ) : Measurable φ := Measurable.mono hφ cylinderEvents_le_pi le_rfl

/-- Every `cylinderEvents Λ`-measurable real observable depends only on coordinates in `Λ`. -/
theorem dependsOn_of_isLocalOn [MeasurableSpace S] {Λ : Finset V} {φ : (V → S) → ℝ}
    (hφ : IsLocalOn Λ φ) : DependsOn φ (Λ : Set V) := by
  let rΛ : (V → S) → ↥(Λ : Set V) → S := Set.domRestrict (π := fun _ : V ↦ S) (Λ : Set V)
  have hle : MeasureTheory.cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V) ≤
      MeasurableSpace.comap rΛ ⊤ := iSup₂_le fun i hi A hA ↦ by
    obtain ⟨B, -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    exact ⟨(fun η : ↥(Λ : Set V) → S ↦ η ⟨i, hi⟩) ⁻¹' B, trivial, rfl⟩
  intro σ₁ σ₂ hagree
  have hdom : rΛ σ₁ = rΛ σ₂ := funext fun ⟨i, hi⟩ ↦ hagree i hi
  obtain ⟨t, -, ht⟩ := MeasurableSpace.measurableSet_comap.mp
    (hle _ (hφ (measurableSet_singleton (φ σ₁))))
  have hmem₁ : rΛ σ₁ ∈ t := by change σ₁ ∈ rΛ ⁻¹' t; rw [ht]; rfl
  have hmem₂ : σ₂ ∈ φ ⁻¹' {φ σ₁} := by rw [← ht]; change rΛ σ₂ ∈ t; rwa [← hdom]
  exact hmem₂.symm

/-- On a finite discrete spin alphabet `S`, `IsLocalOn Λ φ` is equivalent to `DependsOn φ Λ`. -/
theorem isLocalOn_iff_dependsOn [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {Λ : Finset V} {φ : (V → S) → ℝ} : IsLocalOn Λ φ ↔ DependsOn φ (Λ : Set V) := by
  refine ⟨dependsOn_of_isLocalOn, fun hdep ↦ ?_⟩
  cases nonempty_fintype S; obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hdep
  have hg : Measurable g := fun B _ ↦ measurableSet_fintype_pi (g ⁻¹' B)
  exact hg.comp (measurable_restrict_cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V))

/-- A real-valued observable `φ : (V → S) → ℝ` is local if `IsLocalOn Λ φ` holds for some `Λ`. -/
def IsLocalFunc [MeasurableSpace S] (φ : (V → S) → ℝ) : Prop := ∃ Λ : Finset V, IsLocalOn Λ φ
theorem IsLocalFunc.measurable [MeasurableSpace S] {φ : (V → S) → ℝ} (hφ : IsLocalFunc φ) :
    Measurable φ := by rcases hφ with ⟨_, h⟩; exact h.measurable

/-- Concatenation `η_A ξ_{V \ A}` of two spin configurations `η, ξ : V → S` on `A : Finset V`. -/
noncomputable def concatConfig (A : Finset V) (η ξ : V → S) (y : V) : S :=
  by classical exact if y ∈ A then η y else ξ y
@[simp] theorem concatConfig_of_mem {A : Finset V} {η ξ : V → S} {y : V} (hy : y ∈ A) :
    concatConfig A η ξ y = η y := by classical simp [concatConfig, hy]
@[simp] theorem concatConfig_of_notMem {A : Finset V} {η ξ : V → S} {y : V} (hy : y ∉ A) :
    concatConfig A η ξ y = ξ y := by classical simp [concatConfig, hy]
@[simp] theorem concatConfig_self (A : Finset V) (η : V → S) : concatConfig A η η = η := by
  ext y; by_cases hy : y ∈ A <;> simp [hy]
theorem concatConfig_congr_left {A : Finset V} {η₁ η₂ ξ : V → S} (h : ∀ y ∈ A, η₁ y = η₂ y) :
    concatConfig A η₁ ξ = concatConfig A η₂ ξ := by ext y; by_cases hy : y ∈ A <;> simp [hy, h y]

/-- An exhausting sequence `Λ_n ↑ V` of finite volumes (`Tendsto Λ atTop atTop` in `Finset V`). -/
def IsExhaustingSeq (Λ : ℕ → Finset V) : Prop := Filter.Tendsto Λ Filter.atTop Filter.atTop
theorem isExhaustingSeq_iff_forall_finset {Λ : ℕ → Finset V} :
    IsExhaustingSeq Λ ↔ ∀ K : Finset V, ∃ N : ℕ, ∀ n ≥ N, K ⊆ Λ n := Filter.tendsto_atTop_atTop
theorem isExhaustingSeq_iff_of_monotone {Λ : ℕ → Finset V} (hmono : Monotone Λ) :
    IsExhaustingSeq Λ ↔ ∀ v : V, ∃ n : ℕ, v ∈ Λ n := by
  rw [isExhaustingSeq_iff_forall_finset]
  refine ⟨fun h v ↦ let ⟨N, hN⟩ := h {v}; ⟨N, (hN N le_rfl) (Finset.mem_singleton_self v)⟩,
    fun hv K ↦ ?_⟩
  choose idx hidx using hv
  exact ⟨K.sup idx, fun n hn v hvK ↦ hmono ((Finset.le_sup hvK).trans hn) (hidx v)⟩
/-- Closed root balls `n ↦ hTree.ballFinset o n` form an exhausting sequence `Λ_n ↑ V`. -/
theorem isExhaustingSeq_ballFinset {G : SimpleGraph V} [G.LocallyFinite] (hTree : G.IsTree)
    (o : V) : IsExhaustingSeq (hTree.ballFinset o) :=
  (isExhaustingSeq_iff_of_monotone fun _ _ hmn _ hv ↦
    (hTree.mem_ballFinset_iff).mpr (((hTree.mem_ballFinset_iff).mp hv).trans hmn)).mpr fun v ↦
    ⟨G.vertexLength o v, (hTree.mem_ballFinset_iff).mpr le_rfl⟩
end LocalObservables

/-! ### 2. Independent Spin-Flip Kernel `π_t` and Time-Evolved Measure `μ^l_t` -/

/-- Single-site spin-flip transition distribution `P_t(a, ·)` on `S`. -/
noncomputable def spinFlipSingleMeasure (S : Type*) [Fintype S] [MeasurableSpace S]
    (t : ℝ) (a : S) : Measure S :=
  Measure.sum fun b : S ↦ ENNReal.ofReal (spinFlipProb S t a b) • Measure.dirac b

section SpinFlipSingleTheory
variable {V S : Type*} [Fintype S] [MeasurableSpace S]

@[simp] theorem spinFlipSingleMeasure_singleton [DiscreteMeasurableSpace S] (t : ℝ) (a b : S) :
    spinFlipSingleMeasure S t a {b} = ENNReal.ofReal (spinFlipProb S t a b) := by
  classical
  rw [spinFlipSingleMeasure, Measure.sum_apply _ (measurableSet_singleton b), tsum_fintype]
  simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton b), Set.indicator_apply]
theorem isProbabilityMeasure_spinFlipSingleMeasure [Nontrivial S] {t : ℝ} (ht : 0 ≤ t) (a : S) :
    IsProbabilityMeasure (spinFlipSingleMeasure S t a) := ⟨by
  rw [spinFlipSingleMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ spinFlipProb_nonneg ht a b,
    sum_spinFlipProb_right, ENNReal.ofReal_one]⟩

private theorem infinitePi_spinFlip_apply [Nontrivial S] [DiscreteMeasurableSpace S]
    [DecidableEq V] {t : ℝ} (ht : 0 ≤ t) (ω : V → S)
    [∀ x : V, IsProbabilityMeasure (spinFlipSingleMeasure S t (ω x))]
    (I : Finset V) (B : Set (I → S)) :
    Measure.infinitePi (fun x ↦ spinFlipSingleMeasure S t (ω x))
        (cylinder (α := fun _ : V ↦ S) I B) =
      ∑ τ : (I → S), B.indicator
        (fun τ ↦ ENNReal.ofReal (∏ x : I, spinFlipProb S t (ω x.1) (τ x))) τ := by
  classical
  rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict (X := fun _ : V ↦ S) I)
    (measurableSet_fintype_pi B), Measure.infinitePi_map_restrict]
  conv_lhs => rw [show B = ⋃ τ ∈ Finset.univ.filter (· ∈ B), ({τ} : Set (I → S)) by ext; simp]
  rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun τ _ ↦ measurableSet_fintype_pi {τ})]
  simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [show ({τ} : Set (I → S)) = Set.univ.pi (fun x : I ↦ {τ x}) by ext η; simp [funext_iff],
    Measure.pi_pi]
  simp only [spinFlipSingleMeasure_singleton]
  exact (ENNReal.ofReal_prod_of_nonneg fun x _ ↦ spinFlipProb_nonneg ht (ω x.1) (τ x)).symm
end SpinFlipSingleTheory

/-- Site-wise independent spin-flip Markov kernel `π_t(ω, dη) = ⨂_{x ∈ V} P_t(ω_x, dη_x)`. -/
noncomputable def spinFlipKernel (S V : Type*) [Fintype S] [Nontrivial S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (t : ℝ) (ht : 0 ≤ t) : Kernel (V → S) (V → S) where
  toFun ω :=
    have : ∀ x : V, IsProbabilityMeasure (spinFlipSingleMeasure S t (ω x)) :=
      fun x ↦ isProbabilityMeasure_spinFlipSingleMeasure ht (ω x)
    Measure.infinitePi fun x ↦ spinFlipSingleMeasure S t (ω x)
  measurable' := by
    classical
    have : ∀ (ω : V → S) (x : V), IsProbabilityMeasure (spinFlipSingleMeasure S t (ω x)) :=
      fun ω x ↦ isProbabilityMeasure_spinFlipSingleMeasure ht (ω x)
    have : ∀ ω : V → S, IsProbabilityMeasure
        (Measure.infinitePi fun x ↦ spinFlipSingleMeasure S t (ω x)) := fun _ ↦ inferInstance
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders fun s hs ↦ ?_
    obtain ⟨I, B, _, rfl⟩ := (mem_measurableCylinders s).mp hs
    simp_rw [infinitePi_spinFlip_apply ht _ I B]
    refine Finset.measurable_sum _ fun τ _ ↦ ?_
    by_cases hτ : τ ∈ B
    · simp only [Set.indicator_of_mem hτ]
      exact ENNReal.measurable_ofReal.comp <| Finset.measurable_prod _ fun x _ ↦
        (Measurable.of_discrete (f := fun a : S ↦ spinFlipProb S t a (τ x))).comp
          (measurable_pi_apply x.1)
    · simp only [Set.indicator_of_notMem hτ]; exact measurable_const

section SpinFlipEvolution
variable {V S : Type*} [Fintype S] [MeasurableSpace S]

/-- Markov-kernel instance for the independent site-wise spin-flip kernel `π_t` (`t ≥ 0`). -/
instance instIsMarkovKernelSpinFlipKernel [Nontrivial S] [DiscreteMeasurableSpace S]
    (t : ℝ) (ht : 0 ≤ t) : IsMarkovKernel (spinFlipKernel S V t ht) where
  isProbabilityMeasure ω := by
    have : ∀ x : V, IsProbabilityMeasure (spinFlipSingleMeasure S t (ω x)) :=
      fun x ↦ isProbabilityMeasure_spinFlipSingleMeasure ht (ω x)
    change IsProbabilityMeasure (Measure.infinitePi fun x ↦ spinFlipSingleMeasure S t (ω x))
    infer_instance

theorem spinFlipKernel_cylinder [Nontrivial S] [DiscreteMeasurableSpace S] [DecidableEq V]
    {t : ℝ} (ht : 0 ≤ t) (ω : V → S) (I : Finset V) (B : Set (I → S)) :
    spinFlipKernel S V t ht ω (cylinder (α := fun _ : V ↦ S) I B) =
      ∑ τ : (I → S), B.indicator
        (fun τ ↦ ENNReal.ofReal (∏ x : I, spinFlipProb S t (ω x.1) (τ x))) τ := by
  have : ∀ x : V, IsProbabilityMeasure (spinFlipSingleMeasure S t (ω x)) :=
    fun x ↦ isProbabilityMeasure_spinFlipSingleMeasure ht (ω x)
  exact infinitePi_spinFlip_apply ht ω I B

private theorem integrable_prod_spinFlipProb [Nontrivial S] [DiscreteMeasurableSpace S]
    {μ : Measure (V → S)} [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t)
    (Λ : Finset V) (η : Λ → S) :
    Integrable (fun ω : V → S ↦ ∏ x : Λ, spinFlipProb S t (ω x.1) (η x)) μ := by
  refine Integrable.of_bound ((Finset.measurable_prod _ fun x _ ↦
    (Measurable.of_discrete (f := fun a : S ↦ spinFlipProb S t a (η x))).comp
      (measurable_pi_apply x.1)).aestronglyMeasurable) 1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun x _ ↦ spinFlipProb_nonneg ht (ω x.1) (η x))]
  exact Finset.prod_le_one₀ (fun x _ ↦ spinFlipProb_nonneg ht (ω x.1) (η x)) fun x _ ↦
    (Finset.single_le_sum (fun b _ ↦ spinFlipProb_nonneg ht (ω x.1) b)
      (Finset.mem_univ _)).trans_eq (sum_spinFlipProb_right t (ω x.1))

private theorem spinFlipComp_real_cylinder_singleton [Nontrivial S] [DiscreteMeasurableSpace S]
    {μ : Measure (V → S)} [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) (Λ : Finset V) (η : Λ → S) :
    (spinFlipKernel S V t ht ∘ₘ μ).real (cylinder (α := fun _ : V ↦ S) Λ {η}) =
      ∫ ω, (∏ x : Λ, spinFlipProb S t (ω x.1) (η x)) ∂μ := by
  classical
  let P : (V → S) → ℝ := fun ω ↦ ∏ x : Λ, spinFlipProb S t (ω x.1) (η x)
  have hP : ∀ ω, 0 ≤ P ω := fun ω ↦ Finset.prod_nonneg fun x _ ↦ spinFlipProb_nonneg ht (ω x.1) _
  rw [Measure.real, Measure.bind_apply (measurableSet_fintype_pi {η}).cylinder
    (spinFlipKernel S V t ht).aemeasurable]
  have hker : ∀ ω, spinFlipKernel S V t ht ω (cylinder (α := fun _ : V ↦ S) Λ {η}) =
      ENNReal.ofReal (P ω) := fun ω ↦ by
    rw [spinFlipKernel_cylinder ht ω Λ {η}]; simp [P, Set.indicator_apply]
  simp_rw [hker]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_prod_spinFlipProb ht Λ η)
    (Eventually.of_forall hP), ENNReal.toReal_ofReal (integral_nonneg hP)]

variable (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} {Q : S → S → ℝ} {l : S → ℝ}

/-- Time-evolved infinite-volume tree measure `μ^l_t = π_t ∘ₘ μ^l` at time `t ≥ 0`. -/
noncomputable def timeEvolvedTreeMeasure [Nontrivial S] [DiscreteMeasurableSpace S]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) (t : ℝ) (ht : 0 ≤ t) :
    Measure (V → S) :=
  spinFlipKernel S V t ht ∘ₘ treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp
/-- Probability-measure instance for the spin-flip-evolved tree measure `μ^l_t`. -/
instance instIsProbabilityMeasureTimeEvolvedTreeMeasure [Nontrivial S] [DiscreteMeasurableSpace S]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) :=
  ⟨by rw [timeEvolvedTreeMeasure, Measure.comp_apply_univ, measure_univ]⟩

/-- Two-layer expectation identity for observables `g ∘ Λ.restrict` supported on `Λ`. -/
theorem integral_timeEvolvedTreeMeasure_comp_restrict [Nontrivial S] [DiscreteMeasurableSpace S]
    [DecidableEq V] (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    (hQ : IsPosSymmetricTransfer Q) (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (t : ℝ) (ht : 0 ≤ t) (Λ : Finset V) (g : (Λ → S) → ℝ) :
    ∫ σ, g (Finset.restrict (π := fun _ : V ↦ S) Λ σ)
        ∂(timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) =
      ∫ ω, (∑ η : (Λ → S), g η * ∏ x : Λ, spinFlipProb S t (ω x.1) (η x))
        ∂(treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp) := by
  have hg_meas : Measurable g := fun B _ ↦ measurableSet_fintype_pi (g ⁻¹' B)
  rw [← integral_map (Finset.measurable_restrict (X := fun _ : V ↦ S) Λ).aemeasurable
    hg_meas.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  have hterm : ∀ η : (Λ → S), ((timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht).map
      (Finset.restrict (π := fun _ : V ↦ S) Λ)).real {η} • g η =
      ∫ ω, (g η * ∏ x : Λ, spinFlipProb S t (ω x.1) (η x))
        ∂(treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp) := fun η ↦ by
    rw [map_measureReal_apply (Finset.measurable_restrict (X := fun _ : V ↦ S) Λ)
      (measurableSet_fintype_pi {η})]
    change (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht).real
      (cylinder (α := fun _ : V ↦ S) Λ {η}) • g η = _
    rw [timeEvolvedTreeMeasure, spinFlipComp_real_cylinder_singleton ht Λ η, smul_eq_mul,
      mul_comm, ← integral_const_mul]
  simp_rw [hterm]
  exact (integral_finsetSum Finset.univ fun η _ ↦
    (integrable_prod_spinFlipProb ht Λ η).const_mul (g η)).symm

/-- Two-layer expectation identity for any local observable `φ : (V → S) → ℝ` satisfying
`IsLocalOn Λ φ`. -/
theorem integral_timeEvolvedTreeMeasure_of_isLocalOn [Nontrivial S] [DiscreteMeasurableSpace S]
    [DecidableEq V] (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    (hQ : IsPosSymmetricTransfer Q) (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (t : ℝ) (ht : 0 ≤ t) {Λ : Finset V} {φ : (V → S) → ℝ} (hφ : IsLocalOn Λ φ) (ξ : V → S) :
    ∫ σ, φ σ ∂(timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) =
      ∫ ω, (∑ η : (Λ → S), φ (fun v ↦ if hv : v ∈ Λ then η ⟨v, hv⟩ else ξ v) *
          ∏ x : Λ, spinFlipProb S t (ω x.1) (η x))
        ∂(treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp) := by
  let g : (Λ → S) → ℝ := fun η ↦ φ (fun v ↦ if hv : v ∈ Λ then η ⟨v, hv⟩ else ξ v)
  have hφ_eq : ∀ σ : V → S, φ σ = g (Finset.restrict (π := fun _ : V ↦ S) Λ σ) := fun σ ↦
    dependsOn_of_isLocalOn hφ fun v hv ↦ by simp [Finset.mem_coe.mp hv]
  rw [integral_congr_ae (Eventually.of_forall hφ_eq)]
  exact integral_timeEvolvedTreeMeasure_comp_restrict G hTree hReg hQ hl_mem hl_fp t ht Λ g

/-- Exact two-layer finite-volume formula for `(timeEvolvedTreeMeasure ...).real` on any cylinder
over `closureFinset G Λ` (`IsConnectedFinset G Λ`). -/
theorem timeEvolvedTreeMeasure_real_cylinder_closureFinset [Nontrivial S]
    [DiscreteMeasurableSpace S] [DecidableEq V] (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) (t : ℝ) (ht : 0 ≤ t)
    {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) (A : Set (closureFinset G Λ → S)) :
    (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht).real
        (cylinder (α := fun _ : V ↦ S) (closureFinset G Λ) A) =
      (∑ ω : (closureFinset G Λ → S), connMarkovWeight G hQ l Λ ω *
        ∑ τ : (closureFinset G Λ → S),
          A.indicator (fun τ ↦ ∏ v : closureFinset G Λ, spinFlipProb S t (ω v) (τ v)) τ) /
        connMarkovPartition G hQ l Λ := by
  let C := closureFinset G Λ; let g : (C → S) → ℝ := A.indicator 1
  have hl_pos : ∀ i, 0 < l i := (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp).2
  have hZ_pos : 0 < connMarkovPartition G hQ l Λ := connMarkovPartition_pos G hQ hl_pos Λ
  have : IsProbabilityMeasure (connMarkovClosedMeasure G hQ l Λ) :=
    isProbabilityMeasure_connMarkovClosedMeasure G hQ hl_pos Λ
  have hind : (fun σ : V → S ↦ g (Finset.restrict (π := fun _ : V ↦ S) C σ)) =
      (cylinder (α := fun _ : V ↦ S) C A).indicator 1 := by
    ext σ; by_cases h : Finset.restrict (π := fun _ : V ↦ S) C σ ∈ A <;> simp [g, cylinder, h]
  rw [← integral_indicator_one (measurableSet_fintype_pi A).cylinder, ← hind,
    integral_timeEvolvedTreeMeasure_comp_restrict G hTree hReg hQ hl_mem hl_fp t ht C g]
  let H : (C → S) → ℝ :=
    fun ω ↦ ∑ τ : (C → S), A.indicator (fun τ ↦ ∏ v : C, spinFlipProb S t (ω v) (τ v)) τ
  have hH_meas : Measurable H := fun B _ ↦ measurableSet_fintype_pi (H ⁻¹' B)
  have hH_eq : ∀ ω : V → S, (∑ τ : (C → S), g τ * ∏ v : C, spinFlipProb S t (ω v.1) (τ v)) =
      H (Finset.restrict (π := fun _ : V ↦ S) C ω) := fun ω ↦
    Finset.sum_congr rfl fun τ _ ↦ by by_cases h : τ ∈ A <;> simp [g, h]
  simp_rw [hH_eq]
  rw [← integral_map (Finset.measurable_restrict (X := fun _ : V ↦ S) C).aemeasurable
    hH_meas.aestronglyMeasurable,
    map_restrict_closureFinset_treeMarkovMeasure G hTree hReg hQ hl_mem hl_fp hΛ,
    integral_fintype Integrable.of_finite]
  symm; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.real, connMarkovClosedMeasure_singleton,
    ENNReal.toReal_ofReal (div_nonneg (connMarkovWeight_pos G hQ hl_pos Λ ω).le hZ_pos.le),
    smul_eq_mul, div_mul_eq_mul_div]

/-- Product-event specialization of `timeEvolvedTreeMeasure_real_cylinder_closureFinset`. -/
theorem timeEvolvedTreeMeasure_real_pi_closureFinset [Nontrivial S] [DiscreteMeasurableSpace S]
    [DecidableEq V] (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    (hQ : IsPosSymmetricTransfer Q) (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (t : ℝ) (ht : 0 ≤ t) {Λ : Finset V} (hΛ : IsConnectedFinset G Λ)
    (T : closureFinset G Λ → Set S) :
    (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht).real
        {σ : V → S | ∀ v : closureFinset G Λ, σ v.1 ∈ T v} =
      (∑ ω : (closureFinset G Λ → S), connMarkovWeight G hQ l Λ ω *
        ∏ v : closureFinset G Λ, ∑ s : S, (T v).indicator (spinFlipProb S t (ω v)) s) /
        connMarkovPartition G hQ l Λ := by
  let A : Set (closureFinset G Λ → S) := {τ | ∀ v, τ v ∈ T v}
  rw [show {σ : V → S | ∀ v : closureFinset G Λ, σ v.1 ∈ T v} =
    cylinder (α := fun _ : V ↦ S) (closureFinset G Λ) A by ext; rfl,
    timeEvolvedTreeMeasure_real_cylinder_closureFinset G hTree hReg hQ hl_mem hl_fp t ht hΛ A]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ congrArg (connMarkovWeight G hQ l Λ ω * ·) ?_
  trans ∑ τ : (closureFinset G Λ → S),
      ∏ v : closureFinset G Λ, (T v).indicator (spinFlipProb S t (ω v)) (τ v)
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : τ ∈ A
    · rw [Set.indicator_of_mem hτ]
      exact Finset.prod_congr rfl fun v _ ↦ (Set.indicator_of_mem (hτ v) _).symm
    · rw [Set.indicator_of_notMem hτ]
      obtain ⟨v₀, hv₀⟩ : ∃ v, τ v ∉ T v := by simpa [A] using hτ
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (Set.indicator_of_notMem hv₀ _)).symm
  · exact (Fintype.prod_sum fun (v : closureFinset G Λ) (s : S) ↦
      (T v).indicator (spinFlipProb S t (ω v)) s).symm

private theorem real_cylinder_pos_of_subset_closure [Nontrivial S] [DiscreteMeasurableSpace S]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    (hQ : IsPosSymmetricTransfer Q) (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (t : ℝ) (ht : 0 ≤ t) (K B : Finset V) (hB : IsConnectedFinset G B)
    (hK : K ⊆ closureFinset G B) (ζ : V → S) :
    0 < (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht).real
      {σ : V → S | ∀ y ∈ K, σ y = ζ y} := by
  classical
  let T : closureFinset G B → Set S := fun v ↦ if v.1 ∈ K then {ζ v.1} else Set.univ
  have hev : {σ : V → S | ∀ y ∈ K, σ y = ζ y} =
      {σ : V → S | ∀ v : closureFinset G B, σ v.1 ∈ T v} := by
    ext σ; simp only [Set.mem_ofPred_eq, T]
    exact ⟨fun h ⟨v, _⟩ ↦ by by_cases hv : v ∈ K <;> simp [hv, h v],
      fun h y hy ↦ by simpa [hy] using h ⟨y, hK hy⟩⟩
  rw [hev, timeEvolvedTreeMeasure_real_pi_closureFinset G hTree hReg hQ hl_mem hl_fp t ht hB T]
  have hl_pos : ∀ i, 0 < l i := (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp).2
  refine div_pos ?_ (connMarkovPartition_pos G hQ hl_pos B)
  let ω₀ : closureFinset G B → S := fun v ↦ ζ v.1
  refine Finset.sum_pos' (fun ω _ ↦ mul_nonneg (connMarkovWeight_pos G hQ hl_pos B ω).le <|
    Finset.prod_nonneg fun v _ ↦ Finset.sum_nonneg fun s _ ↦
      Set.indicator_nonneg (fun _ _ ↦ spinFlipProb_nonneg ht (ω v) _) s)
    ⟨ω₀, Finset.mem_univ ω₀, mul_pos (connMarkovWeight_pos G hQ hl_pos B ω₀) <|
      Finset.prod_pos fun v _ ↦ Finset.sum_pos'
        (fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ spinFlipProb_nonneg ht _ _) s)
        ⟨ζ v.1, Finset.mem_univ _, ?_⟩⟩
  have hmem : ζ v.1 ∈ T v := by dsimp [T]; split_ifs <;> simp
  rw [Set.indicator_of_mem hmem]; exact spinFlipProb_self_pos t (ζ v.1)

/-- Non-nullness: every finite-coordinate cylinder `{σ : V → S | ∀ y ∈ K, σ y = ζ y}` has strictly
positive real probability under `timeEvolvedTreeMeasure` for all `t ≥ 0`. -/
theorem timeEvolvedTreeMeasure_real_cylinder_pos [Nontrivial S] [DiscreteMeasurableSpace S]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (t : ℝ) (ht : 0 ≤ t) (K : Finset V) (ζ : V → S) :
    0 < (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht).real
      {σ : V → S | ∀ y ∈ K, σ y = ζ y} := by
  let o₀ : V := Classical.choice hTree.connected.nonempty
  exact real_cylinder_pos_of_subset_closure G hTree hReg hQ hl_mem hl_fp t ht K
    (hTree.ballFinset o₀ (K.sup (G.vertexLength o₀))) (isConnectedFinset_ballFinset hTree o₀ _)
    (fun _ hv ↦ subset_closureFinset G _ ((hTree.mem_ballFinset_iff).mpr (Finset.le_sup hv))) ζ

theorem timeEvolvedTreeMeasure_cylinder_ne_zero [Nontrivial S] [DiscreteMeasurableSpace S]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1)) (hQ : IsPosSymmetricTransfer Q)
    (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (t : ℝ) (ht : 0 ≤ t) (K : Finset V) (ζ : V → S) :
    timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht
      {σ : V → S | ∀ y ∈ K, σ y = ζ y} ≠ 0 := fun h0 ↦ by
  have hpos := timeEvolvedTreeMeasure_real_cylinder_pos G hTree hReg hQ hl_mem hl_fp t ht K ζ
  rw [Measure.real, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
end SpinFlipEvolution

/-! ### 3. Goodness, Quasilocal Gibbsianness, and Remark 2 Single-Site/Quasilocal Kernel -/

section GoodnessAndGibbs
variable {V S : Type*}

/-- Finite-volume exterior conditioning event `{σ : V → S | ∀ y ∈ Δ, y ≠ x → σ y = ζ y}`. -/
def outsideEvent (x : V) (Δ : Finset V) (ζ : V → S) : Set (V → S) :=
  {σ : V → S | ∀ y ∈ Δ, y ≠ x → σ y = ζ y}
theorem outsideEvent_eq_erase [DecidableEq V] (x : V) (Δ : Finset V) (ζ : V → S) :
    outsideEvent x Δ ζ = {σ : V → S | ∀ y ∈ Δ.erase x, σ y = ζ y} := by
  ext σ; simp only [outsideEvent, Set.mem_ofPred_eq, Finset.mem_erase]
  exact ⟨fun h y ⟨hyx, hyΔ⟩ ↦ h y hyΔ hyx, fun h y hyΔ hyx ↦ h y ⟨hyx, hyΔ⟩⟩
theorem measurableSet_outsideEvent [MeasurableSpace S] [MeasurableSingletonClass S]
    (x : V) (Δ : Finset V) (ζ : V → S) : MeasurableSet (outsideEvent x Δ ζ) := by
  classical
  rw [outsideEvent_eq_erase, show {σ : V → S | ∀ y ∈ Δ.erase x, σ y = ζ y} =
    ⋂ y ∈ Δ.erase x, {σ : V → S | σ y = ζ y} by ext; simp]
  exact Finset.measurableSet_biInter _ fun y _ ↦ measurableSet_eval_eq y (ζ y)

private theorem isFiniteMeasure_cond {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Set Ω) :
    IsFiniteMeasure (ProbabilityTheory.cond μ s) := by
  by_cases h0 : μ s = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]; infer_instance
  · by_cases htop : μ s = ⊤
    · rw [show ProbabilityTheory.cond μ s = 0 by unfold ProbabilityTheory.cond; simp [htop]]
      infer_instance
    · have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 htop; infer_instance

private theorem cond_real_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s t : Set Ω) :
    (ProbabilityTheory.cond μ s).real t ≤ 1 := by
  by_cases h0 : μ s = 0
  · simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]
  · by_cases htop : μ s = ⊤
    · simp [show ProbabilityTheory.cond μ s = 0 by unfold ProbabilityTheory.cond; simp [htop]]
    · have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 htop
      exact (measureReal_mono (Set.subset_univ t)).trans_eq probReal_univ

/-- Conditional expectation `μ(φ | ζ_{Δ \ {x}})` of `φ` given spins on `Δ \ {x}`. -/
noncomputable def condExpectOutside [MeasurableSpace S] (μ : Measure (V → S)) (x : V)
    (Δ : Finset V) (ζ : V → S) (φ : (V → S) → ℝ) : ℝ :=
  ∫ σ, φ σ ∂(ProbabilityTheory.cond μ (outsideEvent x Δ ζ))
/-- Set of boundary-condition oscillations of `condExpectOutside` outside `A : Finset V`. -/
noncomputable def goodnessOscSet [MeasurableSpace S] (μ : Measure (V → S)) (η : V → S) (x : V)
    (φ : (V → S) → ℝ) (A : Finset V) : Set ℝ :=
  {r : ℝ | ∃ (ξ₁ ξ₂ : V → S) (Δ : Finset V), A ⊆ Δ ∧
    r = |condExpectOutside μ x Δ (concatConfig A η ξ₁) φ -
      condExpectOutside μ x Δ (concatConfig A η ξ₂) φ|}
/-- Configuration `η` is *good* for `μ` when boundary-condition oscillations of local conditional
expectations vanish along every exhausting sequence. -/
def IsGoodConfig [MeasurableSpace S] (μ : Measure (V → S)) (η : V → S) : Prop :=
  ∀ (x : V) (φ : (V → S) → ℝ), IsLocalFunc φ → ∀ (Λ : ℕ → Finset V), IsExhaustingSeq Λ →
    Filter.Tendsto (fun n ↦ sSup (goodnessOscSet μ η x φ (Λ n))) Filter.atTop (nhds 0)
/-- Configuration `η` is *bad* for `μ` when `¬IsGoodConfig μ η`. -/
def IsBadConfig [MeasurableSpace S] (μ : Measure (V → S)) (η : V → S) : Prop := ¬IsGoodConfig μ η
/-- Measure `μ` is *quasilocally Gibbs* when every configuration `η : V → S` is good for `μ`. -/
def IsQuasilocallyGibbs [MeasurableSpace S] (μ : Measure (V → S)) : Prop :=
  ∀ η : V → S, IsGoodConfig μ η

/-- Single-site finite-volume conditional probability `μ(σ_x = a | ζ_{Δ \ {x}})`. -/
noncomputable def singleSiteCondProb [MeasurableSpace S] (μ : Measure (V → S)) (x : V)
    (Δ : Finset V) (ζ : V → S) (a : S) : ℝ :=
  (ProbabilityTheory.cond μ (outsideEvent x Δ ζ)).real {σ : V → S | σ x = a}
theorem singleSiteCondProb_nonneg [MeasurableSpace S] (μ : Measure (V → S)) (x : V)
    (Δ : Finset V) (ζ : V → S) (a : S) : 0 ≤ singleSiteCondProb μ x Δ ζ a := measureReal_nonneg
theorem singleSiteCondProb_le_one [MeasurableSpace S] (μ : Measure (V → S)) (x : V)
    (Δ : Finset V) (ζ : V → S) (a : S) : singleSiteCondProb μ x Δ ζ a ≤ 1 := cond_real_le_one μ _ _
/-- Set of single-site conditional probability oscillations outside `A : Finset V`. -/
noncomputable def singleSiteOscSet [MeasurableSpace S] (μ : Measure (V → S)) (η : V → S) (x : V)
    (a : S) (A : Finset V) : Set ℝ :=
  {r : ℝ | ∃ (ξ₁ ξ₂ : V → S) (Δ : Finset V), A ⊆ Δ ∧
    r = |singleSiteCondProb μ x Δ (concatConfig A η ξ₁) a -
      singleSiteCondProb μ x Δ (concatConfig A η ξ₂) a|}
theorem zero_mem_singleSiteOscSet [MeasurableSpace S] (μ : Measure (V → S)) (η : V → S) (x : V)
    (a : S) (A : Finset V) : 0 ∈ singleSiteOscSet μ η x a A := ⟨η, η, A, Finset.Subset.rfl, by simp⟩
theorem bddAbove_singleSiteOscSet [MeasurableSpace S] (μ : Measure (V → S)) (η : V → S) (x : V)
    (a : S) (A : Finset V) : BddAbove (singleSiteOscSet μ η x a A) := ⟨1, by
  rintro r ⟨ξ₁, ξ₂, Δ, -, rfl⟩
  exact abs_sub_le_iff.mpr
    ⟨by linarith [singleSiteCondProb_le_one μ x Δ (concatConfig A η ξ₁) a,
          singleSiteCondProb_nonneg μ x Δ (concatConfig A η ξ₂) a],
     by linarith [singleSiteCondProb_le_one μ x Δ (concatConfig A η ξ₂) a,
          singleSiteCondProb_nonneg μ x Δ (concatConfig A η ξ₁) a]⟩⟩
theorem sSup_singleSiteOscSet_nonneg [MeasurableSpace S] (μ : Measure (V → S)) (η : V → S) (x : V)
    (a : S) (A : Finset V) : 0 ≤ sSup (singleSiteOscSet μ η x a A) :=
  le_csSup (bddAbove_singleSiteOscSet μ η x a A) (zero_mem_singleSiteOscSet μ η x a A)

/-- Single-site characterization of goodness: on a finite spin alphabet `S`, `IsGoodConfig μ η`
across all local observables `φ` is equivalent to vanishing of single-site conditional probability
oscillations along every exhausting sequence. -/
theorem isGoodConfig_iff_singleSite [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (μ : Measure (V → S)) (η : V → S) :
    IsGoodConfig μ η ↔ ∀ (x : V) (a : S) (Λ : ℕ → Finset V), IsExhaustingSeq Λ →
      Filter.Tendsto (fun n ↦ sSup (singleSiteOscSet μ η x a (Λ n))) Filter.atTop (nhds 0) := by
  classical
  cases nonempty_fintype S
  refine ⟨fun hGood x a Λ hΛ ↦ ?_, fun hSingle x φ ⟨K, hK⟩ Λ hΛ ↦ ?_⟩
  · let φ : (V → S) → ℝ := ({σ : V → S | σ x = a}).indicator 1
    have hφ_loc : IsLocalFunc φ := ⟨{x}, isLocalOn_iff_dependsOn.mpr fun σ₁ σ₂ h ↦ by
      simp [φ, Set.indicator_apply, h x (by simp)]⟩
    have heq : ∀ Δ ζ, condExpectOutside μ x Δ ζ φ = singleSiteCondProb μ x Δ ζ a := fun Δ ζ ↦ by
      have := isFiniteMeasure_cond μ (outsideEvent x Δ ζ)
      exact integral_indicator_one (measurableSet_eval_eq x a)
    have hset : ∀ n, goodnessOscSet μ η x φ (Λ n) = singleSiteOscSet μ η x a (Λ n) := fun n ↦ by
      ext r; simp [goodnessOscSet, singleSiteOscSet, heq]
    simpa [hset] using hGood x φ hφ_loc Λ hΛ
  · have hdep : DependsOn φ (K : Set V) := dependsOn_of_isLocalOn hK
    obtain ⟨N₀, hN₀⟩ := isExhaustingSeq_iff_forall_finset.mp hΛ (insert x K)
    have hexpand : ∀ {n : ℕ}, N₀ ≤ n → ∀ {Δ : Finset V}, Λ n ⊆ Δ → ∀ ξ : V → S,
        condExpectOutside μ x Δ (concatConfig (Λ n) η ξ) φ =
          ∑ a : S, φ (Function.update η x a) *
            singleSiteCondProb μ x Δ (concatConfig (Λ n) η ξ) a := fun {n} hn {Δ} hΔ ξ ↦ by
      let ζ := concatConfig (Λ n) η ξ
      have hK_sub : K ⊆ Λ n := (Finset.subset_insert x K).trans (hN₀ n hn)
      have := isFiniteMeasure_cond μ (outsideEvent x Δ ζ)
      have hae : φ =ᵐ[ProbabilityTheory.cond μ (outsideEvent x Δ ζ)]
          fun σ ↦ ∑ a : S, φ (Function.update η x a) *
            ({τ : V → S | τ x = a}).indicator (1 : (V → S) → ℝ) σ :=
        ProbabilityTheory.ae_cond_of_forall_mem (measurableSet_outsideEvent x Δ ζ) fun σ hσ ↦ by
          have hupd : φ σ = φ (Function.update η x (σ x)) := hdep fun y hy ↦ by
            by_cases hyx : y = x
            · subst hyx; simp
            · have hyΛ : y ∈ Λ n := hK_sub hy
              rw [Function.update_of_ne hyx, hσ y (hΔ hyΛ) hyx]; exact concatConfig_of_mem hyΛ
          exact hupd.trans (by simp [Set.indicator_apply])
      rw [condExpectOutside, integral_congr_ae hae, integral_finsetSum _ fun a _ ↦
        (integrable_indicator_iff (measurableSet_eval_eq x a) |>.mpr
          (integrableOn_const (by simp))).const_mul _]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [integral_const_mul, integral_indicator_one (measurableSet_eval_eq x a),
          singleSiteCondProb]
    have hbound_elem : ∀ {n : ℕ}, N₀ ≤ n → ∀ r ∈ goodnessOscSet μ η x φ (Λ n),
        r ≤ ∑ a : S, |φ (Function.update η x a)| * sSup (singleSiteOscSet μ η x a (Λ n)) := by
      rintro n hn r ⟨ξ₁, ξ₂, Δ, hΔ, rfl⟩
      have hsub_sum : condExpectOutside μ x Δ (concatConfig (Λ n) η ξ₁) φ -
          condExpectOutside μ x Δ (concatConfig (Λ n) η ξ₂) φ =
          ∑ a : S, φ (Function.update η x a) *
            (singleSiteCondProb μ x Δ (concatConfig (Λ n) η ξ₁) a -
              singleSiteCondProb μ x Δ (concatConfig (Λ n) η ξ₂) a) := by
        rw [hexpand hn hΔ ξ₁, hexpand hn hΔ ξ₂, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ (mul_sub _ _ _).symm
      rw [hsub_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_singleSiteOscSet μ η x a (Λ n)) ⟨ξ₁, ξ₂, Δ, hΔ, rfl⟩) (abs_nonneg _)
    exact squeeze_zero'
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦
        le_csSup ⟨_, hbound_elem hn⟩ ⟨η, η, Λ n, Finset.Subset.rfl, by simp⟩⟩)
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦
        csSup_le ⟨0, η, η, Λ n, Finset.Subset.rfl, by simp⟩ (hbound_elem hn)⟩)
      (by simpa using tendsto_finsetSum fun a _ ↦
        (hSingle x a Λ hΛ).const_mul |φ (Function.update η x a)|)

variable {G : SimpleGraph V} [G.LocallyFinite]

/-- Finite-volume single-site conditional probability `μ(σ_x = a | η_{B_n(x) \ {x}})`. -/
noncomputable def ballSingleSiteCondProb (hTree : G.IsTree) [MeasurableSpace S]
    (μ : Measure (V → S)) (x : V) (a : S) (n : ℕ) (η : V → S) : ℝ :=
  singleSiteCondProb μ x (hTree.ballFinset x n) η a

theorem continuous_ballSingleSiteCondProb (hTree : G.IsTree) [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] (μ : Measure (V → S)) (x : V) (a : S) (n : ℕ) :
    Continuous (ballSingleSiteCondProb hTree μ x a n) := by
  refine IsLocallyConstant.continuous <| (IsLocallyConstant.iff_exists_open _).mpr fun η₀ ↦ ?_
  let U : Set (V → S) := ⋂ y ∈ hTree.ballFinset x n, (fun η : V → S ↦ η y) ⁻¹' {η₀ y}
  refine ⟨U, isOpen_biInter_finset fun y _ ↦
    (isOpen_discrete {η₀ y}).preimage (continuous_apply y), by simp [U], fun η hη ↦ ?_⟩
  have hev : outsideEvent x (hTree.ballFinset x n) η =
      outsideEvent x (hTree.ballFinset x n) η₀ := by
    ext σ; simp only [outsideEvent, Set.mem_ofPred_eq]
    refine forall₂_congr fun y hy ↦ imp_congr_right fun _ ↦ ?_
    have hyU : η y = η₀ y := Set.mem_iInter₂.mp hη y hy; rw [hyU]
  simp [ballSingleSiteCondProb, singleSiteCondProb, hev]

private theorem abs_ballSingleSiteCondProb_sub_le_sSup [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (hTree : G.IsTree) (μ : Measure (V → S)) [IsFiniteMeasure μ]
    (x : V) (a : S) {k m : ℕ} (hkm : k ≤ m) {η η' : V → S}
    (hagree : ∀ y ∈ hTree.ballFinset x k, η' y = η y)
    (hpos : μ (outsideEvent x (hTree.ballFinset x k) η') ≠ 0) :
    |ballSingleSiteCondProb hTree μ x a m η' - ballSingleSiteCondProb hTree μ x a k η'| ≤
      sSup (singleSiteOscSet μ η x a (hTree.ballFinset x k)) := by
  classical
  cases nonempty_fintype S
  let Bk := hTree.ballFinset x k; let Bm := hTree.ballFinset x m
  have hsub : Bk ⊆ Bm := fun v hv ↦
    (hTree.mem_ballFinset_iff).mpr (((hTree.mem_ballFinset_iff).mp hv).trans hkm)
  have hx_k : x ∈ Bk := by simp [Bk]
  let D : Finset V := Bm \ Bk
  let ξ : (D → S) → V → S := fun τ v ↦ if hv : v ∈ D then τ ⟨v, hv⟩ else a
  let ζ : (D → S) → V → S := fun τ ↦ concatConfig Bk η' (ξ τ)
  let Ek := outsideEvent x Bk η'; let Em : (D → S) → Set (V → S) := fun τ ↦ outsideEvent x Bm (ζ τ)
  let Ax : Set (V → S) := {σ | σ x = a}; have hAx : MeasurableSet Ax := measurableSet_eval_eq x a
  have hpart_mem : ∀ σ : V → S, σ ∈ Ek ↔ ∃ τ : (D → S), σ ∈ Em τ := fun σ ↦
    ⟨fun hσ ↦ ⟨fun y ↦ σ y.1, fun y hyBm hyx ↦ by
      by_cases hyBk : y ∈ Bk
      · simp [ζ, hyBk, hσ y hyBk hyx]
      · have hyD : y ∈ D := Finset.mem_sdiff.mpr ⟨hyBm, hyBk⟩; simp [ζ, ξ, hyBk, hyD]⟩,
     fun ⟨τ, hσ⟩ y hyBk hyx ↦ by simpa [ζ, hyBk] using hσ y (hsub hyBk) hyx⟩
  have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (D → S))) Em := fun τ₁ _ τ₂ _ hne ↦
    Set.disjoint_left.mpr fun σ h₁ h₂ ↦ hne <| funext fun ⟨y, hyD⟩ ↦ by
      obtain ⟨hyBm, hyNotBk⟩ := Finset.mem_sdiff.mp hyD
      have hyx : y ≠ x := fun h ↦ hyNotBk (h ▸ hx_k)
      have e₁ := h₁ y hyBm hyx; have e₂ := h₂ y hyBm hyx
      simp only [ζ, ξ, concatConfig_of_notMem hyNotBk, hyD, ↓reduceDIte] at e₁ e₂
      exact e₁.symm.trans e₂
  have hEk_eq : Ek = ⋃ τ ∈ (Finset.univ : Finset (D → S)), Em τ := by ext σ; simp [hpart_mem σ]
  have hsum_Ek : μ.real Ek = ∑ τ : (D → S), μ.real (Em τ) := by
    conv_lhs => rw [hEk_eq]
    exact measureReal_biUnion_finset hdisj
      (fun τ _ ↦ measurableSet_outsideEvent x Bm (ζ τ)) (fun _ _ ↦ measure_ne_top μ _)
  have hsum_inter : μ.real (Ek ∩ Ax) =
      ∑ τ : (D → S), singleSiteCondProb μ x Bm (ζ τ) a * μ.real (Em τ) := by
    have hdisj' : PairwiseDisjoint (↑(Finset.univ : Finset (D → S))) (fun τ ↦ Em τ ∩ Ax) :=
      fun τ₁ h₁ τ₂ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
    conv_lhs => rw [hEk_eq, Set.iUnion₂_inter]
    rw [measureReal_biUnion_finset hdisj'
      (fun τ _ ↦ (measurableSet_outsideEvent x Bm (ζ τ)).inter hAx) (fun _ _ ↦ measure_ne_top μ _)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hmul := congrArg ENNReal.toReal
      (ProbabilityTheory.cond_mul_eq_inter (measurableSet_outsideEvent x Bm (ζ τ)) Ax μ)
    rwa [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ← singleSiteCondProb, eq_comm] at hmul
  have hEk_pos : 0 < μ.real Ek := ENNReal.toReal_pos hpos (measure_ne_top μ Ek)
  have hfk : ballSingleSiteCondProb hTree μ x a k η' = μ.real (Ek ∩ Ax) / μ.real Ek := by
    rw [ballSingleSiteCondProb, singleSiteCondProb, Measure.real,
      ProbabilityTheory.cond_apply (measurableSet_outsideEvent x Bk η') μ Ax,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, Measure.real, Measure.real]
  rw [hfk, hsum_inter]
  have hdiff : ballSingleSiteCondProb hTree μ x a m η' -
      (∑ τ : (D → S), singleSiteCondProb μ x Bm (ζ τ) a * μ.real (Em τ)) / μ.real Ek =
      (∑ τ : (D → S), (singleSiteCondProb μ x Bm η' a - singleSiteCondProb μ x Bm (ζ τ) a) *
        μ.real (Em τ)) / μ.real Ek := by
    rw [sub_div' hEk_pos.ne', hsum_Ek, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [ballSingleSiteCondProb]; ring
  rw [hdiff, abs_div, abs_of_pos hEk_pos, div_le_iff₀ hEk_pos]
  calc |∑ τ : (D → S), (singleSiteCondProb μ x Bm η' a - singleSiteCondProb μ x Bm (ζ τ) a) *
          μ.real (Em τ)|
      ≤ ∑ τ : (D → S), |singleSiteCondProb μ x Bm η' a - singleSiteCondProb μ x Bm (ζ τ) a| *
          μ.real (Em τ) := (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun τ _ ↦ by
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    _ ≤ ∑ τ : (D → S), sSup (singleSiteOscSet μ η x a Bk) * μ.real (Em τ) := by
        refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        have h₁ : η' = concatConfig Bk η η' := by
          rw [← concatConfig_congr_left hagree, concatConfig_self]
        rw [h₁, show ζ τ = concatConfig Bk η (ξ τ) from concatConfig_congr_left hagree]
        exact le_csSup (bddAbove_singleSiteOscSet μ η x a Bk) ⟨η', ξ τ, Bm, hsub, rfl⟩
    _ = sSup (singleSiteOscSet μ η x a Bk) * μ.real Ek := by rw [← Finset.mul_sum, hsum_Ek]

/-- Limiting single-site specification kernel `γ_x(a | η)` along root balls `B_n(x)`. -/
noncomputable def quasilocalSingleSiteKernel (hTree : G.IsTree) [MeasurableSpace S]
    (μ : Measure (V → S)) (x : V) (a : S) (η : V → S) : ℝ :=
  limUnder Filter.atTop (fun n ↦ ballSingleSiteCondProb hTree μ x a n η)

/-- Uniform convergence of finite-volume single-site conditional probabilities: for any finite
measure `μ` on `V → S` satisfying `IsQuasilocallyGibbs μ` with nonvanishing cylinder conditioning
events along `hTree.ballFinset x n`, `ballSingleSiteCondProb hTree μ x a n` converges uniformly in
`η : V → S` to `quasilocalSingleSiteKernel hTree μ x a`. -/
theorem tendstoUniformly_ballSingleSiteCondProb [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (hTree : G.IsTree) (μ : Measure (V → S)) [IsFiniteMeasure μ]
    (hGibbs : IsQuasilocallyGibbs μ) (x : V) (a : S)
    (hPos : ∀ (n : ℕ) (ζ : V → S), μ (outsideEvent x (hTree.ballFinset x n) ζ) ≠ 0) :
    TendstoUniformly (ballSingleSiteCondProb hTree μ x a)
      (quasilocalSingleSiteKernel hTree μ x a) Filter.atTop := by
  let F := ballSingleSiteCondProb hTree μ x a
  have hcauchy : ∀ ε > 0, ∃ M : ℕ, ∀ m₁ ≥ M, ∀ m₂ ≥ M, ∀ η' : V → S,
      |F m₁ η' - F m₂ η'| ≤ ε := fun ε hε ↦ by
    have hex : ∀ η : V → S, ∃ N : ℕ,
        sSup (singleSiteOscSet μ η x a (hTree.ballFinset x N)) ≤ ε / 2 := fun η ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
        ((isGoodConfig_iff_singleSite μ η).mp (hGibbs η) x a
          (hTree.ballFinset x) (isExhaustingSeq_ballFinset hTree x)) (ε / 2) (half_pos hε)
      have hdist := (hN N le_rfl).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sSup_singleSiteOscSet_nonneg _ _ _ _ _)] at hdist
      exact ⟨N, hdist⟩
    choose N hN using hex
    let U : (V → S) → Set (V → S) :=
      fun η ↦ ⋂ y ∈ hTree.ballFinset x (N η), (fun η' : V → S ↦ η' y) ⁻¹' {η y}
    obtain ⟨t, ht_cov⟩ := CompactSpace.elim_nhds_subcover U fun η ↦ IsOpen.mem_nhds
      (isOpen_biInter_finset fun y _ ↦ (isOpen_discrete {η y}).preimage (continuous_apply y))
      (by simp [U])
    refine ⟨t.sup N, fun m₁ hm₁ m₂ hm₂ η' ↦ ?_⟩
    obtain ⟨η, hηt, hη'U⟩ := Set.mem_iUnion₂.mp (by rw [ht_cov]; trivial : η' ∈ ⋃ η ∈ t, U η)
    have hagree : ∀ y ∈ hTree.ballFinset x (N η), η' y = η y :=
      fun y hy ↦ Set.mem_iInter₂.mp hη'U y hy
    have hb₁ := abs_ballSingleSiteCondProb_sub_le_sSup hTree μ x a
      ((Finset.le_sup hηt).trans hm₁) hagree (hPos (N η) η')
    have hb₂ := abs_ballSingleSiteCondProb_sub_le_sSup hTree μ x a
      ((Finset.le_sup hηt).trans hm₂) hagree (hPos (N η) η')
    calc |F m₁ η' - F m₂ η'|
        = |(F m₁ η' - F (N η) η') - (F m₂ η' - F (N η) η')| := by ring_nf
      _ ≤ |F m₁ η' - F (N η) η'| + |F m₂ η' - F (N η) η'| := abs_sub _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hb₁.trans (hN η)) (hb₂.trans (hN η))
      _ = ε := add_halves ε
  have hpt : ∀ η : V → S, Filter.Tendsto (fun n ↦ F n η) Filter.atTop
      (nhds (quasilocalSingleSiteKernel hTree μ x a η)) := fun η ↦ by
    have hcs : CauchySeq (fun n ↦ F n η) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := hcauchy (ε / 2) (half_pos hε)
      exact ⟨M, fun m₁ hm₁ m₂ hm₂ ↦ by
        rw [Real.dist_eq]; exact lt_of_le_of_lt (hM m₁ hm₁ m₂ hm₂ η) (half_lt_self hε)⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcs
    rwa [quasilocalSingleSiteKernel, hy.limUnder_eq]
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ eventually_atTop.mpr ?_
  obtain ⟨M, hM⟩ := hcauchy (ε / 2) (half_pos hε)
  refine ⟨M, fun n hn η ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact le_of_tendsto ((hpt η).dist tendsto_const_nhds)
    (eventually_atTop.mpr ⟨M, fun m hm ↦ by rw [Real.dist_eq]; exact hM m hm n hn η⟩)

/-- Continuity (quasilocality) of `quasilocalSingleSiteKernel hTree μ x a` in the product topology
on `V → S` whenever `μ` is quasilocally Gibbs with nonvanishing ball conditioning events. -/
theorem continuous_quasilocalSingleSiteKernel [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (hTree : G.IsTree) (μ : Measure (V → S)) [IsFiniteMeasure μ]
    (hGibbs : IsQuasilocallyGibbs μ) (x : V) (a : S)
    (hPos : ∀ (n : ℕ) (ζ : V → S), μ (outsideEvent x (hTree.ballFinset x n) ζ) ≠ 0) :
    Continuous (quasilocalSingleSiteKernel hTree μ x a) :=
  (tendstoUniformly_ballSingleSiteCondProb hTree μ hGibbs x a hPos).continuous
    (Eventually.of_forall (continuous_ballSingleSiteCondProb hTree μ x a)).frequently

/-- For every `η : V → S`, `a ↦ quasilocalSingleSiteKernel hTree μ x a η` lies in `simplex S`. -/
theorem quasilocalSingleSiteKernel_mem_simplex [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [DiscreteMeasurableSpace S] (hTree : G.IsTree)
    (μ : Measure (V → S)) [IsFiniteMeasure μ] (hGibbs : IsQuasilocallyGibbs μ) (x : V)
    (hPos : ∀ (n : ℕ) (ζ : V → S), μ (outsideEvent x (hTree.ballFinset x n) ζ) ≠ 0) (η : V → S) :
    (fun a : S ↦ quasilocalSingleSiteKernel hTree μ x a η) ∈ simplex S := by
  cases nonempty_fintype S
  have hpt : ∀ a : S, Filter.Tendsto (fun n ↦ ballSingleSiteCondProb hTree μ x a n η)
      Filter.atTop (nhds (quasilocalSingleSiteKernel hTree μ x a η)) :=
    fun a ↦ (tendstoUniformly_ballSingleSiteCondProb hTree μ hGibbs x a hPos).tendsto_at η
  refine mem_simplex_iff.mpr ⟨fun a ↦ ge_of_tendsto (hpt a)
    (Eventually.of_forall fun n ↦ singleSiteCondProb_nonneg μ x _ η a), ?_⟩
  have hsum_n : (fun n : ℕ ↦ ∑ a : S, ballSingleSiteCondProb hTree μ x a n η) = fun _ ↦ 1 := by
    ext n; let ν := ProbabilityTheory.cond μ (outsideEvent x (hTree.ballFinset x n) η)
    have : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure (hPos n η)
    have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset S)) (fun a ↦ {σ : V → S | σ x = a}) :=
      fun a₁ _ a₂ _ hne ↦ Set.disjoint_left.mpr fun σ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have h1 : ν.real Set.univ = ∑ a : S, ν.real {σ | σ x = a} := by
      conv_lhs => rw [show (Set.univ : Set (V → S)) =
        ⋃ a ∈ (Finset.univ : Finset S), {σ | σ x = a} by ext; simp]
      exact measureReal_biUnion_finset hdisj (fun a _ ↦ measurableSet_eval_eq x a)
        (fun _ _ ↦ measure_ne_top ν _)
    simpa [ballSingleSiteCondProb, singleSiteCondProb, ν] using h1.symm
  exact tendsto_nhds_unique (tendsto_finsetSum fun a _ ↦ hpt a) (hsum_n ▸ tendsto_const_nhds)

/-- Specialization of `continuous_quasilocalSingleSiteKernel` to `timeEvolvedTreeMeasure`. -/
theorem continuous_quasilocalSingleSiteKernel_timeEvolved [Fintype S] [Nontrivial S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) {l : S → ℝ} (hl_mem : l ∈ simplex S)
    (hl_fp : homRecursion Q d l = l) (t : ℝ) (ht : 0 ≤ t)
    (hGibbs : IsQuasilocallyGibbs (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht))
    (x : V) (a : S) : Continuous (quasilocalSingleSiteKernel hTree
      (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) x a) := by
  classical
  refine continuous_quasilocalSingleSiteKernel hTree _ hGibbs x a fun n ζ ↦ ?_
  rw [outsideEvent_eq_erase]
  exact timeEvolvedTreeMeasure_cylinder_ne_zero G hTree hReg hQ hl_mem hl_fp t ht _ ζ
end GoodnessAndGibbs

end Papers.arxiv_2608_14802
