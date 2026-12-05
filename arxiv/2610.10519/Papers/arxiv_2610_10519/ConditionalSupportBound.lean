module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Papers.arxiv_2610_10519.DiscreteMemorization

/-!
# Markov-Graph Instantiation on Finite Uniform Sample Ensembles

This module specializes
`Papers.«arxiv-2610.10519».mutualInfoRV_le_sum_condMutualInfoRVReal_of_measurable`
to finite uniform sample ensembles `Ω₀` (`[Fintype Ω₀] [Nonempty Ω₀]`), arbitrary measurable model
spaces `W` (`[MeasurableSpace W] [MeasurableSingletonClass W]`, possibly infinite), arbitrary
measurable internal state spaces `W_mem` (`[MeasurableSpace W_mem]`), deterministic readout learners
`learn : Multiset X → Measure W_mem`, and forget-only unlearning kernels
(`section_examples-disc.tex` lines 11–38) of Radić, Singhal, and Sanyal, *Why Forget-Only
Unlearning Needs Memorization* (`arXiv:2610.10519`).

## Main declarations

* `Papers.«arxiv-2610.10519».IsStatefulRenyiUnlearningAtSize`: stateful
  $(\alpha, \varepsilon)$-Rényi unlearning for
  `(learn : Multiset X → Measure W_mem, unlearn : Multiset X → Kernel W_mem W)`.
* `Papers.«arxiv-2610.10519».trainKernel` and
  `Papers.«arxiv-2610.10519».sampleModelMeasure`: joint probability measure on `Ω₀ × W_mem`
  induced by drawing `ω ~ PMF.uniformFintype Ω₀` and `m ~ learn (sampleOf ω)`.
* `Papers.«arxiv-2610.10519».CollapsedTarget` and
  `Papers.«arxiv-2610.10519».collapseTarget`: canonical finite image of the retraining target
  models across `Ω₀ × Fin K` with an absorbing `.other` element for arbitrary (possibly infinite)
  `W`.
* `Papers.«arxiv-2610.10519».bare_mutualInfo_eq_shannonEntropy` and
  `Papers.«arxiv-2610.10519».bare_mutualInfo_eq_zero_of_const`: bare mutual information formulas
  for deterministic learners (general and constant-output without `[Fintype W]`).
* `Papers.«arxiv-2610.10519».markov_conditional_support_lb_of_uniform_ennreal`,
  `Papers.«arxiv-2610.10519».markov_conditional_support_lb_of_uniform`,
  `Papers.«arxiv-2610.10519».markov_conditional_support_lb_of_uniform_endo`, and
  `Papers.«arxiv-2610.10519».markov_conditional_support_lb_of_uniform_deterministic`:
  conditional-support Fano memorization lower bounds without `[Fintype W]` or `[Fintype W_mem]`.
* `Papers.«arxiv-2610.10519».condEntropyRVReal_uniform_coord_of_factor`: conditional entropy
  $H(X_i \mid H_i) = \log q$ on a uniform product space `Fin m_blocks → Fin q`.
* `Papers.«arxiv-2610.10519».exists_conditionalSupportBound_nonvacuous_witness`: unconditional joint
  non-vacuity witness on infinite `W = ℝ` and `W_mem = ℝ × ℝ`.

## Source correspondence

* `section_examples-disc.tex`:
  - Lines 11–38 (conditional-support Fano refinement, including infinite model spaces):
    `Papers.«arxiv-2610.10519».markov_conditional_support_lb_of_uniform`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_10519

/-! ### 1. Stateful unlearning and `sampleModelMeasure` on `Ω₀ × W_mem` -/

section DiscreteMarkovInstantiation

private lemma measurable_of_fintype_domain {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

/-- **Definition 1 (Stateful Rényi unlearning at dataset size $n$)**: a pair `(learn, unlearn)`
where `learn : Multiset X → Measure W_mem` outputs an internal state in `W_mem` and
`unlearn : Multiset X → Kernel W_mem W` maps `(state, U)` to an output distribution on `W`
satisfies $(\alpha, \varepsilon)$-Rényi unlearning over datasets of size $n$ and deletion requests
of size at most $m$ if for every dataset $S$ with $|S| = n$ and every deletion request $U \le S$
with $|U| \le m$,
$d_\alpha(\mathrm{unlearn}(U) \circ \mathrm{learn}(S),
\mathrm{unlearn}(\emptyset) \circ \mathrm{learn}(S \setminus U)) \le \varepsilon$. -/
def IsStatefulRenyiUnlearningAtSize {X W_mem W : Type*} [MeasurableSpace W_mem] [MeasurableSpace W]
    (n m : ℕ) (α ε : ℝ)
    (learn : Multiset X → Measure W_mem) (unlearn : Multiset X → Kernel W_mem W) : Prop :=
  ∀ S : Multiset X, S.card = n → ∀ U : Multiset X, U ≤ S → U.card ≤ m →
    symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
      ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».IsStatefulRenyiUnlearningAtSize`. -/
theorem isStatefulRenyiUnlearningAtSize_def {X W_mem W : Type*} [MeasurableSpace W_mem]
    [MeasurableSpace W] (n m : ℕ) (α ε : ℝ)
    (learn : Multiset X → Measure W_mem) (unlearn : Multiset X → Kernel W_mem W) :
    IsStatefulRenyiUnlearningAtSize n m α ε learn unlearn =
      (∀ S : Multiset X, S.card = n → ∀ U : Multiset X, U ≤ S → U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
          ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε) := by
  rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2610.10519».IsStatefulRenyiUnlearningAtSize`. -/
@[simp, grind =]
theorem isStatefulRenyiUnlearningAtSize_iff {X W_mem W : Type*} [MeasurableSpace W_mem]
    [MeasurableSpace W] {n m : ℕ} {α ε : ℝ}
    {learn : Multiset X → Measure W_mem} {unlearn : Multiset X → Kernel W_mem W} :
    IsStatefulRenyiUnlearningAtSize n m α ε learn unlearn ↔
      ∀ S : Multiset X, S.card = n → ∀ U : Multiset X, U ≤ S → U.card ≤ m →
        symMaxRenyiDiv α ((unlearn U) ∘ₘ (learn S))
          ((unlearn 0) ∘ₘ (learn (retainedDataset S U))) ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Markov kernel `Ω₀ → Kernel Ω₀ W_mem` evaluating `learn (sampleOf ω)`. -/
@[expose]
noncomputable def trainKernel {X Ω₀ W_mem : Type*}
    [Fintype Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W_mem]
    (sampleOf : Ω₀ → Multiset X) (learn : Multiset X → Measure W_mem) :
    Kernel Ω₀ W_mem :=
  { toFun := fun ω ↦ learn (sampleOf ω)
    measurable' := Measure.measurable_of_measurable_coe _ fun s _ t _ ↦
      ((fun ω ↦ learn (sampleOf ω) s) ⁻¹' t).toFinite.measurableSet }

@[simp]
theorem trainKernel_apply {X Ω₀ W_mem : Type*}
    [Fintype Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W_mem]
    (sampleOf : Ω₀ → Multiset X) (learn : Multiset X → Measure W_mem) (ω : Ω₀) :
    trainKernel sampleOf learn ω = learn (sampleOf ω) := rfl

instance instIsMarkovKernelTrainKernel {X Ω₀ W_mem : Type*}
    [Fintype Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W_mem]
    (sampleOf : Ω₀ → Multiset X) (learn : Multiset X → Measure W_mem)
    [∀ D, IsProbabilityMeasure (learn D)] :
    IsMarkovKernel (trainKernel sampleOf learn) :=
  ⟨fun ω ↦ by simp only [trainKernel_apply]; infer_instance⟩

/-- Joint probability measure on `Ω₀ × W_mem` induced by drawing `ω ~ PMF.uniformFintype Ω₀`
and then sampling internal state `m ~ learn (sampleOf ω)` (no `[Fintype W_mem]` required). -/
noncomputable def sampleModelMeasure {X Ω₀ W_mem : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W_mem]
    (sampleOf : Ω₀ → Multiset X) (learn : Multiset X → Measure W_mem) :
    Measure (Ω₀ × W_mem) :=
  (PMF.uniformFintype Ω₀).toMeasure ⊗ₘ trainKernel sampleOf learn

instance instIsProbabilityMeasureSampleModelMeasure {X Ω₀ W_mem : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W_mem]
    (sampleOf : Ω₀ → Multiset X) (learn : Multiset X → Measure W_mem)
    [∀ D, IsProbabilityMeasure (learn D)] :
    IsProbabilityMeasure (sampleModelMeasure sampleOf learn) := by
  dsimp [sampleModelMeasure]; infer_instance

/-- First-coordinate marginal of `sampleModelMeasure sampleOf learn` is the uniform probability
measure `(PMF.uniformFintype Ω₀).toMeasure`. -/
@[simp]
theorem map_fst_sampleModelMeasure {X Ω₀ W_mem : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W_mem]
    (sampleOf : Ω₀ → Multiset X) (learn : Multiset X → Measure W_mem)
    [∀ D, IsProbabilityMeasure (learn D)] :
    (sampleModelMeasure sampleOf learn).map Prod.fst = (PMF.uniformFintype Ω₀).toMeasure := by
  change ((PMF.uniformFintype Ω₀).toMeasure ⊗ₘ trainKernel sampleOf learn).fst = _
  exact Measure.fst_compProd _ _

/-- For a deterministic learner `f` taking values in a finite type `W`, the bare mutual
information $I(f(S); S)$ under `sampleModelMeasure` equals the Shannon entropy $H(f(S))$ under
`PMF.uniformFintype Ω₀`. -/
theorem bare_mutualInfo_eq_shannonEntropy {X Ω₀ W W_mem : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace W_mem]
    (sampleOf : Ω₀ → Multiset X) (learn : Multiset X → Measure W_mem)
    [∀ D, IsProbabilityMeasure (learn D)] (f : Multiset X → W) :
    (mutualInfoRV (fun p : Ω₀ × W_mem ↦ f (sampleOf p.1)) Prod.fst
        (sampleModelMeasure sampleOf learn)).toReal =
      shannonEntropyRVReal (fun ω : Ω₀ ↦ f (sampleOf ω)) (PMF.uniformFintype Ω₀).toMeasure := by
  let P := sampleModelMeasure sampleOf learn
  let P₀ := (PMF.uniformFintype Ω₀).toMeasure
  have hmap_pair : P.map (fun p : Ω₀ × W_mem ↦ (f (sampleOf p.1), p.1)) =
      P₀.map (fun ω : Ω₀ ↦ (f (sampleOf ω), ω)) := by
    have hcomp : (fun p : Ω₀ × W_mem ↦ (f (sampleOf p.1), p.1)) =
        (fun ω : Ω₀ ↦ (f (sampleOf ω), ω)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_of_fintype_domain _) measurable_fst,
      map_fst_sampleModelMeasure]
  rw [mutualInfoRV_def, hmap_pair, ← mutualInfoRV_def]
  have hf_meas : AEMeasurable (fun ω : Ω₀ ↦ f (sampleOf ω)) P₀ :=
    (measurable_of_fintype_domain _).aemeasurable
  have hid_meas : AEMeasurable (fun ω : Ω₀ ↦ ω) P₀ := measurable_id.aemeasurable
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hf_meas hid_meas]
  have hzero : condEntropyRVReal (fun ω : Ω₀ ↦ f (sampleOf ω)) (fun ω : Ω₀ ↦ ω) P₀ = 0 :=
    condEntropyRVReal_comp_self (g := fun ω ↦ f (sampleOf ω))
      (measurable_of_fintype_domain _) hid_meas
  rw [hzero, sub_zero]

/-- For a deterministic learner `f` that is constant on the ensemble `sampleOf`, the bare mutual
information $I(f(S); S)$ vanishes identically on any measurable space `W` (no `[Fintype W]` or
`[Fintype W_mem]` required). -/
theorem bare_mutualInfo_eq_zero_of_const {X Ω₀ W W_mem : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W] [MeasurableSpace W_mem]
    (sampleOf : Ω₀ → Multiset X) (learn : Multiset X → Measure W_mem)
    [∀ D, IsProbabilityMeasure (learn D)] (f : Multiset X → W)
    {w₀ : W} (hconst : ∀ ω : Ω₀, f (sampleOf ω) = w₀) :
    mutualInfoRV (fun p : Ω₀ × W_mem ↦ f (sampleOf p.1)) Prod.fst
        (sampleModelMeasure sampleOf learn) = 0 ∧
      (mutualInfoRV (fun p : Ω₀ × W_mem ↦ f (sampleOf p.1)) Prod.fst
        (sampleModelMeasure sampleOf learn)).toReal = 0 := by
  let P := sampleModelMeasure sampleOf learn
  have hfun : (fun p : Ω₀ × W_mem ↦ (f (sampleOf p.1), p.1)) = fun p ↦ (w₀, p.1) := by
    funext p; exact Prod.ext (hconst p.1) rfl
  have hprod : P.map (fun p : Ω₀ × W_mem ↦ (w₀, p.1)) =
      (Measure.dirac w₀).prod (P.map Prod.fst) := by
    ext E hE
    rw [Measure.map_apply (measurable_const.prodMk measurable_fst) hE,
      Measure.prod_apply hE, lintegral_dirac' w₀ (measurable_measure_prodMk_left hE),
      Measure.map_apply measurable_fst (measurable_prodMk_left hE)]
    rfl
  have hfst : ((Measure.dirac w₀).prod (P.map Prod.fst)).fst = Measure.dirac w₀ :=
    Measure.fst_prod
  have hsnd : ((Measure.dirac w₀).prod (P.map Prod.fst)).snd = P.map Prod.fst :=
    Measure.snd_prod
  have hzero : mutualInfoRV (fun p : Ω₀ × W_mem ↦ f (sampleOf p.1)) Prod.fst P = 0 := by
    rw [mutualInfoRV_def, hfun, hprod, mutualInfo_def, hfst, hsnd, klDiv_self]
  exact ⟨hzero, by rw [hzero, ENNReal.toReal_zero]⟩

/-! ### 2. Canonical finite collapse of `W` and general conditional-support Fano bound -/

/-- Canonical finite image of target models $\{f(S(\omega) \setminus U_k(\omega)) : k, \omega\}$
augmented with an absorbing `.other` element for arbitrary (possibly infinite) `W`. -/
inductive CollapsedTarget {X Ω₀ W : Type*} {K : ℕ}
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W) :
    Type _
  | val (w : W) (hw : ∃ k : Fin K, ∃ ω : Ω₀, f (retainedDataset (sampleOf ω) (reqOf k ω)) = w)
  | other

instance instMeasurableSpaceCollapsedTarget {X Ω₀ W : Type*} {K : ℕ}
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W) :
    MeasurableSpace (CollapsedTarget sampleOf reqOf f) := ⊤

instance instMeasurableSingletonClassCollapsedTarget {X Ω₀ W : Type*} {K : ℕ}
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W) :
    MeasurableSingletonClass (CollapsedTarget sampleOf reqOf f) :=
  ⟨fun _ ↦ trivial⟩

noncomputable instance instFintypeCollapsedTarget {X Ω₀ W : Type*} {K : ℕ} [Fintype Ω₀]
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W) :
    Fintype (CollapsedTarget sampleOf reqOf f) := by
  have hfin : Finite (CollapsedTarget sampleOf reqOf f) := by
    refine Finite.of_surjective
      (fun o : Option (Fin K × Ω₀) ↦ match o with
        | some (k, ω) => CollapsedTarget.val (f (retainedDataset (sampleOf ω) (reqOf k ω)))
            ⟨k, ω, rfl⟩
        | none => CollapsedTarget.other) ?_
    rintro (⟨w, k, ω, rfl⟩ | _)
    · exact ⟨some (k, ω), rfl⟩
    · exact ⟨none, rfl⟩
  exact Fintype.ofFinite _

/-- Classical decidable equality on `CollapsedTarget` when needed for `Finset` sums. -/
noncomputable def collapseTarget {X Ω₀ W : Type*} {K : ℕ}
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W)
    (w : W) : CollapsedTarget sampleOf reqOf f := by
  classical
  exact if h : ∃ k : Fin K, ∃ ω : Ω₀, f (retainedDataset (sampleOf ω) (reqOf k ω)) = w then
    CollapsedTarget.val w h
  else
    CollapsedTarget.other

/-- Target value inside `CollapsedTarget` for step `i` and ensemble outcome `ω`. -/
noncomputable def collapsedTargetVal {X Ω₀ W : Type*} {K : ℕ}
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W)
    (i : Fin K) (ω : Ω₀) : CollapsedTarget sampleOf reqOf f :=
  CollapsedTarget.val (f (retainedDataset (sampleOf ω) (reqOf i ω))) ⟨i, ω, rfl⟩

@[simp]
theorem collapseTarget_target {X Ω₀ W : Type*} {K : ℕ}
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W)
    (i : Fin K) (ω : Ω₀) :
    collapseTarget sampleOf reqOf f (f (retainedDataset (sampleOf ω) (reqOf i ω))) =
      collapsedTargetVal sampleOf reqOf f i ω := by
  classical
  dsimp [collapseTarget, collapsedTargetVal]
  rw [dite_eq_left_of_eq_true (eq_true ⟨i, ω, rfl⟩)]

theorem collapseTarget_eq_collapsedTargetVal_iff {X Ω₀ W : Type*} {K : ℕ}
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W)
    (i : Fin K) (ω : Ω₀) (w : W) :
    collapseTarget sampleOf reqOf f w = collapsedTargetVal sampleOf reqOf f i ω ↔
      w = f (retainedDataset (sampleOf ω) (reqOf i ω)) := by
  classical
  constructor
  · intro h
    dsimp [collapseTarget, collapsedTargetVal] at h
    split_ifs at h with hex
    cases h; rfl
  · intro h
    subst h
    exact collapseTarget_target sampleOf reqOf f i ω

theorem measurable_collapseTarget {X Ω₀ W : Type*} {K : ℕ} [Finite Ω₀]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W) :
    Measurable (collapseTarget sampleOf reqOf f) := by
  classical
  let _ : Fintype Ω₀ := Fintype.ofFinite Ω₀
  intro s _
  let S_fin : Finset (CollapsedTarget sampleOf reqOf f) := Finset.univ.filter (· ∈ s)
  have hs_eq : s = ⋃ x ∈ S_fin, ({x} : Set (CollapsedTarget sampleOf reqOf f)) := by
    ext x; simp [S_fin]
  rw [hs_eq, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion S_fin.countable_toSet fun x _ ↦ ?_
  cases x with
  | val w hw =>
    have hpre : collapseTarget sampleOf reqOf f ⁻¹' {CollapsedTarget.val w hw} = {w} := by
      ext y
      rcases hw with ⟨k, ω, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact collapseTarget_eq_collapsedTargetVal_iff sampleOf reqOf f k ω y
    rw [hpre]
    exact measurableSet_singleton w
  | other =>
    have hpre : collapseTarget sampleOf reqOf f ⁻¹' {CollapsedTarget.other} =
        (⋃ p : Fin K × Ω₀, {f (retainedDataset (sampleOf p.2) (reqOf p.1 p.2))})ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Prod.exists, collapseTarget]
      split_ifs with hex
      · simp only [false_iff, not_not]
        rcases hex with ⟨k, ω, rfl⟩
        exact ⟨k, ω, rfl⟩
      · simp only [true_iff, not_exists]
        exact fun k ω h ↦ hex ⟨k, ω, h.symm⟩
    rw [hpre]
    exact (MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _).compl

/-- Injectivity of `collapseTarget ∘ embed` whenever every image `embed a` occurs as a
retained-dataset target on the ensemble `(sampleOf, reqOf)`. -/
theorem collapseTarget_comp_injective {X Ω₀ W α : Type*} {K : ℕ}
    (sampleOf : Ω₀ → Multiset X) (reqOf : Fin K → Ω₀ → Multiset X) (f : Multiset X → W)
    {embed : α → W} (hembed : Function.Injective embed)
    (hreal : ∀ a : α, ∃ k : Fin K, ∃ ω : Ω₀,
      f (retainedDataset (sampleOf ω) (reqOf k ω)) = embed a) :
    Function.Injective (fun a ↦ collapseTarget sampleOf reqOf f (embed a)) := by
  intro a₁ a₂ h
  obtain ⟨k₁, ω₁, h₁⟩ := hreal a₁
  obtain ⟨k₂, ω₂, h₂⟩ := hreal a₂
  dsimp only at h
  rw [← h₂, collapseTarget_target] at h
  have heq := (collapseTarget_eq_collapsedTargetVal_iff sampleOf reqOf f k₂ ω₂ (embed a₁)).1 h
  exact hembed (heq.trans h₂)

/-- Canonical finite image of deletion requests `{reqOf k ω : k, ω}` for a finite ensemble
`Ω₀`. -/
inductive CollapsedRequest {X Ω₀ : Type*} {K : ℕ} (reqOf : Fin K → Ω₀ → Multiset X) : Type _
  | val (u : Multiset X) (hu : ∃ k : Fin K, ∃ ω : Ω₀, reqOf k ω = u)

instance instMeasurableSpaceCollapsedRequest {X Ω₀ : Type*} {K : ℕ}
    (reqOf : Fin K → Ω₀ → Multiset X) :
    MeasurableSpace (CollapsedRequest reqOf) := ⊤

instance instMeasurableSingletonClassCollapsedRequest {X Ω₀ : Type*} {K : ℕ}
    (reqOf : Fin K → Ω₀ → Multiset X) :
    MeasurableSingletonClass (CollapsedRequest reqOf) :=
  ⟨fun _ ↦ trivial⟩

noncomputable instance instFintypeCollapsedRequest {X Ω₀ : Type*} {K : ℕ} [Fintype Ω₀]
    (reqOf : Fin K → Ω₀ → Multiset X) :
    Fintype (CollapsedRequest reqOf) := by
  have hfin : Finite (CollapsedRequest reqOf) := by
    refine Finite.of_surjective
      (fun p : Fin K × Ω₀ ↦ CollapsedRequest.val (reqOf p.1 p.2) ⟨p.1, p.2, rfl⟩) ?_
    rintro ⟨u, k, ω, rfl⟩
    exact ⟨(k, ω), rfl⟩
  exact Fintype.ofFinite _

/-- Deletion request value inside `CollapsedRequest` for step `i` and ensemble outcome `ω`. -/
@[expose]
def collapsedRequestVal {X Ω₀ : Type*} {K : ℕ}
    (reqOf : Fin K → Ω₀ → Multiset X) (i : Fin K) (ω : Ω₀) : CollapsedRequest reqOf :=
  CollapsedRequest.val (reqOf i ω) ⟨i, ω, rfl⟩

/-- Subtype projection from `CollapsedRequest reqOf`. -/
@[expose]
def CollapsedRequest.toSubtype {X Ω₀ : Type*} {K : ℕ} {reqOf : Fin K → Ω₀ → Multiset X} :
    CollapsedRequest reqOf → {u : Multiset X // ∃ k : Fin K, ∃ ω : Ω₀, reqOf k ω = u}
  | .val u hu => ⟨u, hu⟩

/-- **Master discrete Markov-graph lower bound (`ENNReal` + finiteness form,
`section_examples-disc.tex` lines 11–38)**:
holds on ANY `[MeasurableSpace W] [MeasurableSingletonClass W]` (possibly infinite) and ANY
`[MeasurableSpace W_mem]` (possibly infinite) without `PMF W_mem` or `[Fintype]` on `W`/`W_mem`. -/
theorem markov_conditional_support_lb_of_uniform_ennreal {X Ω₀ W W_mem : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace W_mem]
    {n m K : ℕ} {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (sampleOf : Ω₀ → Multiset X)
    (hcard : ∀ ω : Ω₀, (sampleOf ω).card = n)
    (f : Multiset X → W)
    (reqOf : Fin K → Ω₀ → Multiset X)
    (hreq_le : ∀ i : Fin K, ∀ ω : Ω₀, reqOf i ω ≤ sampleOf ω)
    (hreq_card : ∀ i : Fin K, ∀ ω : Ω₀, (reqOf i ω).card ≤ m)
    (proj : W_mem → W) (hproj : Measurable proj)
    (learn : Multiset X → Measure W_mem) [∀ D, IsProbabilityMeasure (learn D)]
    (htrain_proj : ∀ D : Multiset X, (learn D).real (proj ⁻¹' {f D}) = 1)
    (unlearn : Multiset X → Kernel W_mem W) [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsStatefulRenyiUnlearningAtSize n m α ε learn unlearn)
    (hη0 : 0 ≤ η)
    (hutil : ∀ m_mem : W_mem, (unlearn 0 m_mem).real {w' : W | w' ≠ proj m_mem} ≤ η)
    (q : Fin K → ℕ) (hq_pos : ∀ i : Fin K, 1 ≤ q i)
    (cand : ∀ i : Fin K,
      ((Fin i.val → W) × (Fin (i.val + 1) → {u : Multiset X // ∃ k ω, reqOf k ω = u})) →
        Fin (q i) → W)
    (hsupp : ∀ (i : Fin K) (ω : Ω₀),
      f (retainedDataset (sampleOf ω) (reqOf i ω)) ∈
        Set.range (cand i
          (fun j : Fin i.val ↦ f (retainedDataset (sampleOf ω)
              (reqOf ⟨j.val, j.isLt.trans i.isLt⟩ ω)),
           fun j : Fin (i.val + 1) ↦ ⟨reqOf ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt
           i.isLt)⟩ ω,
              ⟨_, ω, rfl⟩⟩))) :
    let P := sampleModelMeasure sampleOf learn
    let P₀ := (PMF.uniformFintype Ω₀).toMeasure
    let U_fin := CollapsedRequest reqOf
    let W_tgt₀ : Fin K → Ω₀ → CollapsedTarget sampleOf reqOf f :=
      collapsedTargetVal sampleOf reqOf f
    let U_req₀ : Fin K → Ω₀ → U_fin := collapsedRequestVal reqOf
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    ENNReal.ofReal (∑ i : Fin K,
      (condEntropyRVReal (W_tgt₀ i)
        (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt₀ k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req₀ k ω) i)) P₀ -
        if 2 ≤ q i then fanoPenalty (q i) (clippedRecoveryError (q i) barBeta) else 0)) ≤
      mutualInfoRV Prod.snd Prod.fst P ∧
    mutualInfoRV Prod.snd Prod.fst P ≠ ⊤ := by
  intro P P₀ U_fin W_tgt₀ U_req₀ barBeta
  classical
  have hMI_ne_top : mutualInfoRV Prod.snd Prod.fst P ≠ ⊤ :=
    (toReal_mutualInfoRV_eq_shannonEntropy_sub_integral_and_ne_top
      (P := P) (M := Prod.snd) (Y_rv := Prod.fst)
      measurable_snd.aemeasurable measurable_fst.aemeasurable).1
  refine ⟨?_, hMI_ne_top⟩
  by_cases hK0 : K = 0
  · subst hK0; simp
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
  let W_fin := CollapsedTarget sampleOf reqOf f
  let collapse : W → W_fin := collapseTarget sampleOf reqOf f
  have hcollapse_meas : Measurable collapse := measurable_collapseTarget sampleOf reqOf f
  let unlearn_fin : Multiset X → Kernel W_mem W_fin := fun U ↦ (unlearn U).map collapse
  have hunlearn_fin_markov : ∀ U, IsMarkovKernel (unlearn_fin U) := fun U ↦
    Kernel.IsMarkovKernel.map (unlearn U) hcollapse_meas
  let pmfWbar : Ω₀ → W_mem → PMF (Fin K → W_fin) := fun ω m ↦
    PMF.ofFintype
      (fun wbar : Fin K → W_fin ↦ ∏ k : Fin K, unlearn_fin (reqOf k ω) m {wbar k})
      (by
        rw [← Fintype.prod_sum (fun (k : Fin K) (x : W_fin) ↦ unlearn_fin (reqOf k ω) m {x})]
        refine Finset.prod_eq_one fun k _ ↦ ?_
        have huniv : (Set.univ : Set W_fin) = ((Finset.univ : Finset W_fin) : Set W_fin) := by simp
        have h1 : (unlearn_fin (reqOf k ω) m) Set.univ = 1 := measure_univ
        rw [huniv, ← sum_measure_singleton] at h1
        exact h1)
  let κ_Wbar : Kernel (Ω₀ × W_mem) (Fin K → W_fin) :=
    { toFun := fun p ↦ (pmfWbar p.1 p.2).toMeasure
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun E _ ↦ ?_
        have hsum_eq : (fun p : Ω₀ × W_mem ↦ (pmfWbar p.1 p.2).toMeasure E) =
            fun p : Ω₀ × W_mem ↦ ∑ wbar : Fin K → W_fin,
              if wbar ∈ E then ∏ k : Fin K, unlearn_fin (reqOf k p.1) p.2 {wbar k} else 0 := by
          funext p
          rw [(pmfWbar p.1 p.2).toMeasure_apply (Set.toFinite E).measurableSet, tsum_fintype]
          refine Finset.sum_congr rfl fun wbar _ ↦ ?_
          by_cases hw : wbar ∈ E
          · simp [hw, pmfWbar]
          · simp [hw]
        rw [hsum_eq]
        refine Finset.measurable_sum Finset.univ fun wbar _ ↦ ?_
        by_cases hw : wbar ∈ E
        · simp_rw [ite_eq_left hw]
          have hprod_meas : ∀ (s : Finset (Fin K)),
              Measurable fun p : Ω₀ × W_mem ↦
                ∏ k ∈ s, unlearn_fin (reqOf k p.1) p.2 {wbar k} := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [measurable_const]
            | @insert k s hks ih =>
              simp_rw [Finset.prod_insert hks]
              have hk_meas : Measurable fun p : Ω₀ × W_mem ↦
                  unlearn_fin (reqOf k p.1) p.2 {wbar k} := by
                have hω_eq : (fun p : Ω₀ × W_mem ↦ unlearn_fin (reqOf k p.1) p.2 {wbar k}) =
                    fun p : Ω₀ × W_mem ↦ ∑ ω : Ω₀,
                      if p.1 = ω then unlearn_fin (reqOf k ω) p.2 {wbar k} else 0 := by
                  funext p
                  rw [Finset.sum_eq_single p.1 (fun ω _ hne ↦ ite_eq_right (Ne.symm hne))
                    (by simp)]
                  simp
                rw [hω_eq]
                refine Finset.measurable_sum Finset.univ fun ω _ ↦ ?_
                exact Measurable.ite ((measurableSet_singleton ω).preimage measurable_fst)
                  (((unlearn_fin (reqOf k ω)).measurable_coe (measurableSet_singleton _)).comp
                    measurable_snd)
                  measurable_const
              exact hk_meas.mul ih
          exact hprod_meas Finset.univ
        · simp_rw [ite_eq_right hw]
          exact measurable_const }
  have hκW_markov : IsMarkovKernel κ_Wbar := ⟨fun p ↦ by dsimp [κ_Wbar]; infer_instance⟩
  let P_full : Measure ((Ω₀ × W_mem) × (Fin K → W_fin)) := P ⊗ₘ κ_Wbar
  have hPfull_prob : IsProbabilityMeasure P_full := inferInstance
  have hPfull_fst : P_full.map Prod.fst = P := Measure.fst_compProd P κ_Wbar
  let S : (Ω₀ × W_mem) × (Fin K → W_fin) → Ω₀ := fun z ↦ z.1.1
  let M : (Ω₀ × W_mem) × (Fin K → W_fin) → W_mem := fun z ↦ z.1.2
  let W_tgt : Fin K → (Ω₀ × W_mem) × (Fin K → W_fin) → W_fin := fun i z ↦ W_tgt₀ i z.1.1
  let U_req : Fin K → (Ω₀ × W_mem) × (Fin K → W_fin) → U_fin := fun i z ↦ U_req₀ i z.1.1
  let W_bar : Fin K → (Ω₀ × W_mem) × (Fin K → W_fin) → W_fin := fun i z ↦ z.2 i
  have hS_meas : Measurable S := measurable_fst.comp measurable_fst
  have hM_meas : Measurable M := measurable_snd.comp measurable_fst
  have hW_meas : ∀ k, Measurable (W_tgt k) := fun k ↦
    (measurable_of_fintype_domain (W_tgt₀ k)).comp hS_meas
  have hU_meas : ∀ k, Measurable (U_req k) := fun k ↦
    (measurable_of_fintype_domain (U_req₀ k)).comp hS_meas
  have hWbar_meas : ∀ k, Measurable (W_bar k) := fun k ↦
    (measurable_pi_apply k).comp measurable_snd
  have hMI_eq : mutualInfoRV M S P_full = mutualInfoRV Prod.snd Prod.fst P := by
    have hcomp : (fun z : (Ω₀ × W_mem) × (Fin K → W_fin) ↦ (M z, S z)) =
        (fun p : Ω₀ × W_mem ↦ (p.2, p.1)) ∘ Prod.fst := rfl
    rw [mutualInfoRV_def, mutualInfoRV_def, hcomp,
      ← Measure.map_map (measurable_snd.prodMk measurable_fst) measurable_fst, hPfull_fst]
  let g_WU : Ω₀ → (Fin K → W_fin) × (Fin K → U_fin) :=
    fun ω ↦ (fun k ↦ W_tgt₀ k ω, fun k ↦ U_req₀ k ω)
  let κ_WU : Kernel Ω₀ ((Fin K → W_fin) × (Fin K → U_fin)) :=
    Kernel.deterministic g_WU (measurable_of_fintype_domain g_WU)
  have hjoint_MS : P_full.map (fun z ↦ (M z, (fun k ↦ W_tgt k z, fun k ↦ U_req k z))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P_full.map (fun z ↦ (M z, S z))) := by
    ext E hE
    have hmeas_lhs : Measurable fun z ↦ (M z, (fun k ↦ W_tgt k z, fun k ↦ U_req k z)) :=
      hM_meas.prodMk ((measurable_pi_iff.2 hW_meas).prodMk (measurable_pi_iff.2 hU_meas))
    rw [Measure.map_apply hmeas_lhs hE,
      Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hE) (hM_meas.prodMk hS_meas),
      ← lintegral_indicator_one (hE.preimage hmeas_lhs)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.parallelComp_apply, Kernel.id_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_dirac' measurable_prodMk_left, Measure.dirac_apply' _ hE, Set.indicator_apply,
      Set.indicator_apply]
    rfl
  have hmarg_WU : P_full.map (fun z ↦ (fun k ↦ W_tgt k z, fun k ↦ U_req k z)) =
      κ_WU ∘ₘ (P_full.map S) := by
    ext E hE
    have hmeas_lhs : Measurable fun z ↦ (fun k ↦ W_tgt k z, fun k ↦ U_req k z) :=
      (measurable_pi_iff.2 hW_meas).prodMk (measurable_pi_iff.2 hU_meas)
    rw [Measure.map_apply hmeas_lhs hE,
      Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hE) hS_meas,
      ← lintegral_indicator_one (hE.preimage hmeas_lhs)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ hE, Set.indicator_apply,
      Set.indicator_apply]
    rfl
  have hsum_step : ∀ (ω : Ω₀) (m_mem : W_mem) (i : Fin K) (wb : W_fin),
      (pmfWbar ω m_mem).toMeasure {wbar | wbar i = wb} =
        unlearn_fin (reqOf i ω) m_mem {wb} := by
    intro ω m_mem i wb
    rw [(pmfWbar ω m_mem).toMeasure_apply (Set.toFinite _).measurableSet, tsum_fintype]
    have hsum_eq : ∑ wbar : Fin K → W_fin,
        ({wbar : Fin K → W_fin | wbar i = wb}).indicator (pmfWbar ω m_mem) wbar =
        ∑ wbar : Fin K → W_fin, ∏ k : Fin K,
          if k = i then (if wbar k = wb then unlearn_fin (reqOf k ω) m_mem {wb} else 0)
          else unlearn_fin (reqOf k ω) m_mem {wbar k} := by
      refine Finset.sum_congr rfl fun wbar _ ↦ ?_
      by_cases hw : wbar i = wb
      · have hmem : wbar ∈ {wbar : Fin K → W_fin | wbar i = wb} := hw
        simp only [Set.indicator_of_mem hmem]
        dsimp [pmfWbar]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; simp [hw]
        · simp [hki]
      · have hnmem : wbar ∉ {wbar : Fin K → W_fin | wbar i = wb} := hw
        simp only [Set.indicator_of_notMem hnmem]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hw])).symm
    rw [hsum_eq, ← Fintype.prod_sum (fun (k : Fin K) (x : W_fin) ↦
      if k = i then (if x = wb then unlearn_fin (reqOf k ω) m_mem {wb} else 0)
      else unlearn_fin (reqOf k ω) m_mem {x}), Finset.prod_eq_single i]
    · simp
    · intro k _ hki
      simp only [hki, ↓reduceIte]
      have huniv : (Set.univ : Set W_fin) = ((Finset.univ : Finset W_fin) : Set W_fin) := by simp
      have h1 : (unlearn_fin (reqOf k ω) m_mem) Set.univ = 1 := measure_univ
      rw [huniv, ← sum_measure_singleton] at h1
      exact h1
    · simp
  have hpmf_marginal := hsum_step
  have hindep_step : ∀ i : Fin K, ∃ q_bar :
      W_fin → ((Fin i.val → W_fin) × (Fin (i.val + 1) → U_fin)) → W_mem → ℝ,
      (∀ w h m_mem, 0 ≤ q_bar w h m_mem) ∧ (∀ h m_mem, ∑ w : W_fin, q_bar w h m_mem = 1) ∧
      (∀ w h, Measurable (q_bar w h)) ∧
      (∀ wt wb h, P_full.real {z | W_tgt (Equiv.refl (Fin K) i) z = wt ∧
          W_bar (Equiv.refl (Fin K) i) z = wb ∧
          (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt k z) i,
            inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req k z) i) = h} =
        ∫ m_mem, (((P_full.restrict {z | W_tgt (Equiv.refl (Fin K) i) z = wt ∧
          (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt k z) i,
            inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req k z) i) = h}).map M).rnDeriv
          (P_full.map M) m_mem).toReal * q_bar wb h m_mem ∂(P_full.map M)) := by
    intro i
    let q_bar : W_fin → ((Fin i.val → W_fin) × (Fin (i.val + 1) → U_fin)) → W_mem → ℝ :=
      fun wb h m_mem ↦ (unlearn_fin (h.2 (Fin.last i.val)).toSubtype.1 m_mem).real {wb}
    refine ⟨q_bar, fun _ _ _ ↦ measureReal_nonneg, fun h m_mem ↦ ?_, fun wb h ↦ ?_,
      fun wt wb h ↦ ?_⟩
    · have huniv : (Set.univ : Set W_fin) = ((Finset.univ : Finset W_fin) : Set W_fin) := by simp
      have h1 : ((unlearn_fin (h.2 (Fin.last i.val)).toSubtype.1 m_mem) Set.univ).toReal = 1 := by
        simp
      rw [huniv, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at h1
      exact h1
    · exact ((unlearn_fin (h.2 (Fin.last i.val)).toSubtype.1).measurable_coe
        (measurableSet_singleton wb)).ennreal_toReal
    · simp only [Equiv.refl_apply]
      let A₀ : Set Ω₀ := {ω : Ω₀ | W_tgt₀ i ω = wt ∧
        (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt₀ k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req₀ k ω) i) = h}
      let A : Set ((Ω₀ × W_mem) × (Fin K → W_fin)) :=
        {z | W_tgt i z = wt ∧
          (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt k z) i,
            inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req k z) i) = h}
      have hA_eq : A = Prod.fst ⁻¹' (A₀ ×ˢ Set.univ) := by ext z; simp [A, A₀, W_tgt, U_req]
      let μ_M := P_full.map M
      let ν := (P_full.restrict A).map M
      have hν_le : ν ≤ μ_M := Measure.map_mono Measure.restrict_le_self hM_meas
      have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le μ_M hν_le
      have hν_eq : ν = (P.restrict (A₀ ×ˢ Set.univ)).map Prod.snd := by
        dsimp [ν]
        rw [hA_eq, show M = Prod.snd ∘ Prod.fst from rfl,
          ← Measure.map_map measurable_snd measurable_fst,
          ← Measure.restrict_map measurable_fst (A₀.toFinite.measurableSet.prod MeasurableSet.univ),
          hPfull_fst]
      have hint_rn : ∫ m_mem, (ν.rnDeriv μ_M m_mem).toReal * q_bar wb h m_mem ∂μ_M =
          ∫ m_mem, q_bar wb h m_mem ∂ν := by
        simpa [smul_eq_mul] using
          MeasureTheory.integral_rnDeriv_smul hν_le.absolutelyContinuous (f := q_bar wb h)
      have hint_map : ∫ m_mem, q_bar wb h m_mem ∂ν =
          ∫ p in (A₀ ×ˢ Set.univ), q_bar wb h p.2 ∂P := by
        have hq_aesm : AEStronglyMeasurable (q_bar wb h)
            ((P.restrict (A₀ ×ˢ Set.univ)).map Prod.snd) :=
          ((unlearn_fin (h.2 (Fin.last i.val)).toSubtype.1).measurable_coe
            (measurableSet_singleton wb)).ennreal_toReal.aestronglyMeasurable
        rw [hν_eq, MeasureTheory.integral_map measurable_snd.aemeasurable hq_aesm]
      have hq_nn : ∀ p : Ω₀ × W_mem, 0 ≤ q_bar wb h p.2 := fun _ ↦ measureReal_nonneg
      have hq_int : Integrable (fun p : Ω₀ × W_mem ↦ q_bar wb h p.2) (P.restrict (A₀ ×ˢ Set.univ))
        := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((((unlearn_fin _).measurable_coe (measurableSet_singleton _)).ennreal_toReal.comp
            measurable_snd).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (hq_nn p)]
        have h1 := measureReal_mono (μ := unlearn_fin (h.2 (Fin.last i.val)).toSubtype.1 p.2)
          (Set.subset_univ {wb})
        rwa [probReal_univ] at h1
      have hofReal_rhs : ENNReal.ofReal (∫ m_mem,
        (ν.rnDeriv μ_M m_mem).toReal * q_bar wb h m_mem ∂μ_M) =
          ∫⁻ p in (A₀ ×ˢ Set.univ), ENNReal.ofReal (q_bar wb h p.2) ∂P := by
        rw [hint_rn, hint_map, ← ofReal_integral_eq_lintegral_ofReal hq_int
          (Filter.Eventually.of_forall fun p ↦ hq_nn p)]
      have hreq_eq : ∀ ω ∈ A₀, reqOf i ω = (h.2 (Fin.last i.val)).toSubtype.1 := fun ω hω ↦ by
        simpa [U_req₀, collapsedRequestVal, CollapsedRequest.toSubtype, Fin.last] using
          congrArg (fun x ↦ (x.2 (Fin.last i.val)).toSubtype.1) hω.2
      have hofReal_lhs :
          ENNReal.ofReal (P_full.real {z | W_tgt i z = wt ∧ W_bar i z = wb ∧
            (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt k z) i,
              inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req k z) i) = h}) =
          ∫⁻ p in (A₀ ×ˢ Set.univ), ENNReal.ofReal (q_bar wb h p.2) ∂P := by
        have hset_eq : {z : (Ω₀ × W_mem) × (Fin K → W_fin) | W_tgt i z = wt ∧ W_bar i z = wb ∧
            (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt k z) i,
              inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req k z) i) = h} =
            {z | z.1 ∈ A₀ ×ˢ Set.univ ∧ z.2 i = wb} := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, A₀,
            W_tgt, W_bar, U_req]; tauto
        have hset_meas : MeasurableSet {z : (Ω₀ × W_mem) × (Fin K → W_fin) |
            z.1 ∈ A₀ ×ˢ Set.univ ∧ z.2 i = wb} := by
          change MeasurableSet (Prod.fst ⁻¹' (A₀ ×ˢ Set.univ) ∩
            Prod.snd ⁻¹' ((fun x : Fin K → W_fin ↦ x i) ⁻¹' {wb}))
          exact ((A₀.toFinite.measurableSet.prod MeasurableSet.univ).preimage measurable_fst).inter
            (((measurableSet_singleton wb).preimage (measurable_pi_apply i)).preimage
              measurable_snd)
        rw [hset_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        dsimp [P_full]
        rw [Measure.compProd_apply hset_meas,
          ← lintegral_indicator (A₀.toFinite.measurableSet.prod MeasurableSet.univ)]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ A₀ ×ˢ Set.univ
        · rw [Set.indicator_of_mem hp]
          simp only [Set.mem_prod, Set.mem_univ, and_true] at hp
          have hpre_eq : Prod.mk p ⁻¹' {z : (Ω₀ × W_mem) × (Fin K → W_fin) |
              z.1 ∈ A₀ ×ˢ Set.univ ∧ z.2 i = wb} = {wbar : Fin K → W_fin | wbar i = wb} := by
            ext wbar; simp [hp]
          rw [hpre_eq]
          change (pmfWbar p.1 p.2).toMeasure {wbar | wbar i = wb} =
            ENNReal.ofReal (q_bar wb h p.2)
          rw [hpmf_marginal p.1 p.2 i wb]
          dsimp [q_bar]
          rw [hreq_eq p.1 hp, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        · rw [Set.indicator_of_notMem hp]
          simp only [Set.mem_prod, Set.mem_univ, and_true] at hp
          have hpre_eq : Prod.mk p ⁻¹' {z : (Ω₀ × W_mem) × (Fin K → W_fin) |
              z.1 ∈ A₀ ×ˢ Set.univ ∧ z.2 i = wb} = ∅ := by
            ext wbar; simp [hp]
          rw [hpre_eq, measure_empty]
      exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg
        (integral_nonneg fun m_mem ↦ mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)).1
        (hofReal_lhs.trans hofReal_rhs.symm)
  have herr : ∀ i : Fin K, P_full.real {z | W_bar (Equiv.refl (Fin K) i) z ≠
      W_tgt (Equiv.refl (Fin K) i) z} ≤ barBeta := by
    intro i
    simp only [Equiv.refl_apply]
    have hset_meas : MeasurableSet {z : (Ω₀ × W_mem) × (Fin K → W_fin) |
        W_bar i z ≠ W_tgt i z} :=
      (measurableSet_eq_fun (hWbar_meas i) (hW_meas i)).compl
    have hbind_eq : P_full {z | W_bar i z ≠ W_tgt i z} =
        ∫⁻ ω : Ω₀, ((unlearn (reqOf i ω)) ∘ₘ (learn (sampleOf ω)))
          {w' : W | w' ≠ f (retainedDataset (sampleOf ω) (reqOf i ω))} ∂P₀ := by
      dsimp [P_full]
      rw [Measure.compProd_apply hset_meas]
      have hinner : (fun p : Ω₀ × W_mem ↦
          κ_Wbar p (Prod.mk p ⁻¹' {z : (Ω₀ × W_mem) × (Fin K → W_fin) | W_bar i z ≠ W_tgt i z})) =
          fun p : Ω₀ × W_mem ↦ unlearn (reqOf i p.1) p.2
            {w' : W | w' ≠ f (retainedDataset (sampleOf p.1) (reqOf i p.1))} := by
        funext p
        have hpre : Prod.mk p ⁻¹' {z : (Ω₀ × W_mem) × (Fin K → W_fin) | W_bar i z ≠ W_tgt i z} =
            {wbar : Fin K → W_fin | wbar i ≠ W_tgt₀ i p.1} := rfl
        rw [hpre]
        change (pmfWbar p.1 p.2).toMeasure {wbar | wbar i ≠ W_tgt₀ i p.1} = _
        have hsum_compl : (pmfWbar p.1 p.2).toMeasure {wbar | wbar i ≠ W_tgt₀ i p.1} =
            1 - (pmfWbar p.1 p.2).toMeasure {wbar | wbar i = W_tgt₀ i p.1} := by
          rw [show {wbar : Fin K → W_fin | wbar i ≠ W_tgt₀ i p.1} =
              ({wbar : Fin K → W_fin | wbar i = W_tgt₀ i p.1})ᶜ from rfl,
            measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ]
        have hsum_unlearn : (unlearn_fin (reqOf i p.1) p.2) {wb : W_fin | wb ≠ W_tgt₀ i p.1} =
            1 - (unlearn_fin (reqOf i p.1) p.2) {W_tgt₀ i p.1} := by
          rw [show {wb : W_fin | wb ≠ W_tgt₀ i p.1} = ({W_tgt₀ i p.1})ᶜ from rfl,
            measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ]
        rw [hsum_compl, hpmf_marginal p.1 p.2 i (W_tgt₀ i p.1), ← hsum_unlearn]
        dsimp [unlearn_fin]
        rw [Kernel.map_apply _ hcollapse_meas,
          Measure.map_apply hcollapse_meas (Set.toFinite _).measurableSet]
        congr 1; ext w'
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, W_tgt₀, collapse]
        exact not_congr (collapseTarget_eq_collapsedTargetVal_iff sampleOf reqOf f i p.1 w')
      rw [hinner]
      have hmeas_fn : Measurable fun p : Ω₀ × W_mem ↦ unlearn (reqOf i p.1) p.2
          {w' : W | w' ≠ f (retainedDataset (sampleOf p.1) (reqOf i p.1))} := by
        have hω_eq : (fun p : Ω₀ × W_mem ↦ unlearn (reqOf i p.1) p.2
            {w' : W | w' ≠ f (retainedDataset (sampleOf p.1) (reqOf i p.1))}) =
            fun p : Ω₀ × W_mem ↦ ∑ ω : Ω₀, if p.1 = ω then
              unlearn (reqOf i ω) p.2 {w' : W | w' ≠ f (retainedDataset (sampleOf ω) (reqOf i ω))}
            else 0 := by
          funext p
          rw [Finset.sum_eq_single p.1 (fun ω _ hne ↦ ite_eq_right (Ne.symm hne)) (by simp)]; simp
        rw [hω_eq]
        refine Finset.measurable_sum Finset.univ fun ω _ ↦ ?_
        exact Measurable.ite ((measurableSet_singleton ω).preimage measurable_fst)
          (((unlearn (reqOf i ω)).measurable_coe
            (measurableSet_singleton _).compl).comp measurable_snd) measurable_const
      dsimp [P, sampleModelMeasure]
      rw [Measure.lintegral_compProd hmeas_fn]
      refine lintegral_congr fun ω ↦ ?_
      dsimp only
      rw [trainKernel_apply]
      exact (Measure.bind_apply (measurableSet_singleton _).compl
        (unlearn (reqOf i ω)).aemeasurable).symm
    have hω_bound : ∀ ω : Ω₀,
        ((unlearn (reqOf i ω)) ∘ₘ (learn (sampleOf ω))).real
          {w' : W | w' ≠ f (retainedDataset (sampleOf ω) (reqOf i ω))} ≤ barBeta := by
      intro ω
      let s := sampleOf ω; let u := reqOf i ω; let D_ret := retainedDataset s u
      let wstar := f D_ret; let P_u := (unlearn u) ∘ₘ (learn s); let Q_0 :=
        (unlearn 0) ∘ₘ (learn D_ret)
      have hset_meas : MeasurableSet {w' : W | w' ≠ wstar} := (measurableSet_singleton wstar).compl
      have hQ0_le : Q_0.real {w' : W | w' ≠ wstar} ≤ η := by
        have hproj_ae : ∀ᵐ m_mem ∂(learn D_ret), proj m_mem = wstar := by
          have hreal0 : (learn D_ret).real ((proj ⁻¹' {wstar})ᶜ) = 0 := by
            rw [measureReal_compl ((measurableSet_singleton wstar).preimage hproj), probReal_univ,
              htrain_proj D_ret, sub_self]
          have h0 : (learn D_ret) ((proj ⁻¹' {wstar})ᶜ) = 0 := by
            rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
            exact hreal0.resolve_right (measure_ne_top _ _)
          rw [ae_iff]; convert h0 using 2; ext m_mem; simp
        have hle_lint : Q_0 {w' : W | w' ≠ wstar} ≤ ENNReal.ofReal η := by
          rw [Measure.bind_apply hset_meas (unlearn 0).aemeasurable]
          calc
            ∫⁻ m_mem, unlearn 0 m_mem {w' : W | w' ≠ wstar} ∂(learn D_ret)
              ≤ ∫⁻ _m_mem, ENNReal.ofReal η ∂(learn D_ret) := by
                refine lintegral_mono_ae (hproj_ae.mono fun m_mem hm ↦ ?_)
                rw [← hm, ← ENNReal.ofReal_toReal (measure_ne_top (unlearn 0 m_mem) _)]
                exact ENNReal.ofReal_le_ofReal (hutil m_mem)
            _ = ENNReal.ofReal η := by rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.toReal_le_of_le_ofReal hη0 hle_lint
      refine le_min ?_ ?_
      · have h1 := measureReal_mono (μ := P_u) (Set.subset_univ {w' : W | w' ≠ wstar})
        rwa [probReal_univ] at h1
      · let γ := (α - 1) / α
        have hdiv : renyiDiv (ENNReal.ofReal α) P_u Q_0 ≤ ENNReal.ofReal ε :=
          (symMaxRenyiDiv_le_iff.1 (hru s (hcard ω) u (hreq_le i ω) (hreq_card i ω))).1
        exact (measureReal_le_exp_mul_rpow_of_renyiDiv_le hα hε hdiv hset_meas).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hQ0_le
            (div_pos (by linarith) (by linarith)).le) (Real.exp_pos _).le)
    have hbar_nn : 0 ≤ barBeta :=
      le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hη0 _))
    have hfull_le : P_full {z | W_bar i z ≠ W_tgt i z} ≤ ENNReal.ofReal barBeta := by
      rw [hbind_eq]
      calc
        ∫⁻ ω : Ω₀, ((unlearn (reqOf i ω)) ∘ₘ (learn (sampleOf ω)))
            {w' : W | w' ≠ f (retainedDataset (sampleOf ω) (reqOf i ω))} ∂P₀
          ≤ ∫⁻ _ω : Ω₀, ENNReal.ofReal barBeta ∂P₀ := lintegral_mono fun ω ↦ by
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal (hω_bound ω)
        _ = ENNReal.ofReal barBeta := by rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal hbar_nn hfull_le
  have hprop41 := mutualInfoRV_le_sum_condMutualInfoRVReal_of_measurable
    (P := P_full) hS_meas.aemeasurable hM_meas.aemeasurable
    (fun k ↦ (hW_meas k).aemeasurable) (fun k ↦ (hU_meas k).aemeasurable)
    (fun k ↦ (hWbar_meas k).aemeasurable) κ_WU hjoint_MS hmarg_WU (Equiv.refl (Fin K)) hindep_step
  rw [hMI_eq] at hprop41
  have hbar1 : barBeta ≤ 1 := min_le_left _ _
  have hstep : ∀ i : Fin K,
      (condEntropyRVReal (W_tgt₀ i)
        (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt₀ k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req₀ k ω) i)) P₀ -
        if 2 ≤ q i then fanoPenalty (q i) (clippedRecoveryError (q i) barBeta) else 0) ≤
      condMutualInfoRVReal (W_tgt i) (W_bar i)
        (fun z ↦ (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt k z) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req k z) i)) P_full := by
    intro i
    let H_i : (Ω₀ × W_mem) × (Fin K → W_fin) → (Fin i.val → W_fin) × (Fin (i.val + 1) → U_fin) :=
      fun z ↦ (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt k z) i,
        inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req k z) i)
    have hH_i : AEMeasurable H_i P_full :=
      (AEMeasurable.of_eval fun j : Fin i.val ↦ (hW_meas _).aemeasurable).prodMk
        (AEMeasurable.of_eval fun j : Fin (i.val + 1) ↦ (hU_meas _).aemeasurable)
    have hpush :
        condEntropyRVReal (W_tgt i) H_i P_full =
          condEntropyRVReal (W_tgt₀ i)
            (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt₀ k ω) i,
              inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req₀ k ω) i)) P₀ := by
      rw [condEntropyRVReal_def, condEntropyRVReal_def]
      have hmap : P_full.map (fun z ↦ (W_tgt i z, H_i z)) =
          P₀.map (fun ω ↦ (W_tgt₀ i ω,
            (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt₀ k ω) i,
              inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req₀ k ω) i))) := by
        have hcomp : (fun z : (Ω₀ × W_mem) × (Fin K → W_fin) ↦ (W_tgt i z, H_i z)) =
            (fun ω ↦ (W_tgt₀ i ω,
              (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt₀ k ω) i,
                inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req₀ k ω) i))) ∘ S := rfl
        have hS_map : P_full.map S = P₀ := by
          rw [show S = Prod.fst ∘ Prod.fst from rfl,
            ← Measure.map_map measurable_fst measurable_fst, hPfull_fst, map_fst_sampleModelMeasure]
        rw [hcomp, ← Measure.map_map (measurable_of_fintype_domain _) hS_meas, hS_map]
      rw [hmap]
    rw [← hpush]
    let w₀ : W := f (retainedDataset (sampleOf (Classical.arbitrary Ω₀))
      (reqOf ⟨0, hK_pos⟩ (Classical.arbitrary Ω₀)))
    let liftW : W_fin → W := fun x ↦ match x with | CollapsedTarget.val w _ => w | .other => w₀
    let cand_fin : ((Fin i.val → W_fin) × (Fin (i.val + 1) → U_fin)) → Fin (q i) → W_fin :=
      fun h_fin c ↦ collapse (cand i (fun j ↦ liftW (h_fin.1 j), fun j ↦ (h_fin.2 j).toSubtype) c)
    have hsupp_fin : ∀ z, W_tgt i z ∈ Set.range (cand_fin (H_i z)) := by
      intro z
      obtain ⟨c, hc⟩ := hsupp i (S z)
      refine ⟨c, ?_⟩
      have harg_eq :
          (fun j : Fin i.val ↦ liftW (strictPrefixTuple (Equiv.refl (Fin K))
            (fun k ↦ collapsedTargetVal sampleOf reqOf f k (S z)) i j)) =
          fun j : Fin i.val ↦ f (retainedDataset (sampleOf (S z))
            (reqOf ⟨j.val, j.isLt.trans i.isLt⟩ (S z))) := by
        funext j
        simp [strictPrefixTuple_apply, collapsedTargetVal, liftW]
      have harg_req :
          (fun j : Fin (i.val + 1) ↦ (inclusivePrefixTuple (Equiv.refl (Fin K))
            (fun k ↦ collapsedRequestVal reqOf k (S z)) i j).toSubtype) =
          fun j : Fin (i.val + 1) ↦ ⟨reqOf ⟨j.val, Nat.lt_of_lt_of_le j.isLt
            (Nat.succ_le_of_lt i.isLt)⟩ (S z), ⟨_, S z, rfl⟩⟩ := by
        funext j
        simp [inclusivePrefixTuple_apply, collapsedRequestVal, CollapsedRequest.toSubtype]
      change collapse (cand i
        (fun j ↦ liftW (strictPrefixTuple (Equiv.refl (Fin K))
          (fun k ↦ collapsedTargetVal sampleOf reqOf f k (S z)) i j),
         fun j ↦ (inclusivePrefixTuple (Equiv.refl (Fin K))
          (fun k ↦ collapsedRequestVal reqOf k (S z)) i j).toSubtype) c) =
        collapsedTargetVal sampleOf reqOf f i (S z)
      rw [harg_eq, harg_req, hc]
      dsimp only [collapse]
      exact collapseTarget_target sampleOf reqOf f i (S z)
    let idx : ((Ω₀ × W_mem) × (Fin K → W_fin)) → Fin (q i) := fun z ↦
      if h : W_tgt i z ∈ Set.range (cand_fin (H_i z)) then Classical.choose h else ⟨0, hq_pos i⟩
    have hidx : AEMeasurable idx P_full := by
      have hcomp : idx = (fun p : W_fin × ((Fin i.val → W_fin) × (Fin (i.val + 1) → U_fin)) ↦
          if h : p.1 ∈ Set.range (cand_fin p.2) then Classical.choose h else ⟨0, hq_pos i⟩) ∘
          fun z ↦ (W_tgt i z, H_i z) := rfl
      rw [hcomp]
      exact (measurable_of_fintype_domain _).comp_aemeasurable
        ((hW_meas i).aemeasurable.prodMk hH_i)
    have heq_H : condEntropyRVReal (W_tgt i) H_i P_full = condEntropyRVReal idx H_i P_full := by
      have hdet1 : condEntropyRVReal (W_tgt i) (fun z ↦ (idx z, H_i z)) P_full = 0 := by
        have hae : W_tgt i = (fun p : Fin (q i) × _ ↦ cand_fin p.2 p.1) ∘
            fun z ↦ (idx z, H_i z) := by
          funext z; simp only [Function.comp_apply, idx, dite_eq_left (hsupp_fin z)]
          exact (Classical.choose_spec (hsupp_fin z)).symm
        conv_lhs => rw [hae]
        exact condEntropyRVReal_comp_self (measurable_of_fintype_domain _) (hidx.prodMk hH_i)
      have hdet2 : condEntropyRVReal idx (fun z ↦ (W_tgt i z, H_i z)) P_full = 0 := by
        have hfn : idx = (fun p : W_fin × ((Fin i.val → W_fin) × (Fin (i.val + 1) → U_fin)) ↦
            if h : p.1 ∈ Set.range (cand_fin p.2) then Classical.choose h else ⟨0, hq_pos i⟩) ∘
            fun z ↦ (W_tgt i z, H_i z) := rfl
        conv_lhs => rw [hfn]
        exact condEntropyRVReal_comp_self (measurable_of_fintype_domain _)
          ((hW_meas i).aemeasurable.prodMk hH_i)
      have hc1 := condEntropyRVReal_prod_left (hW_meas i).aemeasurable hidx hH_i
      have hc2 := condEntropyRVReal_prod_left hidx (hW_meas i).aemeasurable hH_i
      have hswap : condEntropyRVReal (fun z ↦ (W_tgt i z, idx z)) H_i P_full =
          condEntropyRVReal (fun z ↦ (idx z, W_tgt i z)) H_i P_full := by
        change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun z ↦ (idx z, W_tgt i z)) H_i
          P_full = _
        exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
          (hidx.prodMk (hW_meas i).aemeasurable) hH_i
      linarith
    by_cases hq2 : 2 ≤ q i
    · rw [ite_eq_left hq2, condMutualInfoRVReal_eq_cond_sub (hW_meas i).aemeasurable
        (hWbar_meas i).aemeasurable hH_i]
      have heq_cond : condEntropyRVReal (W_tgt i) (fun z ↦ (W_bar i z, H_i z)) P_full =
          condEntropyRVReal idx (fun z ↦ (W_bar i z, H_i z)) P_full := by
        let V := fun z ↦ (W_bar i z, H_i z)
        have hV : AEMeasurable V P_full := (hWbar_meas i).aemeasurable.prodMk hH_i
        have hdet1 : condEntropyRVReal (W_tgt i) (fun z ↦ (idx z, V z)) P_full = 0 := by
          have hae : W_tgt i = (fun p : Fin (q i) × (W_fin × _) ↦ cand_fin p.2.2 p.1) ∘
              fun z ↦ (idx z, V z) := by
            funext z; simp only [Function.comp_apply, idx, V, dite_eq_left (hsupp_fin z)]
            exact (Classical.choose_spec (hsupp_fin z)).symm
          conv_lhs => rw [hae]
          exact condEntropyRVReal_comp_self (measurable_of_fintype_domain _) (hidx.prodMk hV)
        have hdet2 : condEntropyRVReal idx (fun z ↦ (W_tgt i z, V z)) P_full = 0 := by
          have hfn : idx = (fun p : W_fin × (W_fin × ((Fin i.val → W_fin) ×
              (Fin (i.val + 1) → U_fin))) ↦
              if h : p.1 ∈ Set.range (cand_fin p.2.2) then Classical.choose h else ⟨0, hq_pos i⟩) ∘
              fun z ↦ (W_tgt i z, V z) := rfl
          conv_lhs => rw [hfn]
          exact condEntropyRVReal_comp_self (measurable_of_fintype_domain _)
            ((hW_meas i).aemeasurable.prodMk hV)
        have hdrop1 := condEntropyRVReal_prod_right_le (hW_meas i).aemeasurable hidx hV
        have hdrop2 := condEntropyRVReal_prod_right_le hidx (hW_meas i).aemeasurable hV
        have hnn1 := condEntropyRVReal_nonneg idx (fun z ↦ (W_tgt i z, V z)) P_full
        have hnn2 := condEntropyRVReal_nonneg (W_tgt i) (fun z ↦ (idx z, V z)) P_full
        have hc1 := condEntropyRVReal_prod_left (hW_meas i).aemeasurable hidx hV
        have hc2 := condEntropyRVReal_prod_left hidx (hW_meas i).aemeasurable hV
        have hswap : condEntropyRVReal (fun z ↦ (W_tgt i z, idx z)) V P_full =
            condEntropyRVReal (fun z ↦ (idx z, W_tgt i z)) V P_full := by
          change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun z ↦ (idx z, W_tgt i z)) V
            P_full = _
          exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
            (hidx.prodMk (hW_meas i).aemeasurable) hV
        linarith
      let gHat : W_fin × ((Fin i.val → W_fin) × (Fin (i.val + 1) → U_fin)) → Fin (q i) :=
        fun p ↦ if h : p.1 ∈ Set.range (cand_fin p.2) then Classical.choose h else ⟨0, hq_pos i⟩
      have herr_idx : P_full.real {z | gHat (W_bar i z, H_i z) ≠ idx z} ≤ barBeta := by
        have hsub : {z | gHat (W_bar i z, H_i z) ≠ idx z} ⊆ {z | W_bar i z ≠ W_tgt i z} := by
          intro z hne hweq; apply hne; simp [gHat, idx, hweq]
        exact (measureReal_mono hsub).trans (by simpa [Equiv.refl_apply] using herr i)
      have hfano := condEntropyRVReal_le_binEntropy_add_mul_log (X :=
        Fin (q i)) (by simpa using hq2)
        hidx ((hWbar_meas i).aemeasurable.prodMk hH_i) (gHat :=
          gHat) (measurable_of_fintype_domain gHat)
      have hmono := fanoPenalty_le_of_le hq2
        (p := P_full.real {z | gHat (W_bar i z, H_i z) ≠ idx z}) measureReal_nonneg herr_idx hbar1
      simp only [Fintype.card_fin] at hfano
      rw [fanoPenalty_def] at hmono
      dsimp [H_i] at heq_H heq_cond hfano hmono ⊢
      linarith
    · rw [ite_eq_right hq2]
      have hq1 : q i = 1 := by have := hq_pos i; omega
      have hidx_const : idx = fun _ ↦ ⟨0, hq_pos i⟩ := by funext z; ext; have := (idx z).isLt; omega
      have hzero : condEntropyRVReal idx H_i P_full = 0 := by
        rw [hidx_const]; exact condEntropyRVReal_const_left _ hH_i
      rw [heq_H, hzero, sub_zero]
      exact condMutualInfoRVReal_nonneg (hW_meas i).aemeasurable (hWbar_meas i).aemeasurable hH_i
  have hsum_step : (∑ i : Fin K,
      (condEntropyRVReal (W_tgt₀ i)
        (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt₀ k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req₀ k ω) i)) P₀ -
        if 2 ≤ q i then fanoPenalty (q i) (clippedRecoveryError (q i) barBeta) else 0)) ≤
      ∑ i : Fin K, condMutualInfoRVReal (W_tgt i) (W_bar i)
        (fun z ↦ (strictPrefixTuple (Equiv.refl (Fin K)) (fun k ↦ W_tgt k z) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ U_req k z) i)) P_full :=
    Finset.sum_le_sum fun i _ ↦ hstep i
  simpa only [Equiv.refl_apply] using (ENNReal.ofReal_le_ofReal hsum_step).trans hprop41

/-- **Master discrete Markov-graph lower bound (real-valued form,
`section_examples-disc.tex` lines 11–38)**:
for any uniform sample ensemble `Ω₀`, arbitrary measurable model space `W` (possibly infinite),
arbitrary internal state space `W_mem`, deterministic learner `f : Multiset X → W`, deletion
requests `reqOf`, stateful training mechanism `learn : Multiset X → Measure W_mem` with measurable
readout `proj : W_mem → W` (`(learn D).real (proj ⁻¹' {f D}) = 1`), and forget-only unlearning
kernel `unlearn : Multiset X → Kernel W_mem W` satisfying $(\alpha, \varepsilon)$-Rényi unlearning
at size $n$ up to budget $m$ and empty-request utility $\eta$,
$$\sum_{i=0}^{K-1} \Bigl(H(W_i \mid \mathcal{H}_i) -
\mathbf{1}\{q_i \ge 2\}\bigl(h(\beta_{q_i}) + \beta_{q_i}\log(q_i - 1)\bigr)\Bigr) \le
I(M; S).$$ -/
theorem markov_conditional_support_lb_of_uniform {X Ω₀ W W_mem : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace W_mem]
    {n m K : ℕ} {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (sampleOf : Ω₀ → Multiset X)
    (hcard : ∀ ω : Ω₀, (sampleOf ω).card = n)
    (f : Multiset X → W)
    (reqOf : Fin K → Ω₀ → Multiset X)
    (hreq_le : ∀ i : Fin K, ∀ ω : Ω₀, reqOf i ω ≤ sampleOf ω)
    (hreq_card : ∀ i : Fin K, ∀ ω : Ω₀, (reqOf i ω).card ≤ m)
    (proj : W_mem → W) (hproj : Measurable proj)
    (learn : Multiset X → Measure W_mem) [∀ D, IsProbabilityMeasure (learn D)]
    (htrain_proj : ∀ D : Multiset X, (learn D).real (proj ⁻¹' {f D}) = 1)
    (unlearn : Multiset X → Kernel W_mem W) [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsStatefulRenyiUnlearningAtSize n m α ε learn unlearn)
    (hη0 : 0 ≤ η)
    (hutil : ∀ m_mem : W_mem, (unlearn 0 m_mem).real {w' : W | w' ≠ proj m_mem} ≤ η)
    (q : Fin K → ℕ) (hq_pos : ∀ i : Fin K, 1 ≤ q i)
    (cand : ∀ i : Fin K,
      ((Fin i.val → W) × (Fin (i.val + 1) → {u : Multiset X // ∃ k ω, reqOf k ω = u})) →
        Fin (q i) → W)
    (hsupp : ∀ (i : Fin K) (ω : Ω₀),
      f (retainedDataset (sampleOf ω) (reqOf i ω)) ∈
        Set.range (cand i
          (fun j : Fin i.val ↦ f (retainedDataset (sampleOf ω)
              (reqOf ⟨j.val, j.isLt.trans i.isLt⟩ ω)),
           fun j : Fin (i.val + 1) ↦ ⟨reqOf ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt
           i.isLt)⟩ ω,
              ⟨_, ω, rfl⟩⟩))) :
    (∑ i : Fin K,
      (condEntropyRVReal (collapsedTargetVal sampleOf reqOf f i)
        (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin K))
            (fun k ↦ collapsedTargetVal sampleOf reqOf f k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ collapsedRequestVal reqOf k ω) i))
          (PMF.uniformFintype Ω₀).toMeasure -
        if 2 ≤ q i then fanoPenalty (q i) (clippedRecoveryError (q i)
          (min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α)))) else 0)) ≤
      (mutualInfoRV Prod.snd Prod.fst (sampleModelMeasure sampleOf learn)).toReal := by
  obtain ⟨hle, hne_top⟩ := markov_conditional_support_lb_of_uniform_ennreal hα hε sampleOf hcard
    f reqOf hreq_le hreq_card proj hproj learn htrain_proj unlearn hru hη0 hutil
    q hq_pos cand hsupp
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).1 hle

/-- **Stateful-endomorphism corollary**: when `unlearn : Multiset X → Kernel W_mem W_mem`
outputs updated internal states satisfying `IsRenyiUnlearningAtSize n m α ε learn unlearn` in
`W_mem` and empty-request utility `((unlearn 0 m_mem).real {m' | proj m' ≠ proj m_mem} ≤ η)`,
pushing forward along `proj` yields the exact same conditional-support memorization lower bound. -/
theorem markov_conditional_support_lb_of_uniform_endo {X Ω₀ W W_mem : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace W_mem]
    {n m K : ℕ} {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (sampleOf : Ω₀ → Multiset X)
    (hcard : ∀ ω : Ω₀, (sampleOf ω).card = n)
    (f : Multiset X → W)
    (reqOf : Fin K → Ω₀ → Multiset X)
    (hreq_le : ∀ i : Fin K, ∀ ω : Ω₀, reqOf i ω ≤ sampleOf ω)
    (hreq_card : ∀ i : Fin K, ∀ ω : Ω₀, (reqOf i ω).card ≤ m)
    (proj : W_mem → W) (hproj : Measurable proj)
    (learn : Multiset X → Measure W_mem) [∀ D, IsProbabilityMeasure (learn D)]
    (htrain_proj : ∀ D : Multiset X, (learn D).real (proj ⁻¹' {f D}) = 1)
    (unlearn : Multiset X → Kernel W_mem W_mem) [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hη0 : 0 ≤ η)
    (hutil : ∀ m_mem : W_mem, (unlearn 0 m_mem).real {m' : W_mem | proj m' ≠ proj m_mem} ≤ η)
    (q : Fin K → ℕ) (hq_pos : ∀ i : Fin K, 1 ≤ q i)
    (cand : ∀ i : Fin K,
      ((Fin i.val → W) × (Fin (i.val + 1) → {u : Multiset X // ∃ k ω, reqOf k ω = u})) →
        Fin (q i) → W)
    (hsupp : ∀ (i : Fin K) (ω : Ω₀),
      f (retainedDataset (sampleOf ω) (reqOf i ω)) ∈
        Set.range (cand i
          (fun j : Fin i.val ↦ f (retainedDataset (sampleOf ω)
              (reqOf ⟨j.val, j.isLt.trans i.isLt⟩ ω)),
           fun j : Fin (i.val + 1) ↦ ⟨reqOf ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt
           i.isLt)⟩ ω,
              ⟨_, ω, rfl⟩⟩))) :
    (∑ i : Fin K,
      (condEntropyRVReal (collapsedTargetVal sampleOf reqOf f i)
        (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin K))
            (fun k ↦ collapsedTargetVal sampleOf reqOf f k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ collapsedRequestVal reqOf k ω) i))
          (PMF.uniformFintype Ω₀).toMeasure -
        if 2 ≤ q i then fanoPenalty (q i) (clippedRecoveryError (q i)
          (min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α)))) else 0)) ≤
      (mutualInfoRV Prod.snd Prod.fst (sampleModelMeasure sampleOf learn)).toReal := by
  let unlearn_W : Multiset X → Kernel W_mem W := fun U ↦ (unlearn U).map proj
  have hunlearn_W_markov : ∀ U, IsMarkovKernel (unlearn_W U) := fun U ↦
    Kernel.IsMarkovKernel.map (unlearn U) hproj
  have hru_W : IsStatefulRenyiUnlearningAtSize n m α ε learn unlearn_W := by
    rw [isStatefulRenyiUnlearningAtSize_iff]
    intro S hS U hUS hUm
    have hcomp_map : ∀ (U' : Multiset X) (μ : Measure W_mem),
        (unlearn_W U') ∘ₘ μ = ((unlearn U') ∘ₘ μ).map proj := by
      intro U' μ
      ext E hE
      rw [Measure.bind_apply hE (unlearn_W U').aemeasurable,
        Measure.map_apply hproj hE,
          Measure.bind_apply (hE.preimage hproj) (unlearn U').aemeasurable]
      refine lintegral_congr fun m_mem ↦ ?_
      dsimp [unlearn_W]
      rw [Kernel.map_apply _ hproj, Measure.map_apply hproj hE]
    rw [hcomp_map U (learn S), hcomp_map 0 (learn (retainedDataset S U))]
    exact (symMaxRenyiDiv_map_le α _ _ hproj).trans
      (isRenyiUnlearningAtSize_iff.1 hru S hS U hUS hUm)
  have hutil_W : ∀ m_mem : W_mem, (unlearn_W 0 m_mem).real {w' : W | w' ≠ proj m_mem} ≤ η := by
    intro m_mem
    dsimp [unlearn_W]
    rw [Kernel.map_apply _ hproj, Measure.real]
    change ((Measure.map proj (unlearn 0 m_mem)) ({proj m_mem})ᶜ).toReal ≤ η
    rw [Measure.map_apply hproj (measurableSet_singleton _).compl]
    exact hutil m_mem
  exact markov_conditional_support_lb_of_uniform hα hε sampleOf hcard f reqOf hreq_le hreq_card
    proj hproj learn htrain_proj unlearn_W hru_W hη0 hutil_W q hq_pos cand hsupp

/-- **Bare deterministic-learner corollary**: when `W_mem = W`, `proj = id`, and
`learn = deterministicLearner f`, any `unlearn : Multiset X → Kernel W W` satisfying
`IsRenyiUnlearningAtSize n m α ε (deterministicLearner f) unlearn` and
`HasDiscreteEmptyRequestUtility η unlearn` obeys the exact conditional-support lower bound for
$I(f(S); S) = I(M; S)$. -/
theorem markov_conditional_support_lb_of_uniform_deterministic {X Ω₀ W : Type*}
    [Fintype Ω₀] [Nonempty Ω₀] [MeasurableSpace Ω₀] [MeasurableSingletonClass Ω₀]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {n m K : ℕ} {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (sampleOf : Ω₀ → Multiset X)
    (hcard : ∀ ω : Ω₀, (sampleOf ω).card = n)
    (f : Multiset X → W)
    (reqOf : Fin K → Ω₀ → Multiset X)
    (hreq_le : ∀ i : Fin K, ∀ ω : Ω₀, reqOf i ω ≤ sampleOf ω)
    (hreq_card : ∀ i : Fin K, ∀ ω : Ω₀, (reqOf i ω).card ≤ m)
    (unlearn : Multiset X → Kernel W W) [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsRenyiUnlearningAtSize n m α ε (deterministicLearner f) unlearn)
    (hutil : HasDiscreteEmptyRequestUtility η unlearn)
    (q : Fin K → ℕ) (hq_pos : ∀ i : Fin K, 1 ≤ q i)
    (cand : ∀ i : Fin K,
      ((Fin i.val → W) × (Fin (i.val + 1) → {u : Multiset X // ∃ k ω, reqOf k ω = u})) →
        Fin (q i) → W)
    (hsupp : ∀ (i : Fin K) (ω : Ω₀),
      f (retainedDataset (sampleOf ω) (reqOf i ω)) ∈
        Set.range (cand i
          (fun j : Fin i.val ↦ f (retainedDataset (sampleOf ω)
              (reqOf ⟨j.val, j.isLt.trans i.isLt⟩ ω)),
           fun j : Fin (i.val + 1) ↦ ⟨reqOf ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt
           i.isLt)⟩ ω,
              ⟨_, ω, rfl⟩⟩))) :
    (∑ i : Fin K,
      (condEntropyRVReal (collapsedTargetVal sampleOf reqOf f i)
        (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin K))
            (fun k ↦ collapsedTargetVal sampleOf reqOf f k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin K)) (fun k ↦ collapsedRequestVal reqOf k ω) i))
          (PMF.uniformFintype Ω₀).toMeasure -
        if 2 ≤ q i then fanoPenalty (q i) (clippedRecoveryError (q i)
          (min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α)))) else 0)) ≤
      (mutualInfoRV Prod.snd Prod.fst
        (sampleModelMeasure sampleOf (deterministicLearner f))).toReal := by
  rw [hasDiscreteEmptyRequestUtility_iff] at hutil
  refine markov_conditional_support_lb_of_uniform hα hε sampleOf hcard f reqOf hreq_le hreq_card
    id measurable_id (deterministicLearner f) (fun D ↦ by
      rw [deterministicLearner_apply, Measure.real, Set.preimage_id,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, ENNReal.toReal_one])
    unlearn (fun S hS U hUS hUm ↦ isRenyiUnlearningAtSize_iff.1 hru S hS U hUS hUm)
    hutil.1 (fun w ↦ hutil.2.2 w) q hq_pos cand hsupp

/-! ### 3. Conditional entropy on uniform product spaces -/

/-- Composing the left variable with an injective map preserves conditional Shannon entropy
on finite discrete probability spaces. -/
theorem condEntropyRVReal_eq_of_injective_comp
    {Ω α β γ : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → γ) (embed : α → β) (hembed : Function.Injective embed) :
    condEntropyRVReal (embed ∘ X) Y P = condEntropyRVReal X Y P := by
  have hEX : AEMeasurable (embed ∘ X) P := (measurable_of_fintype_domain _).aemeasurable
  have hX : AEMeasurable X P := (measurable_of_fintype_domain _).aemeasurable
  have hY : AEMeasurable Y P := (measurable_of_fintype_domain _).aemeasurable
  have hdet1 : condEntropyRVReal (embed ∘ X) (fun ω ↦ (X ω, Y ω)) P = 0 := by
    change condEntropyRVReal ((embed ∘ Prod.fst) ∘ fun ω ↦ (X ω, Y ω))
      (fun ω ↦ (X ω, Y ω)) P = 0
    exact condEntropyRVReal_comp_self (measurable_of_fintype_domain _) (hX.prodMk hY)
  have hdet2 : condEntropyRVReal X (fun ω ↦ ((embed ∘ X) ω, Y ω)) P = 0 := by
    obtain ⟨inv_f, hinv⟩ := hembed.hasLeftInverse
    have h0 : condEntropyRVReal ((inv_f ∘ Prod.fst) ∘ fun ω ↦ ((embed ∘ X) ω, Y ω))
        (fun ω ↦ ((embed ∘ X) ω, Y ω)) P = 0 :=
      condEntropyRVReal_comp_self (measurable_of_fintype_domain _) (hEX.prodMk hY)
    have hfun : ((inv_f ∘ Prod.fst) ∘ fun ω ↦ ((embed ∘ X) ω, Y ω)) = X := by
      funext ω; simp [hinv (X ω)]
    rwa [hfun] at h0
  have hc1 := condEntropyRVReal_prod_left hEX hX hY
  have hc2 := condEntropyRVReal_prod_left hX hEX hY
  have hswap : condEntropyRVReal (fun ω ↦ ((embed ∘ X) ω, X ω)) Y P =
      condEntropyRVReal (fun ω ↦ (X ω, (embed ∘ X) ω)) Y P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, (embed ∘ X) ω)) Y P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hX.prodMk hEX) hY
  linarith

/-- Helper: on a uniform product space `Ω₀ = Fin m_blocks → Fin q` ($q \ge 2$), any random variable
$W_i(\omega) = \mathrm{embed}(\omega(\mathrm{idx}))$ ($\mathrm{embed}$ injective) conditioned on
a history $H_i(\omega) = g(\omega_{-\mathrm{idx}})$ that depends only on coordinates other than
`idx` has conditional Shannon entropy $\log q$. -/
theorem condEntropyRVReal_uniform_coord_of_factor {m_blocks q : ℕ} (hq : 2 ≤ q)
    {W H : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (idx : Fin m_blocks)
    (embed : Fin q → W) (hembed : Function.Injective embed)
    (g : ({j : Fin m_blocks // j ≠ idx} → Fin q) → H) :
    let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    condEntropyRVReal (fun ω : Fin m_blocks → Fin q ↦ embed (ω idx))
      (fun ω : Fin m_blocks → Fin q ↦ g (fun j : {j : Fin m_blocks // j ≠ idx} ↦ ω j.1))
      (PMF.uniformFintype (Fin m_blocks → Fin q)).toMeasure = Real.log (q : ℝ) := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let P₀ := (PMF.uniformFintype (Fin m_blocks → Fin q)).toMeasure
  let X_rv : (Fin m_blocks → Fin q) → Fin q := fun ω ↦ ω idx
  let Y_rv : (Fin m_blocks → Fin q) → ({j : Fin m_blocks // j ≠ idx} → Fin q) :=
    fun ω j ↦ ω j.1
  let e_split : (Fin m_blocks → Fin q) ≃ᵐ Fin q × ({j : Fin m_blocks // j ≠ idx} → Fin q) :=
    ⟨{ toFun := fun ω ↦ (X_rv ω, Y_rv ω)
       invFun := fun p j ↦ if h : j = idx then p.1 else p.2 ⟨j, h⟩
       left_inv := fun ω ↦ by
         ext j
         by_cases h : j = idx
         · subst h; simp [X_rv]
         · simp [Y_rv, h]
       right_inv := fun ⟨x, y⟩ ↦ by ext1 <;> [simp [X_rv]; (ext j; simp [Y_rv, j.2])] },
     Measurable.of_discrete, Measurable.of_discrete⟩
  have hmap_split : P₀.map (fun ω ↦ (X_rv ω, Y_rv ω)) =
      (PMF.uniformFintype (Fin q)).toMeasure.prod
        (PMF.uniformFintype ({j : Fin m_blocks // j ≠ idx} → Fin q)).toMeasure := by
    ext E hE
    rw [Measure.map_apply Measurable.of_discrete hE,
      (PMF.uniformFintype _).toMeasure_apply (Measurable.of_discrete hE),
      Measure.prod_apply hE, lintegral_fintype, tsum_fintype]
    have hcard_eq : Fintype.card (Fin m_blocks → Fin q) =
        Fintype.card (Fin q) * Fintype.card ({j : Fin m_blocks // j ≠ idx} → Fin q) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr e_split.toEquiv
    have hsum_prod : ∑ ω : Fin m_blocks → Fin q,
        ((fun ω ↦ (X_rv ω, Y_rv ω)) ⁻¹' E).indicator
          (fun _ ↦ (Fintype.card (Fin m_blocks → Fin q) : ℝ≥0∞)⁻¹) ω =
        ∑ x : Fin q, ∑ y : {j : Fin m_blocks // j ≠ idx} → Fin q,
          if (x, y) ∈ E then (Fintype.card (Fin m_blocks → Fin q) : ℝ≥0∞)⁻¹ else 0 := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin q × ({j : Fin m_blocks // j ≠ idx} → Fin q) ↦
        if p ∈ E then (Fintype.card (Fin m_blocks → Fin q) : ℝ≥0∞)⁻¹ else 0)]
      refine (Finset.sum_congr rfl fun ω _ ↦ ?_).trans
        (e_split.toEquiv.sum_comp fun p : Fin q × ({j : Fin m_blocks // j ≠ idx} → Fin q) ↦
          if p ∈ E then (Fintype.card (Fin m_blocks → Fin q) : ℝ≥0∞)⁻¹ else 0)
      by_cases hω : (X_rv ω, Y_rv ω) ∈ E <;> simp [e_split, hω]
    have hunif_fn :
        (⇑(PMF.uniformFintype (Fin m_blocks → Fin q)) : (Fin m_blocks → Fin q) → ℝ≥0∞) =
          fun _ ↦ (Fintype.card (Fin m_blocks → Fin q) : ℝ≥0∞)⁻¹ :=
      funext fun ω ↦ PMF.uniformFintype_apply ω
    rw [hunif_fn, hsum_prod, hcard_eq, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
      (PMF.uniformFintype _).toMeasure_apply (measurable_prodMk_left hE),
      tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [PMF.uniformFintype_apply, Set.indicator_apply, Set.mem_preimage]
    by_cases hxy : (x, y) ∈ E <;> simp [hxy, mul_comm]
  have hX_map : P₀.map X_rv = (PMF.uniformFintype (Fin q)).toMeasure := by
    rw [show X_rv = Prod.fst ∘ fun ω ↦ (X_rv ω, Y_rv ω) from rfl,
      ← Measure.map_map measurable_fst Measurable.of_discrete, hmap_split]
    change (Measure.prod _ _).fst = _; exact Measure.fst_prod
  have hX_ent : shannonEntropyRVReal X_rv P₀ = Real.log (q : ℝ) := by
    rw [shannonEntropyRVReal_def, hX_map, shannonEntropyReal_def]
    have hsing : ∀ x : Fin q, ((PMF.uniformFintype (Fin q)).toMeasure).real {x} = 1 / (q : ℝ) := by
      intro x
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        one_div]
    simp only [hsing, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.negMulLog, one_div, Real.log_inv]
    field_simp
  have hXY_ent : condEntropyRVReal X_rv Y_rv P₀ = Real.log (q : ℝ) := by
    rw [condEntropyRVReal_def, hmap_split, condEntropyReal_prod, ← hX_map,
      ← shannonEntropyRVReal_def]
    exact hX_ent
  have hX_g : condEntropyRVReal X_rv (g ∘ Y_rv) P₀ = Real.log (q : ℝ) := by
    have h1 := condEntropyRVReal_le_comp_right (P := P₀)
      (Measurable.of_discrete.aemeasurable : AEMeasurable X_rv P₀)
      (Measurable.of_discrete.aemeasurable : AEMeasurable Y_rv P₀)
      (Measurable.of_discrete : Measurable g)
    have h2 := condEntropyRVReal_le_shannonEntropyRVReal (P := P₀)
      (Measurable.of_discrete.aemeasurable : AEMeasurable X_rv P₀)
      (Measurable.of_discrete.aemeasurable : AEMeasurable (g ∘ Y_rv) P₀)
    linarith
  exact (condEntropyRVReal_eq_of_injective_comp (γ := H) P₀ X_rv (g ∘ Y_rv) embed hembed).trans hX_g

end DiscreteMarkovInstantiation

end Papers.arxiv_2610_10519
