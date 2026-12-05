module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, "Minimax Quantile
Lower Bounds for Interactive Statistical Decision Making with Privacy", arXiv:2606.23096 (v1),
https://arxiv.org/abs/2606.23096. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_23096/README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2606_23096.Defs
public import Papers.arxiv_2606_23096.LeCam
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Adaptive $K$-Armed Bandit Model, KL Decomposition, and Two-Armed Lower Bound

This module formalizes the canonical adaptive $K$-armed bandit Markov-kernel interaction model,
Lattimore and Szepesvári's Lemma 15.1 (adaptive arm-wise Kullback–Leibler divergence
decomposition), and Section VI.B (`\label{sec:warmup-bandit}`, Theorem 7) of Raghav Bongole,
Amirreza Zamani, Tobias J. Oechtering, and
Mikael Skoglund, *"Minimax Quantile Lower Bounds for Interactive Statistical Decision Making with
Privacy"* (`arXiv:2606.23096v1`).

## Main declarations

- `Papers.arxiv_2606_23096.BanditTranscript`, `Papers.arxiv_2606_23096.BanditPolicy`:
  horizon-`T` interaction transcript and Markov-kernel adaptive bandit policy.
- `Papers.arxiv_2606_23096.banditTranscriptLaw`, `Papers.arxiv_2606_23096.gaussianBanditLaw`:
  exact transcript probability distribution under arbitrary and unit-variance Gaussian arm laws.
- `Papers.arxiv_2606_23096.armPullCount`, `Papers.arxiv_2606_23096.klDiv_banditTranscriptLaw`,
  `Papers.arxiv_2606_23096.klDiv_gaussianBanditLaw`: pull count `N_k(T)` and exact arm-wise KL
  decomposition (Lattimore–Szepesvári Lemma 15.1).
- `Papers.arxiv_2606_23096.BoundedBanditMeans`, `Papers.arxiv_2606_23096.banditPseudoRegret`,
  `Papers.arxiv_2606_23096.boundedBanditLoss`: bounded-mean environment class `[0, 1]^K` and
  pseudo-regret loss `L(M, H_T)`.
- `Papers.arxiv_2606_23096.two_armed_gaussian_bandit_minimax_quantile`,
  `Papers.arxiv_2606_23096.two_armed_gaussian_bandit_minimax_quantile_of_le`: minimax quantile
  lower bound for bounded-mean two-armed Gaussian bandits.

## Source correspondence

- `\label{sec:warmup-bandit}` (Section VI.B) → `Papers.arxiv_2606_23096.BanditTranscript`,
  `Papers.arxiv_2606_23096.BanditPolicy`, `Papers.arxiv_2606_23096.banditRewardKernel`,
  `Papers.arxiv_2606_23096.banditStepKernel`, `Papers.arxiv_2606_23096.banditSnocEquiv`,
  `Papers.arxiv_2606_23096.banditTranscriptLaw`,
  `Papers.arxiv_2606_23096.banditTranscriptKernel`,
  `Papers.arxiv_2606_23096.gaussianBanditLaw`, `Papers.arxiv_2606_23096.BoundedBanditMeans`,
  `Papers.arxiv_2606_23096.bestArmMean`, `Papers.arxiv_2606_23096.banditPseudoRegret`,
  `Papers.arxiv_2606_23096.boundedBanditLoss`, `Papers.arxiv_2606_23096.twoArmBanditOutcomeLaw`
- Lattimore–Szepesvári Lemma 15.1 → `Papers.arxiv_2606_23096.armPullCount`,
  `Papers.arxiv_2606_23096.klDiv_banditTranscriptLaw`,
  `Papers.arxiv_2606_23096.klDiv_gaussianBanditLaw`
- `\label{thm:nonprivate-two-arm}` (Theorem 7) → `Papers.arxiv_2606_23096.twoArmSymmetricPair`,
  `Papers.arxiv_2606_23096.two_armed_gaussian_bandit_minimax_quantile_var`,
  `Papers.arxiv_2606_23096.two_armed_gaussian_bandit_minimax_quantile`,
  `Papers.arxiv_2606_23096.two_armed_gaussian_bandit_minimax_quantile_of_le`,
  `Papers.arxiv_2606_23096.two_armed_gaussian_bandit_nonvacuous`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23096

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma measurable_uncurry_of_countable_right {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ b : β, Measurable (fun a ↦ f a b)) :
    Measurable (Function.uncurry f) := fun s hs ↦ by
  have hpre : Function.uncurry f ⁻¹' s = ⋃ b : β, ((fun a ↦ f a b) ⁻¹' s) ×ˢ {b} := by
    ext ⟨a, b⟩; simp
  rw [hpre]; exact MeasurableSet.iUnion fun b ↦ (hf b hs).prod (measurableSet_singleton b)

private lemma ofReal_le_of_forall_one_sub_mul_le {C : ℝ} (hC : 0 < C) {Q : ℝ≥0∞}
    (h : ∀ η ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - η) * C) ≤ Q) : ENNReal.ofReal C ≤ Q := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · exact zero_le
  have hr_top : r ≠ ⊤ := ne_top_of_lt hr
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hr_lt : r.toReal < C := by
    simpa [ENNReal.toReal_ofReal hC.le] using
      (ENNReal.toReal_lt_toReal hr_top ENNReal.ofReal_ne_top).mpr hr
  have hη : 1 - r.toReal / C ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hC).mpr hr_lt), sub_lt_self 1 (div_pos hr_pos hC)⟩
  have h' := h (1 - r.toReal / C) hη
  have heq : (1 - (1 - r.toReal / C)) * C = r.toReal := by field_simp [hC.ne']; ring
  rwa [heq, ENNReal.ofReal_toReal hr_top] at h'

/-! ### Canonical adaptive $K$-armed bandit Markov-kernel model -/

/-- Full interaction transcript `H_T = (A_1, R_1, \dots, A_T, R_T)` over horizon `T`. -/
abbrev BanditTranscript (K T : ℕ) : Type := Fin T → Fin K × ℝ

/-- Randomized adaptive $K$-armed bandit policy over horizon `T`, given at each round `t : Fin T`
by a Markov kernel from the prefix transcript `BanditTranscript K t.1` to `Fin K`. -/
structure BanditPolicy (K T : ℕ) where
  /-- Conditional action-selection kernel `\pi_t(\cdot \mid H_{t-1})` at round `t`. -/
  actKernel : (t : Fin T) → Kernel (BanditTranscript K t.1) (Fin K)
  /-- Each round's conditional action-selection kernel is a Markov kernel. -/
  isMarkov : ∀ t : Fin T, IsMarkovKernel (actKernel t)

attribute [local instance] BanditPolicy.isMarkov

instance instIsMarkovKernelActKernelLast {K t : ℕ} (π : BanditPolicy K (t + 1)) :
    @IsMarkovKernel (BanditTranscript K t) (Fin K) inferInstance inferInstance
      (π.actKernel (Fin.last t)) := π.isMarkov (Fin.last t)

/-- Restrict a horizon-`T` adaptive bandit policy to an earlier horizon `t ≤ T`. -/
def BanditPolicy.truncate {K T : ℕ} (π : BanditPolicy K T) {t : ℕ} (ht : t ≤ T) :
    BanditPolicy K t :=
  ⟨fun s ↦ π.actKernel (Fin.castLE ht s), fun s ↦ π.isMarkov (Fin.castLE ht s)⟩

@[simp, grind =] theorem BanditPolicy.truncate_actKernel {K T : ℕ} (π : BanditPolicy K T)
    {t : ℕ} (ht : t ≤ T) (s : Fin t) :
    (π.truncate ht).actKernel s = π.actKernel (Fin.castLE ht s) := by rfl

/-- Prefix restriction of a horizon-`(t + 1)` adaptive bandit policy to its first `t` rounds. -/
def BanditPolicy.init {K t : ℕ} (π : BanditPolicy K (t + 1)) : BanditPolicy K t :=
  π.truncate (Nat.le_succ t)

@[simp, grind =] theorem BanditPolicy.init_actKernel {K t : ℕ} (π : BanditPolicy K (t + 1))
    (s : Fin t) : π.init.actKernel s = π.actKernel s.castSucc := by rfl

/-- Deterministic constant-arm bandit policy that selects arm `a₀` at every round. -/
noncomputable def BanditPolicy.constArm {K : ℕ} (T : ℕ) (a₀ : Fin K) : BanditPolicy K T :=
  ⟨fun _ ↦ Kernel.const _ (Measure.dirac a₀), fun _ ↦ inferInstance⟩

instance instNonemptyBanditPolicy {K T : ℕ} [NeZero K] : Nonempty (BanditPolicy K T) :=
  ⟨BanditPolicy.constArm T 0⟩

/-- One-step conditional reward kernel `a ↦ ν a` on `Fin K` with real-valued rewards. -/
noncomputable def banditRewardKernel {K : ℕ} (ν : Fin K → Measure ℝ) : Kernel (Fin K) ℝ :=
  Kernel.ofFunOfCountable ν

@[simp, grind =] theorem banditRewardKernel_apply {K : ℕ} (ν : Fin K → Measure ℝ) (a : Fin K) :
    banditRewardKernel ν a = ν a := by rfl

instance instIsMarkovKernelBanditRewardKernel {K : ℕ} (ν : Fin K → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] : IsMarkovKernel (banditRewardKernel ν) :=
  ⟨fun a ↦ by simpa using (inferInstance : IsProbabilityMeasure (ν a))⟩

/-- One-round interaction kernel mapping `h` to `(π_t h) ⊗ₘ banditRewardKernel ν`. -/
noncomputable def banditStepKernel {K t : ℕ} (π_t : Kernel (BanditTranscript K t) (Fin K))
    (ν : Fin K → Measure ℝ) : Kernel (BanditTranscript K t) (Fin K × ℝ) :=
  π_t ⊗ₖ Kernel.prodMkLeft (BanditTranscript K t) (banditRewardKernel ν)

instance instIsMarkovKernelBanditStepKernel {K t : ℕ}
    (π_t : Kernel (BanditTranscript K t) (Fin K)) (ν : Fin K → Measure ℝ)
    [IsMarkovKernel π_t] [∀ a, IsProbabilityMeasure (ν a)] :
    IsMarkovKernel (banditStepKernel π_t ν) := by rw [banditStepKernel]; infer_instance

@[simp, grind =] theorem banditStepKernel_apply {K t : ℕ}
    (π_t : Kernel (BanditTranscript K t) (Fin K)) (ν : Fin K → Measure ℝ)
    [IsSFiniteKernel π_t] [∀ a, IsProbabilityMeasure (ν a)] (h : BanditTranscript K t) :
    banditStepKernel π_t ν h = (π_t h) ⊗ₘ banditRewardKernel ν := by
  rw [banditStepKernel, Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft]

/-- Measurable equivalence appending a final round `Fin K × ℝ` to `BanditTranscript K t`. -/
def banditSnocEquiv (K t : ℕ) :
    (BanditTranscript K t × (Fin K × ℝ)) ≃ᵐ BanditTranscript K (t + 1) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Fin K × ℝ) (Fin.last t)).symm

@[simp, grind =] theorem banditSnocEquiv_apply_castSucc {K t : ℕ} (h : BanditTranscript K t)
    (x : Fin K × ℝ) (s : Fin t) : banditSnocEquiv K t (h, x) s.castSucc = h s := by
  dsimp [banditSnocEquiv, MeasurableEquiv.prodComm]; simp

@[simp, grind =] theorem banditSnocEquiv_apply_last {K t : ℕ} (h : BanditTranscript K t)
    (x : Fin K × ℝ) : banditSnocEquiv K t (h, x) (Fin.last t) = x := by
  dsimp [banditSnocEquiv, MeasurableEquiv.prodComm]; simp

@[simp, grind =] theorem banditSnocEquiv_symm_apply {K t : ℕ} (h : BanditTranscript K (t + 1)) :
    (banditSnocEquiv K t).symm h = (Fin.init h, h (Fin.last t)) := by
  rw [MeasurableEquiv.symm_apply_eq]; funext s
  exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) s

/-- Recursive transcript law `\mathbb{P}^{\nu, \pi}` on `BanditTranscript K T`. -/
noncomputable def banditTranscriptLaw {K : ℕ} :
    {T : ℕ} → BanditPolicy K T → (Fin K → Measure ℝ) → Measure (BanditTranscript K T)
  | 0, _, _ => Measure.dirac Fin.elim0
  | t + 1, π, ν =>
      ((banditTranscriptLaw π.init ν) ⊗ₘ
        banditStepKernel (π.actKernel (Fin.last t)) ν).map (banditSnocEquiv K t)

@[simp, grind =] theorem banditTranscriptLaw_zero {K : ℕ} (π : BanditPolicy K 0)
    (ν : Fin K → Measure ℝ) : banditTranscriptLaw π ν = Measure.dirac Fin.elim0 := by rfl

theorem banditTranscriptLaw_succ {K t : ℕ} (π : BanditPolicy K (t + 1)) (ν : Fin K → Measure ℝ) :
    banditTranscriptLaw π ν = ((banditTranscriptLaw π.init ν) ⊗ₘ
      banditStepKernel (π.actKernel (Fin.last t)) ν).map (banditSnocEquiv K t) := by rfl

instance instIsProbabilityMeasureBanditTranscriptLaw {K T : ℕ} (π : BanditPolicy K T)
    (ν : Fin K → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)] :
    IsProbabilityMeasure (banditTranscriptLaw π ν) := by
  induction T with
  | zero => rw [banditTranscriptLaw_zero]; infer_instance
  | succ t ih =>
      rw [banditTranscriptLaw_succ]
      have : IsProbabilityMeasure (banditTranscriptLaw π.init ν) := ih π.init
      infer_instance

/-- Arm-wise absolute continuity propagates to the full adaptive bandit transcript law. -/
theorem banditTranscriptLaw_absolutelyContinuous {K T : ℕ} (π : BanditPolicy K T)
    {ν₁ ν₂ : Fin K → Measure ℝ} [∀ a, IsProbabilityMeasure (ν₁ a)]
    [∀ a, IsProbabilityMeasure (ν₂ a)] (hac : ∀ a : Fin K, ν₁ a ≪ ν₂ a) :
    banditTranscriptLaw π ν₁ ≪ banditTranscriptLaw π ν₂ := by
  induction T with
  | zero => rw [banditTranscriptLaw_zero, banditTranscriptLaw_zero]
  | succ t ih =>
      rw [banditTranscriptLaw_succ, banditTranscriptLaw_succ]
      refine Measure.AbsolutelyContinuous.map ?_ (banditSnocEquiv K t).measurable
      rw [Measure.absolutelyContinuous_compProd_iff']
      refine ⟨ih π.init, ae_of_all _ fun h ↦ ?_⟩
      rw [banditStepKernel_apply, banditStepKernel_apply,
        Measure.absolutelyContinuous_compProd_right_iff]
      exact ae_of_all _ fun a ↦ hac a

private noncomputable def paramStepKernel {α : Type*} [MeasurableSpace α] {K t : ℕ}
    (π_t : Kernel (BanditTranscript K t) (Fin K)) {ν : α → Fin K → Measure ℝ}
    (hν : ∀ a : Fin K, Measurable (fun m ↦ ν m a)) :
    Kernel (α × BanditTranscript K t) (Fin K × ℝ) :=
  Kernel.prodMkLeft α π_t ⊗ₖ
    Kernel.comap ⟨Function.uncurry ν, measurable_uncurry_of_countable_right hν⟩
      (fun p ↦ (p.1.1, p.2)) ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

private lemma sectR_paramStepKernel {α : Type*} [MeasurableSpace α] {K t : ℕ}
    (π_t : Kernel (BanditTranscript K t) (Fin K)) [IsMarkovKernel π_t]
    {ν : α → Fin K → Measure ℝ} (hν : ∀ a : Fin K, Measurable (fun m ↦ ν m a))
    [∀ m a, IsProbabilityMeasure (ν m a)] (m : α) :
    Kernel.sectR (paramStepKernel π_t hν) m = banditStepKernel π_t (ν m) := by
  have : IsMarkovKernel (⟨Function.uncurry ν, measurable_uncurry_of_countable_right hν⟩ :
      Kernel (α × Fin K) ℝ) := ⟨fun p ↦ inferInstanceAs (IsProbabilityMeasure (ν p.1 p.2))⟩
  ext h : 1; rw [Kernel.sectR_apply, banditStepKernel_apply]; dsimp [paramStepKernel]
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.prodMkLeft_apply]; congr 1

/-- Parameter-indexed Markov kernel `m ↦ banditTranscriptLaw π (ν m)` for measurable arm laws. -/
noncomputable def banditTranscriptKernel {α : Type*} [MeasurableSpace α] {K : ℕ} :
    {T : ℕ} → BanditPolicy K T → {ν : α → Fin K → Measure ℝ} →
      (∀ a : Fin K, Measurable (fun m ↦ ν m a)) → Kernel α (BanditTranscript K T)
  | 0, _, _, _ => Kernel.const α (Measure.dirac Fin.elim0)
  | t + 1, π, _, hν =>
      (banditTranscriptKernel π.init hν ⊗ₖ paramStepKernel (π.actKernel (Fin.last t)) hν).map
        (banditSnocEquiv K t)

instance instIsMarkovKernelBanditTranscriptKernel {α : Type*} [MeasurableSpace α] {K T : ℕ}
    (π : BanditPolicy K T) {ν : α → Fin K → Measure ℝ}
    (hν : ∀ a : Fin K, Measurable (fun m ↦ ν m a)) [∀ m a, IsProbabilityMeasure (ν m a)] :
    IsMarkovKernel (banditTranscriptKernel π hν) := by
  induction T with
  | zero => dsimp [banditTranscriptKernel]; infer_instance
  | succ t ih =>
      dsimp [banditTranscriptKernel, paramStepKernel]
      have : IsMarkovKernel (banditTranscriptKernel π.init hν) := ih π.init
      have : IsMarkovKernel (⟨Function.uncurry ν, measurable_uncurry_of_countable_right hν⟩ :
          Kernel (α × Fin K) ℝ) := ⟨fun p ↦ inferInstanceAs (IsProbabilityMeasure (ν p.1 p.2))⟩
      exact Kernel.IsMarkovKernel.map _ (banditSnocEquiv K t).measurable

@[simp, grind =] theorem banditTranscriptKernel_apply {α : Type*} [MeasurableSpace α] {K T : ℕ}
    (π : BanditPolicy K T) {ν : α → Fin K → Measure ℝ}
    (hν : ∀ a : Fin K, Measurable (fun m ↦ ν m a)) [∀ m a, IsProbabilityMeasure (ν m a)]
    (m : α) : banditTranscriptKernel π hν m = banditTranscriptLaw π (ν m) := by
  induction T with
  | zero => simp [banditTranscriptKernel, banditTranscriptLaw_zero]
  | succ t ih =>
      have : IsMarkovKernel (banditTranscriptKernel π.init hν) := inferInstance
      have : IsMarkovKernel (⟨Function.uncurry ν, measurable_uncurry_of_countable_right hν⟩ :
          Kernel (α × Fin K) ℝ) := ⟨fun p ↦ inferInstanceAs (IsProbabilityMeasure (ν p.1 p.2))⟩
      have : IsMarkovKernel (paramStepKernel (π.actKernel (Fin.last t)) hν) := by
        dsimp [paramStepKernel]; infer_instance
      change ((banditTranscriptKernel π.init hν ⊗ₖ
          paramStepKernel (π.actKernel (Fin.last t)) hν).map (banditSnocEquiv K t)) m =
        banditTranscriptLaw π (ν m)
      rw [Kernel.map_apply _ (banditSnocEquiv K t).measurable,
        Kernel.compProd_apply_eq_compProd_sectR, ih π.init, sectR_paramStepKernel,
        banditTranscriptLaw_succ]

/-- Measurability of `m ↦ banditTranscriptLaw π (ν m)` for measurable arm laws `ν`. -/
theorem measurable_banditTranscriptLaw {α : Type*} [MeasurableSpace α] {K T : ℕ}
    (π : BanditPolicy K T) {ν : α → Fin K → Measure ℝ}
    (hν : ∀ a : Fin K, Measurable (fun m ↦ ν m a)) [∀ m a, IsProbabilityMeasure (ν m a)] :
    Measurable (fun m ↦ banditTranscriptLaw π (ν m)) := by
  have heq : (fun m ↦ banditTranscriptLaw π (ν m)) = ⇑(banditTranscriptKernel π hν) :=
    funext fun m ↦ (banditTranscriptKernel_apply π hν m).symm
  rw [heq]; exact (banditTranscriptKernel π hν).measurable

/-- Slice measurability of `m ↦ (banditTranscriptLaw π (ν m)).real {h | (m, h) ∈ S}`. -/
theorem measurable_banditTranscriptLaw_real_slice {α : Type*} [MeasurableSpace α] {K T : ℕ}
    (π : BanditPolicy K T) {ν : α → Fin K → Measure ℝ}
    (hν : ∀ a : Fin K, Measurable (fun m ↦ ν m a)) [∀ m a, IsProbabilityMeasure (ν m a)]
    {S : Set (α × BanditTranscript K T)} (hS : MeasurableSet S) :
    Measurable (fun m ↦ (banditTranscriptLaw π (ν m)).real {h | (m, h) ∈ S}) := by
  have hm :=
    (Kernel.measurable_kernel_prodMk_left (κ := banditTranscriptKernel π hν) hS).ennreal_toReal
  have heq : (fun m ↦ (banditTranscriptLaw π (ν m)).real {h | (m, h) ∈ S}) =
      fun m ↦ (banditTranscriptKernel π hν m (Prod.mk m ⁻¹' S)).toReal :=
    funext fun m ↦ by rw [banditTranscriptKernel_apply, Measure.real_def]; rfl
  rwa [heq]

/-- Measurability of `m ↦ (banditTranscriptLaw π (ν m)).real s` for any measurable event `s`. -/
theorem measurable_banditTranscriptLaw_real {α : Type*} [MeasurableSpace α] {K T : ℕ}
    (π : BanditPolicy K T) {ν : α → Fin K → Measure ℝ}
    (hν : ∀ a : Fin K, Measurable (fun m ↦ ν m a)) [∀ m a, IsProbabilityMeasure (ν m a)]
    {s : Set (BanditTranscript K T)} (hs : MeasurableSet s) :
    Measurable (fun m ↦ (banditTranscriptLaw π (ν m)).real s) := by
  simpa using measurable_banditTranscriptLaw_real_slice π hν (MeasurableSet.univ.prod hs)

/-! ### Arm pull counts and adaptive bandit KL decomposition -/

/-- Number of pulls `N_a(T) = #{t : Fin T | A_t = a}` of arm `a` in a transcript `h`. -/
def armPullCount {K T : ℕ} (a : Fin K) (h : BanditTranscript K T) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ (h t).1 = a).card

theorem armPullCount_def {K T : ℕ} (a : Fin K) (h : BanditTranscript K T) :
    armPullCount a h = (Finset.univ.filter fun t : Fin T ↦ (h t).1 = a).card := by rfl

/-- Arm pull count `h ↦ armPullCount a h` is measurable on `BanditTranscript K T`. -/
@[fun_prop] theorem measurable_armPullCount {K T : ℕ} (a : Fin K) :
    Measurable (armPullCount a : BanditTranscript K T → ℕ) := by
  have heq : (armPullCount a : BanditTranscript K T → ℕ) =
      fun h ↦ ∑ t : Fin T, if (h t).1 = a then 1 else 0 := by
    ext h; rw [armPullCount_def, Finset.card_filter]
  rw [heq]; exact Finset.measurable_sum Finset.univ fun t _ ↦ Measurable.ite
    ((measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton a))
    measurable_const measurable_const

/-- Each arm is pulled at most `T` times over horizon `T`. -/
theorem armPullCount_le {K T : ℕ} (a : Fin K) (h : BanditTranscript K T) : armPullCount a h ≤ T :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin T)

/-- Total arm pulls across all `K` arms equal the horizon `T`: `\sum_{a=1}^K N_a(T) = T`. -/
theorem sum_armPullCount {K T : ℕ} (h : BanditTranscript K T) :
    ∑ a : Fin K, armPullCount a h = T := by
  simp_rw [armPullCount_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

@[simp, grind =] theorem armPullCount_zero {K : ℕ} (a : Fin K) (h : BanditTranscript K 0) :
    armPullCount a h = 0 := by simp [armPullCount_def]

/-- One-step recursion for `armPullCount` along `banditSnocEquiv`. -/
theorem armPullCount_snoc {K t : ℕ} (a : Fin K) (h : BanditTranscript K t) (x : Fin K × ℝ) :
    armPullCount a (banditSnocEquiv K t (h, x)) =
      armPullCount a h + if x.1 = a then 1 else 0 := by
  simp_rw [armPullCount_def, Finset.card_filter]; rw [Fin.sum_univ_castSucc]; simp

/-- One-step recursion for expected arm pull counts `\mathbb{E}[N_a(t + 1)]`. -/
theorem lintegral_armPullCount_succ {K t : ℕ} (π : BanditPolicy K (t + 1))
    (ν : Fin K → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)] (a : Fin K) :
    ∫⁻ h, (armPullCount a h : ℝ≥0∞) ∂(banditTranscriptLaw π ν) =
      (∫⁻ h, (armPullCount a h : ℝ≥0∞) ∂(banditTranscriptLaw π.init ν)) +
        ∫⁻ h, π.actKernel (Fin.last t) h {a} ∂(banditTranscriptLaw π.init ν) := by
  have hm_cnt : Measurable (fun h : BanditTranscript K (t + 1) ↦ (armPullCount a h : ℝ≥0∞)) :=
    measurable_from_nat.comp (measurable_armPullCount a)
  have hm_prev : Measurable (fun p : BanditTranscript K t × (Fin K × ℝ) ↦
      (armPullCount a p.1 : ℝ≥0∞)) :=
    (measurable_from_nat.comp (measurable_armPullCount a)).comp measurable_fst
  have hm_ind : Measurable (fun p : BanditTranscript K t × (Fin K × ℝ) ↦
      (if p.2.1 = a then (1 : ℝ≥0∞) else 0)) :=
    Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
      measurable_const measurable_const
  rw [banditTranscriptLaw_succ, lintegral_map hm_cnt (banditSnocEquiv K t).measurable]
  have hsplit : (fun p : BanditTranscript K t × (Fin K × ℝ) ↦
      (armPullCount a (banditSnocEquiv K t p) : ℝ≥0∞)) =
      fun p ↦ (armPullCount a p.1 : ℝ≥0∞) + if p.2.1 = a then 1 else 0 := by
    ext ⟨h, x⟩; rw [armPullCount_snoc, Nat.cast_add]; split_ifs <;> simp
  rw [hsplit, lintegral_add_left hm_prev, Measure.lintegral_compProd hm_prev,
    Measure.lintegral_compProd hm_ind]
  congr 1
  · exact lintegral_congr fun _ ↦ by simp
  · refine lintegral_congr fun h ↦ ?_
    dsimp only
    have hm_step : Measurable (fun b : Fin K × ℝ ↦ (if b.1 = a then (1 : ℝ≥0∞) else 0)) :=
      Measurable.ite (measurable_fst (measurableSet_singleton a)) measurable_const measurable_const
    rw [banditStepKernel_apply, Measure.lintegral_compProd hm_step]
    have hinner : (fun b : Fin K ↦
        ∫⁻ _ : ℝ, (if b = a then (1 : ℝ≥0∞) else 0) ∂(banditRewardKernel ν b)) =
        ({a} : Set (Fin K)).indicator 1 := by ext b; by_cases hb : b = a <;> simp [hb]
    rw [hinner, lintegral_indicator_one (measurableSet_singleton a)]

/-- Expected pull counts across all `K` arms sum to the horizon `T`. -/
theorem sum_lintegral_armPullCount {K T : ℕ} (π : BanditPolicy K T) (ν : Fin K → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] :
    ∑ a : Fin K, (∫⁻ h, (armPullCount a h : ℝ≥0∞) ∂(banditTranscriptLaw π ν)) = (T : ℝ≥0∞) := by
  rw [← lintegral_finsetSum Finset.univ (f := fun a (h : BanditTranscript K T) ↦
    (armPullCount a h : ℝ≥0∞)) (fun a _ ↦ measurable_from_nat.comp (measurable_armPullCount a))]
  have hsum : (fun h : BanditTranscript K T ↦ ∑ a : Fin K, (armPullCount a h : ℝ≥0∞)) =
      fun _ ↦ (T : ℝ≥0∞) := by ext h; rw [← Nat.cast_sum, sum_armPullCount]
  rw [hsum, lintegral_const, measure_univ, mul_one]

/-- Adaptive arm-wise KL divergence decomposition: for any adaptive policy `π : BanditPolicy K T`
and arm reward probability measures `ν₁, ν₂ : Fin K → Measure ℝ`,
`\mathrm{KL}(\mathbb{P}^{\nu_1, \pi} \Vert \mathbb{P}^{\nu_2, \pi}) =`
`\sum_{a=1}^K \mathbb{E}^{\nu_1, \pi}[N_a(T)]\,\mathrm{KL}(\nu_1(a) \Vert \nu_2(a))`. -/
theorem klDiv_banditTranscriptLaw {K T : ℕ} (π : BanditPolicy K T)
    (ν₁ ν₂ : Fin K → Measure ℝ) [∀ a, IsProbabilityMeasure (ν₁ a)]
    [∀ a, IsProbabilityMeasure (ν₂ a)] :
    klDiv (banditTranscriptLaw π ν₁) (banditTranscriptLaw π ν₂) =
      ∑ a : Fin K,
        (∫⁻ h, (armPullCount a h : ℝ≥0∞) ∂(banditTranscriptLaw π ν₁)) * klDiv (ν₁ a) (ν₂ a) := by
  induction T with
  | zero =>
      simp only [banditTranscriptLaw_zero, klDiv_self, armPullCount_zero, CharP.cast_eq_zero,
        lintegral_const, zero_mul, Finset.sum_const_zero]
  | succ t ih =>
      let π_t : Kernel (BanditTranscript K t) (Fin K) := π.actKernel (Fin.last t)
      have : IsProbabilityMeasure (banditTranscriptLaw π.init ν₁) := inferInstance
      have : IsProbabilityMeasure (banditTranscriptLaw π.init ν₂) := inferInstance
      conv_lhs => rw [banditTranscriptLaw_succ, banditTranscriptLaw_succ]
      rw [klDiv_map_measurableEquiv _ _ (banditSnocEquiv K t),
        TauCeti.klDiv_compProd_eq_add_lintegral, ih π.init]
      have hstep : ∀ h : BanditTranscript K t,
          klDiv (banditStepKernel π_t ν₁ h) (banditStepKernel π_t ν₂ h) =
            ∑ a : Fin K, π_t h {a} * klDiv (ν₁ a) (ν₂ a) := fun h ↦ by
        rw [banditStepKernel_apply, banditStepKernel_apply, TauCeti.klDiv_compProd_right,
          lintegral_fintype]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [banditRewardKernel_apply, banditRewardKernel_apply, mul_comm]
      rw [lintegral_congr hstep, lintegral_finsetSum Finset.univ (fun a _ ↦
        (Kernel.measurable_coe π_t (measurableSet_singleton a)).mul_const _)]
      simp_rw [lintegral_mul_const _ (Kernel.measurable_coe π_t (measurableSet_singleton _)),
        lintegral_armPullCount_succ, add_mul]
      rw [Finset.sum_add_distrib]

/-! ### Gaussian bandit specialization and pseudo-regret -/

/-- Transcript law of an adaptive policy `π` under Gaussian arm rewards `𝒩(μ_a, v)`. -/
noncomputable def gaussianBanditLaw {K T : ℕ} (π : BanditPolicy K T) (μ : Fin K → ℝ)
    (v : ℝ≥0) : Measure (BanditTranscript K T) :=
  banditTranscriptLaw π (fun a ↦ gaussianReal (μ a) v)

theorem gaussianBanditLaw_def {K T : ℕ} (π : BanditPolicy K T) (μ : Fin K → ℝ) (v : ℝ≥0) :
    gaussianBanditLaw π μ v = banditTranscriptLaw π (fun a ↦ gaussianReal (μ a) v) := by rfl

instance instIsProbabilityMeasureGaussianBanditLaw {K T : ℕ} (π : BanditPolicy K T)
    (μ : Fin K → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (gaussianBanditLaw π μ v) := by
  rw [gaussianBanditLaw_def]; infer_instance

/-- For `v ≠ 0`, Gaussian bandit transcript laws under the same policy are mutually absolutely
continuous. -/
theorem gaussianBanditLaw_absolutelyContinuous {K T : ℕ} (π : BanditPolicy K T)
    (μ₁ μ₂ : Fin K → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianBanditLaw π μ₁ v ≪ gaussianBanditLaw π μ₂ v :=
  banditTranscriptLaw_absolutelyContinuous π fun a ↦
    InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal (μ₁ a) (μ₂ a) hv hv

private lemma measurable_gaussianReal_arm {K : ℕ} (v : ℝ≥0) (a : Fin K) :
    Measurable (fun μ : Fin K → ℝ ↦ gaussianReal (μ a) v) := by
  change Measurable (Function.uncurry gaussianReal ∘ fun μ : Fin K → ℝ ↦ (μ a, v))
  exact measurable_gaussianReal.comp ((measurable_pi_apply a).prodMk measurable_const)

/-- Measurability of `μ ↦ gaussianBanditLaw π μ v` on `Fin K → ℝ`. -/
theorem measurable_gaussianBanditLaw {K T : ℕ} (π : BanditPolicy K T) (v : ℝ≥0) :
    Measurable (fun μ : Fin K → ℝ ↦ gaussianBanditLaw π μ v) :=
  measurable_banditTranscriptLaw π (measurable_gaussianReal_arm v)

/-- Measurability of `μ ↦ (gaussianBanditLaw π μ v).real s` for any measurable event `s`. -/
theorem measurable_gaussianBanditLaw_real {K T : ℕ} (π : BanditPolicy K T) (v : ℝ≥0)
    {s : Set (BanditTranscript K T)} (hs : MeasurableSet s) :
    Measurable (fun μ : Fin K → ℝ ↦ (gaussianBanditLaw π μ v).real s) :=
  measurable_banditTranscriptLaw_real π (measurable_gaussianReal_arm v) hs

/-- Equal-variance adaptive KL decomposition for Gaussian bandits (`v ≠ 0`). -/
theorem klDiv_gaussianBanditLaw {K T : ℕ} (π : BanditPolicy K T) (μ₁ μ₂ : Fin K → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianBanditLaw π μ₁ v) (gaussianBanditLaw π μ₂ v) =
      ∑ a : Fin K,
        (∫⁻ h, (armPullCount a h : ℝ≥0∞) ∂(gaussianBanditLaw π μ₁ v)) *
          ENNReal.ofReal ((μ₁ a - μ₂ a) ^ 2 / (2 * (v : ℝ))) := by
  rw [gaussianBanditLaw_def, gaussianBanditLaw_def, klDiv_banditTranscriptLaw]
  simp_rw [InformationTheory.klDiv_gaussianReal_same_var _ _ hv]

/-- Bounded-mean $K$-armed bandit parameter space `[0, 1]^K`. -/
abbrev BoundedBanditMeans (K : ℕ) : Type := {μ : Fin K → ℝ // ∀ a : Fin K, μ a ∈ Icc (0 : ℝ) 1}

instance instNonemptyBoundedBanditMeans {K : ℕ} : Nonempty (BoundedBanditMeans K) :=
  ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

/-- Optimal arm mean `\mu^\star(\mu) := \max_{a \in [K]} \mu_a` for a nonempty arm set `Fin K`. -/
noncomputable def bestArmMean {K : ℕ} [NeZero K] (μ : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty μ

theorem bestArmMean_def {K : ℕ} [NeZero K] (μ : Fin K → ℝ) :
    bestArmMean μ = Finset.univ.sup' Finset.univ_nonempty μ := by rfl

/-- Every arm mean is bounded above by `bestArmMean μ`. -/
theorem le_bestArmMean {K : ℕ} [NeZero K] (μ : Fin K → ℝ) (a : Fin K) : μ a ≤ bestArmMean μ :=
  Finset.le_sup' μ (Finset.mem_univ a)

/-- `bestArmMean μ ≤ c` if and only if every arm mean satisfies `μ a ≤ c`. -/
theorem bestArmMean_le_iff {K : ℕ} [NeZero K] {μ : Fin K → ℝ} {c : ℝ} :
    bestArmMean μ ≤ c ↔ ∀ a : Fin K, μ a ≤ c := by simp [bestArmMean_def]

/-- Continuity of `μ ↦ bestArmMean μ` on `Fin K → ℝ`. -/
@[fun_prop] theorem continuous_bestArmMean {K : ℕ} [NeZero K] :
    Continuous (bestArmMean : (Fin K → ℝ) → ℝ) := by
  suffices ∀ (s : Finset (Fin K)) (hs : s.Nonempty), Continuous (fun μ : Fin K → ℝ ↦ s.sup' hs μ) by
    rw [funext bestArmMean_def]; exact this Finset.univ Finset.univ_nonempty
  intro s hs; induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_apply a
  | cons a t _ ht ih => simp_rw [Finset.sup'_cons ht]; exact (continuous_apply a).max ih

/-- Cumulative pseudo-regret `L(\mu, H_T) := \sum_{t=1}^T (\mu^\star(\mu) - \mu_{A_t})`. -/
noncomputable def banditPseudoRegret {K T : ℕ} [NeZero K] (μ : Fin K → ℝ)
    (h : BanditTranscript K T) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ t : Fin T, (bestArmMean μ - μ (h t).1))

theorem banditPseudoRegret_def {K T : ℕ} [NeZero K] (μ : Fin K → ℝ) (h : BanditTranscript K T) :
    banditPseudoRegret μ h = ENNReal.ofReal (∑ t : Fin T, (bestArmMean μ - μ (h t).1)) := by rfl

/-- Cumulative pseudo-regret loss on the bounded-mean model class `BoundedBanditMeans K`. -/
noncomputable def boundedBanditLoss {K T : ℕ} [NeZero K] (M : BoundedBanditMeans K)
    (h : BanditTranscript K T) : ℝ≥0∞ := banditPseudoRegret M.1 h

theorem boundedBanditLoss_def {K T : ℕ} [NeZero K] (M : BoundedBanditMeans K)
    (h : BanditTranscript K T) : boundedBanditLoss M h = banditPseudoRegret M.1 h := by rfl

/-- Decomposition of cumulative pseudo-regret by arm pull counts. -/
theorem banditPseudoRegret_eq_sum_armPullCount {K T : ℕ} [NeZero K] (μ : Fin K → ℝ)
    (h : BanditTranscript K T) :
    banditPseudoRegret μ h =
      ENNReal.ofReal (∑ a : Fin K, (armPullCount a h : ℝ) * (bestArmMean μ - μ a)) := by
  rw [banditPseudoRegret_def]; congr 1
  simp_rw [armPullCount_def, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]; simp

/-- Joint measurability of `(M, h) ↦ boundedBanditLoss M h`. -/
@[fun_prop] theorem measurable_uncurry_boundedBanditLoss {K T : ℕ} [NeZero K] :
    Measurable (Function.uncurry (boundedBanditLoss (K := K) (T := T))) := by
  have heq : Function.uncurry (boundedBanditLoss (K := K) (T := T)) =
      fun p : BoundedBanditMeans K × BanditTranscript K T ↦
        ENNReal.ofReal (∑ a : Fin K, (armPullCount a p.2 : ℝ) * (bestArmMean p.1.1 - p.1.1 a)) := by
    ext ⟨M, h⟩; exact banditPseudoRegret_eq_sum_armPullCount M.1 h
  rw [heq]; refine Measurable.ennreal_ofReal (Finset.measurable_sum Finset.univ fun a _ ↦ ?_)
  exact (measurable_from_nat.comp ((measurable_armPullCount a).comp measurable_snd)).mul
    ((continuous_bestArmMean.measurable.sub (measurable_pi_apply a)).comp
      (measurable_subtype_coe.comp measurable_fst))

/-- Modelwise measurability of `h ↦ boundedBanditLoss M h`. -/
@[fun_prop] theorem measurable_boundedBanditLoss {K T : ℕ} [NeZero K] (M : BoundedBanditMeans K) :
    Measurable (boundedBanditLoss M : BanditTranscript K T → ℝ≥0∞) :=
  measurable_uncurry_boundedBanditLoss.of_uncurry_left

/-- Measurability of `M ↦ (gaussianBanditLaw π M.1 v).real {h | boundedBanditLoss M h ≤ Δ}`. -/
theorem measurable_boundedBandit_real_loss_le {K T : ℕ} [NeZero K] (π : BanditPolicy K T)
    (v : ℝ≥0) (Δ : ℝ≥0∞) :
    Measurable (fun M : BoundedBanditMeans K ↦
      (gaussianBanditLaw π M.1 v).real {h | boundedBanditLoss M h ≤ Δ}) := by
  have hν : ∀ a : Fin K, Measurable (fun M : BoundedBanditMeans K ↦ gaussianReal (M.1 a) v) :=
    fun a ↦ (measurable_gaussianReal_arm v a).comp measurable_subtype_coe
  have hS : MeasurableSet {p : BoundedBanditMeans K × BanditTranscript K T |
      boundedBanditLoss p.1 p.2 ≤ Δ} :=
    measurableSet_le measurable_uncurry_boundedBanditLoss measurable_const
  simpa only [gaussianBanditLaw_def, mem_ofPred_eq] using
    measurable_banditTranscriptLaw_real_slice π hν hS

/-- For bounded arm means in `[0, 1]^K`, cumulative pseudo-regret over `T` rounds is at most `T`. -/
theorem boundedBanditLoss_le_horizon {K T : ℕ} [NeZero K] (M : BoundedBanditMeans K)
    (h : BanditTranscript K T) : boundedBanditLoss M h ≤ ENNReal.ofReal (T : ℝ) := by
  rw [boundedBanditLoss_def, banditPseudoRegret_def]; refine ENNReal.ofReal_le_ofReal ?_
  have hbest : bestArmMean M.1 ≤ 1 := bestArmMean_le_iff.mpr fun a ↦ (M.2 a).2
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun t _ ↦
    by linarith [(M.2 (h t).1).1]).trans_eq (by simp)

/-! ### Classical two-armed Gaussian bandits and minimax quantile lower bound -/

/-- Outcome law `P^{M, \pi}` for the unit-variance two-armed bounded-mean Gaussian bandit. -/
noncomputable def twoArmBanditOutcomeLaw (T : ℕ) (M : BoundedBanditMeans 2)
    (π : BanditPolicy 2 T) : Measure (BanditTranscript 2 T) := gaussianBanditLaw π M.1 1

theorem twoArmBanditOutcomeLaw_def (T : ℕ) (M : BoundedBanditMeans 2) (π : BanditPolicy 2 T) :
    twoArmBanditOutcomeLaw T M π = gaussianBanditLaw π M.1 1 := by rfl

instance instIsProbabilityMeasureTwoArmBanditOutcomeLaw (T : ℕ) (M : BoundedBanditMeans 2)
    (π : BanditPolicy 2 T) : IsProbabilityMeasure (twoArmBanditOutcomeLaw T M π) := by
  rw [twoArmBanditOutcomeLaw_def]; infer_instance

/-- Symmetric two-point hard pair `((1 / 2 + g / 2, 1 / 2 - g / 2), (1 / 2 - g / 2, 1 / 2 + g / 2))`
in `BoundedBanditMeans 2` for gap parameter `g ∈ [0, 1]`. -/
noncomputable def twoArmSymmetricPair {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    BoundedBanditMeans 2 × BoundedBanditMeans 2 :=
  (⟨fun a ↦ if a = 0 then 1 / 2 + g / 2 else 1 / 2 - g / 2,
      fun a ↦ by dsimp; split_ifs <;> constructor <;> linarith⟩,
    ⟨fun a ↦ if a = 0 then 1 / 2 - g / 2 else 1 / 2 + g / 2,
      fun a ↦ by dsimp; split_ifs <;> constructor <;> linarith⟩)

private lemma boundedBanditLoss_twoArmSymmetricPair_fst {T : ℕ} {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (h : BanditTranscript 2 T) :
    boundedBanditLoss (twoArmSymmetricPair hg0 hg1).1 h =
      ENNReal.ofReal (g * (armPullCount 1 h : ℝ)) := by
  have hbest : bestArmMean (twoArmSymmetricPair hg0 hg1).1.1 = 1 / 2 + g / 2 :=
    le_antisymm
      (bestArmMean_le_iff.mpr fun a ↦ by dsimp [twoArmSymmetricPair]; split_ifs <;> linarith)
      (le_bestArmMean (twoArmSymmetricPair hg0 hg1).1.1 0)
  rw [boundedBanditLoss_def, banditPseudoRegret_eq_sum_armPullCount, Fin.sum_univ_two, hbest]
  congr 1; dsimp [twoArmSymmetricPair]; norm_num; ring

private lemma boundedBanditLoss_twoArmSymmetricPair_snd {T : ℕ} {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (h : BanditTranscript 2 T) :
    boundedBanditLoss (twoArmSymmetricPair hg0 hg1).2 h =
      ENNReal.ofReal (g * (armPullCount 0 h : ℝ)) := by
  have h1 := le_bestArmMean (twoArmSymmetricPair hg0 hg1).2.1 1
  dsimp [twoArmSymmetricPair] at h1; norm_num at h1
  have hbest : bestArmMean (twoArmSymmetricPair hg0 hg1).2.1 = 1 / 2 + g / 2 :=
    le_antisymm
      (bestArmMean_le_iff.mpr fun a ↦ by dsimp [twoArmSymmetricPair]; split_ifs <;> linarith) h1
  rw [boundedBanditLoss_def, banditPseudoRegret_eq_sum_armPullCount, Fin.sum_univ_two, hbest]
  congr 1; dsimp [twoArmSymmetricPair]; norm_num; ring

/-- Exact two-point pseudo-regret identity `L(M₁, h) + L(M₂, h) = g T` on `twoArmSymmetricPair`. -/
theorem boundedBanditLoss_add_twoArmSymmetricPair {T : ℕ} {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (h : BanditTranscript 2 T) :
    boundedBanditLoss (twoArmSymmetricPair hg0 hg1).1 h +
        boundedBanditLoss (twoArmSymmetricPair hg0 hg1).2 h =
      ENNReal.ofReal (g * (T : ℝ)) := by
  rw [boundedBanditLoss_twoArmSymmetricPair_fst hg0 hg1 h,
    boundedBanditLoss_twoArmSymmetricPair_snd hg0 hg1 h,
    ← ENNReal.ofReal_add (mul_nonneg hg0 (Nat.cast_nonneg _)) (mul_nonneg hg0 (Nat.cast_nonneg _))]
  congr 1
  have hsum : (armPullCount (0 : Fin 2) h : ℝ) + (armPullCount (1 : Fin 2) h : ℝ) = (T : ℝ) := by
    exact_mod_cast (Fin.sum_univ_two fun a ↦ armPullCount a h).symm.trans (sum_armPullCount h)
  calc g * (armPullCount 1 h : ℝ) + g * (armPullCount 0 h : ℝ)
      = g * ((armPullCount 0 h : ℝ) + (armPullCount 1 h : ℝ)) := by ring
    _ = g * (T : ℝ) := by rw [hsum]

/-- Policy-independent transcript KL divergence `g^2 T / (2 v)` on `twoArmSymmetricPair`. -/
theorem klDiv_gaussianBanditLaw_twoArmSymmetricPair {T : ℕ} (π : BanditPolicy 2 T)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianBanditLaw π (twoArmSymmetricPair hg0 hg1).1.1 v)
        (gaussianBanditLaw π (twoArmSymmetricPair hg0 hg1).2.1 v) =
      ENNReal.ofReal (g ^ 2 * (T : ℝ) / (2 * (v : ℝ))) := by
  rw [klDiv_gaussianBanditLaw π _ _ hv]
  have hdiff : ∀ a : Fin 2,
      ((twoArmSymmetricPair hg0 hg1).1.1 a - (twoArmSymmetricPair hg0 hg1).2.1 a) ^ 2 = g ^ 2 :=
    fun a ↦ by dsimp [twoArmSymmetricPair]; split_ifs <;> ring
  simp_rw [hdiff]
  rw [← Finset.sum_mul, gaussianBanditLaw_def, sum_lintegral_armPullCount,
    ← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
  congr 1; ring

/-- Unit-variance transcript KL divergence `g^2 T / 2` on `twoArmSymmetricPair`. -/
theorem klDiv_gaussianBanditLaw_twoArmSymmetricPair_one {T : ℕ} (π : BanditPolicy 2 T)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    klDiv (gaussianBanditLaw π (twoArmSymmetricPair hg0 hg1).1.1 1)
        (gaussianBanditLaw π (twoArmSymmetricPair hg0 hg1).2.1 1) =
      ENNReal.ofReal (g ^ 2 * (T : ℝ) / 2) := by
  simpa using klDiv_gaussianBanditLaw_twoArmSymmetricPair π hg0 hg1 one_ne_zero

/-- General-variance minimax quantile lower bound for two-armed bounded-mean Gaussian bandits with
reward variance `v ≠ 0` (`0 < T`, `\delta \in (0, 1 / 2)`). -/
theorem two_armed_gaussian_bandit_minimax_quantile_var {T : ℕ} (hT : 0 < T)
    {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (((T : ℝ) / 2) * min 1 √(2 * (v : ℝ) * lecamLogBound δ / (T : ℝ))) ≤
        lowerMinimaxQuantile (fun (M : BoundedBanditMeans 2) (π : BanditPolicy 2 T) ↦
          gaussianBanditLaw π M.1 v) boundedBanditLoss δ ∧
      ENNReal.ofReal (((T : ℝ) / 2) * min 1 √(2 * (v : ℝ) * lecamLogBound δ / (T : ℝ))) ≤
        strictMinimaxQuantile (fun (M : BoundedBanditMeans 2) (π : BanditPolicy 2 T) ↦
          gaussianBanditLaw π M.1 v) boundedBanditLoss δ := by
  set P : BoundedBanditMeans 2 → BanditPolicy 2 T → Measure (BanditTranscript 2 T) :=
    fun M π ↦ gaussianBanditLaw π M.1 v
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hΛ_pos : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  set B : ℝ := min 1 √(2 * (v : ℝ) * lecamLogBound δ / (T : ℝ))
  have hB_pos : 0 < B := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hB_le_one : B ≤ 1 := min_le_left _ _
  have hlower : ENNReal.ofReal (((T : ℝ) / 2) * B) ≤
      lowerMinimaxQuantile P boundedBanditLoss δ := by
    refine ofReal_le_of_forall_one_sub_mul_le (by positivity) fun η hη ↦ ?_
    set g : ℝ := (1 - η) * B
    have hg0 : 0 ≤ g := mul_nonneg (sub_nonneg.mpr hη.2.le) hB_pos.le
    have hg1 : g ≤ 1 := by nlinarith [hη.1, hB_pos, hB_le_one]
    set pair := twoArmSymmetricPair hg0 hg1
    have hsep : ∀ h : BanditTranscript 2 T,
        ENNReal.ofReal (2 * ((1 - η) * (((T : ℝ) / 2) * B))) ≤
          boundedBanditLoss pair.1 h + boundedBanditLoss pair.2 h := fun h ↦ by
      rw [boundedBanditLoss_add_twoArmSymmetricPair hg0 hg1 h]
      exact ENNReal.ofReal_le_ofReal (by dsimp [g]; linarith)
    have hg_lt_sqrt : g < √(2 * (v : ℝ) * lecamLogBound δ / (T : ℝ)) :=
      (show g < B by dsimp [g]; nlinarith [hη.1, hB_pos]).trans_le (min_le_right _ _)
    have hg_sq : g ^ 2 < 2 * (v : ℝ) * lecamLogBound δ / (T : ℝ) := by
      have hsq : g ^ 2 < (√(2 * (v : ℝ) * lecamLogBound δ / (T : ℝ))) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg hg0, abs_of_nonneg (Real.sqrt_nonneg _)])
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hkl_real : g ^ 2 * (T : ℝ) / (2 * (v : ℝ)) < lecamLogBound δ := by
      have hmul : g ^ 2 * (T : ℝ) < 2 * (v : ℝ) * lecamLogBound δ := (lt_div_iff₀ hT_pos).mp hg_sq
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hkl : (⨆ π : BanditPolicy 2 T, klDiv (P pair.1 π) (P pair.2 π)) <
        ENNReal.ofReal (lecamLogBound δ) :=
      lt_of_le_of_lt (iSup_le fun π ↦ (klDiv_gaussianBanditLaw_twoArmSymmetricPair π hg0 hg1 hv).le)
        ((ENNReal.ofReal_lt_ofReal_iff hΛ_pos).mpr hkl_real)
    exact (hp_interactive_lecam_kl P measurable_boundedBanditLoss hδ hsep hkl).1
  exact ⟨hlower, hlower.trans (lowerMinimaxQuantile_le_strictMinimaxQuantile P boundedBanditLoss δ)⟩

/-- Minimax quantile lower bound for unit-variance two-armed Gaussian bandits with bounded means in
`[0, 1]`: for `0 < T` and `\delta \in (0, 1 / 2)`, both `\mathfrak{M}_{-}(\delta)` and
`\mathfrak{M}(\delta)` are at least `(T / 2) \min(1, \sqrt{2 \Lambda_\delta / T})`. -/
theorem two_armed_gaussian_bandit_minimax_quantile {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (((T : ℝ) / 2) * min 1 √(2 * lecamLogBound δ / (T : ℝ))) ≤
        lowerMinimaxQuantile (twoArmBanditOutcomeLaw T) boundedBanditLoss δ ∧
      ENNReal.ofReal (((T : ℝ) / 2) * min 1 √(2 * lecamLogBound δ / (T : ℝ))) ≤
        strictMinimaxQuantile (twoArmBanditOutcomeLaw T) boundedBanditLoss δ := by
  have hlaw : twoArmBanditOutcomeLaw T = fun M π ↦ gaussianBanditLaw π M.1 1 :=
    funext₂ (twoArmBanditOutcomeLaw_def T)
  have h := two_armed_gaussian_bandit_minimax_quantile_var hT one_ne_zero hδ
  rw [NNReal.coe_one, mul_one] at h; rwa [hlaw]

/-- Moderate-confidence regime `\Lambda_\delta \le T / 2` for two-armed bounded-mean Gaussian
bandits: both `\mathfrak{M}_{-}(\delta)` and `\mathfrak{M}(\delta)` are at least
`\sqrt{(T / 2) \Lambda_\delta}`. -/
theorem two_armed_gaussian_bandit_minimax_quantile_of_le {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hle : lecamLogBound δ ≤ (T : ℝ) / 2) :
    ENNReal.ofReal √(((T : ℝ) / 2) * lecamLogBound δ) ≤
        lowerMinimaxQuantile (twoArmBanditOutcomeLaw T) boundedBanditLoss δ ∧
      ENNReal.ofReal √(((T : ℝ) / 2) * lecamLogBound δ) ≤
        strictMinimaxQuantile (twoArmBanditOutcomeLaw T) boundedBanditLoss δ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmin : min 1 √(2 * lecamLogBound δ / (T : ℝ)) = √(2 * lecamLogBound δ / (T : ℝ)) :=
    min_eq_right (Real.sqrt_le_one.mpr ((div_le_one hT_pos).mpr (by linarith)))
  have hprod : ((T : ℝ) / 2) * √(2 * lecamLogBound δ / (T : ℝ)) =
      √(((T : ℝ) / 2) * lecamLogBound δ) := by
    have hsq : (((T : ℝ) / 2) ^ 2) * (2 * lecamLogBound δ / (T : ℝ)) =
        ((T : ℝ) / 2) * lecamLogBound δ := by field_simp [hT_pos.ne']
    conv_lhs =>
      rw [← Real.sqrt_sq (show 0 ≤ (T : ℝ) / 2 by positivity), ← Real.sqrt_mul (sq_nonneg _), hsq]
  have h := two_armed_gaussian_bandit_minimax_quantile hT hδ
  rwa [hmin, hprod] at h

/-- Intended-domain non-vacuity and finiteness check for two-armed bounded-mean Gaussian bandits:
for `0 < T` and `\delta \in (0, 1 / 2)`, `0 < \mathfrak{M}_{-}(\delta)` and
`\mathfrak{M}(\delta) \le T`. -/
theorem two_armed_gaussian_bandit_nonvacuous {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < lowerMinimaxQuantile (twoArmBanditOutcomeLaw T) boundedBanditLoss δ ∧
      strictMinimaxQuantile (twoArmBanditOutcomeLaw T) boundedBanditLoss δ ≤
        ENNReal.ofReal (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hΛ_pos : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  have hpos : 0 < ENNReal.ofReal (((T : ℝ) / 2) * min 1 √(2 * lecamLogBound δ / (T : ℝ))) :=
    ENNReal.ofReal_pos.mpr
      (mul_pos (by positivity) (lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))))
  refine ⟨hpos.trans_le (two_armed_gaussian_bandit_minimax_quantile hT hδ).1, ?_⟩
  refine (strictMinimaxQuantile_le_iSup (twoArmBanditOutcomeLaw T) boundedBanditLoss δ
    (BanditPolicy.constArm T 0)).trans (iSup_le fun M ↦ ?_)
  refine lossQuantile_le_of_measure_le (r := ENNReal.ofReal (T : ℝ)) ?_
  have hempty : {h : BanditTranscript 2 T | ENNReal.ofReal (T : ℝ) < boundedBanditLoss M h} = ∅ :=
    eq_empty_of_forall_notMem fun h hh ↦ hh.not_ge (boundedBanditLoss_le_horizon M h)
  rw [hempty]; simp

end Papers.arxiv_2606_23096
