module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Papers.arxiv_2603_20135.BettingDefs

/-!
# Offline Training, Minimax Policy Classes, Distribution Shift, and Change-Point Definitions

Joint offline-online product laws and filtrations, classifier-based sequential hypothesis testing
policy classes, empirical risk minimization (ERM) margin maximizers, minimax KL suboptimality and
two-point capacity gaps, KL and total-variation distribution-shift neighborhoods, and sequential
change-point detection (SCD) candidate e-processes and stopping rules from Sections 2, 3.2, 4.1,
and 4.2 of Chia-Yu Hsu and Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential
Hypothesis Testing* (`arXiv:2603.20135v1`).

## Main declarations

* Joint product laws, filtrations, policy classes, and minimax quantities:
  `Papers.arxiv_2603_20135.offlineMeasure`, `Papers.arxiv_2603_20135.offlineOnlineMeasure`,
  `Papers.arxiv_2603_20135.jointFiltration`,
  `Papers.arxiv_2603_20135.classifierJointFiltration`,
  `Papers.arxiv_2603_20135.IsClassifierSeqTest`,
  `Papers.arxiv_2603_20135.IsLevelAlphaPowerOne`,
  `Papers.arxiv_2603_20135.uniformlyAchievableTests`,
  `Papers.arxiv_2603_20135.minimaxTailError`,
  `Papers.arxiv_2603_20135.optimalClassifierKL`,
  `Papers.arxiv_2603_20135.classifierKLSuboptimality`,
  `Papers.arxiv_2603_20135.twoPointCapacityGap`.
* Offline ERM and VC set families:
  `Papers.arxiv_2603_20135.IsCountablyApproximatedClass`,
  `Papers.arxiv_2603_20135.labelPreimageFamily`,
  `Papers.arxiv_2603_20135.empiricalConfusionProb`,
  `Papers.arxiv_2603_20135.empiricalSeparabilityGap`,
  `Papers.arxiv_2603_20135.IsERMClassifier`,
  `Papers.arxiv_2603_20135.exists_isERMClassifier`.
* Distribution-shift neighborhoods and sequential change-point detection:
  `Papers.arxiv_2603_20135.klMismatchSet`, `Papers.arxiv_2603_20135.tvMismatchSet`,
  `Papers.arxiv_2603_20135.changePointMeasure`,
  `Papers.arxiv_2603_20135.candidateLocalWealthProcess`,
  `Papers.arxiv_2603_20135.candidateGlobalWealthProcess`,
  `Papers.arxiv_2603_20135.scdEDetector`, `Papers.arxiv_2603_20135.scdLocalStoppingTime`,
  `Papers.arxiv_2603_20135.scdGlobalStoppingTime`.

## Source correspondence

* Section 2: `offlineMeasure`, `offlineOnlineMeasure`,
  `jointFiltration`, `IsClassifierSeqTest`, `IsLevelAlphaPowerOne`.
* Section 3.2:
  `IsCountablyApproximatedClass`, `labelPreimageFamily`, `empiricalConfusionProb`,
  `empiricalSeparabilityGap`, `IsERMClassifier`, `exists_isERMClassifier`,
  `classifierJointFiltration`, `uniformlyAchievableTests`, `minimaxTailError`,
  `optimalClassifierKL`, `classifierKLSuboptimality`, `twoPointCapacityGap`.
* Section 4.1 and Section 4.2: `klMismatchSet`, `tvMismatchSet`, `changePointMeasure`,
  `candidateLocalWealthProcess`, `candidateGlobalWealthProcess`, `scdEDetector`,
  `scdLocalStoppingTime`, `scdGlobalStoppingTime`.

## Formalization Notes

* In Section 4.2 (`arXiv:2603.20135v1`), the display for $W_n^{(k)}$ writes the global plug-in
  estimate $\hat{j}_t$, whereas the prose description of initializing a new power-one test in every
  round and the post-change independence argument in Appendix G treat the candidate started at $k$
  as depending only on observations from $k$ onward. Both formulations are formalized via
  `candidateGlobalWealthProcess` (`scdGlobalStoppingTime`) and `candidateLocalWealthProcess`
  (`scdLocalStoppingTime`).
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Joint filtrations and offline-online product measures -/

/-- Natural joint filtration $\mathcal{F}_n = \sigma(T, X_0, \ldots, X_{n-1})$ on
`(Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)`. -/
def jointFiltration (𝒳 : Type*) [MeasurableSpace 𝒳] (L N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳))) where
  seq n := MeasurableSpace.comap Prod.fst inferInstance ⊔
    ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap
      (fun p : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) ↦ p.2 k) inferInstance
  mono' _ _ hmn := sup_le_sup_left (biSup_mono fun _ hk ↦ hk.trans_le hmn) _
  le' _ := sup_le measurable_fst.comap_le
    (iSup₂_le fun k _ ↦ ((measurable_pi_apply k).comp measurable_snd).comap_le)
theorem jointFiltration_def (𝒳 : Type*) [MeasurableSpace 𝒳] (L N : ℕ) (n : ℕ) :
    jointFiltration 𝒳 L N n = MeasurableSpace.comap Prod.fst inferInstance ⊔
      ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap
        (fun p : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) ↦ p.2 k) inferInstance := rfl
@[simp, grind =] theorem jointFiltration_zero (𝒳 : Type*) [MeasurableSpace 𝒳] (L N : ℕ) :
    jointFiltration 𝒳 L N 0 = MeasurableSpace.comap Prod.fst inferInstance := by
  simp [jointFiltration_def]

section OfflineAndJointMeasures
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

/-- Joint offline training dataset measure $\bigotimes_{\theta=0}^L P_\theta^{\otimes N}$. -/
noncomputable def offlineMeasure (P : Fin (L + 1) → Measure 𝒳) (N : ℕ) :
    Measure (Fin (L + 1) → Fin N → 𝒳) :=
  Measure.pi fun θ : Fin (L + 1) ↦ Measure.pi fun _ : Fin N ↦ P θ
theorem offlineMeasure_def (P : Fin (L + 1) → Measure 𝒳) (N : ℕ) :
    offlineMeasure P N = Measure.pi fun θ : Fin (L + 1) ↦ Measure.pi fun _ : Fin N ↦ P θ := rfl
/-- `offlineMeasure P N` is a probability measure when all `P θ` are probability measures. -/
instance instIsProbabilityMeasureOfflineMeasure (P : Fin (L + 1) → Measure 𝒳) (N : ℕ)
    [∀ θ, IsProbabilityMeasure (P θ)] : IsProbabilityMeasure (offlineMeasure P N) := by
  rw [offlineMeasure_def]; infer_instance

/-- Joint offline-online probability measure $\mathbb{P}_{\mathbf{P}, \theta}$ on
`(Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)`. -/
noncomputable def offlineOnlineMeasure (P : Fin (L + 1) → Measure 𝒳) (N : ℕ) (θ : Fin (L + 1)) :
    Measure ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) :=
  (offlineMeasure P N).prod (onlineMeasure P θ)
theorem offlineOnlineMeasure_def (P : Fin (L + 1) → Measure 𝒳) (N : ℕ) (θ : Fin (L + 1)) :
    offlineOnlineMeasure P N θ = (offlineMeasure P N).prod (onlineMeasure P θ) := rfl
/-- `offlineOnlineMeasure P N θ` is a probability measure when all `P θ'` are probability
measures. -/
instance instIsProbabilityMeasureOfflineOnlineMeasure (P : Fin (L + 1) → Measure 𝒳) (N : ℕ)
    (θ : Fin (L + 1)) [∀ θ', IsProbabilityMeasure (P θ')] :
    IsProbabilityMeasure (offlineOnlineMeasure P N θ) := by
  rw [offlineOnlineMeasure_def]; infer_instance

/-- Classifier-output joint filtration $\tilde{\mathcal{F}}_n = \sigma(T, \phi(T)(X_0), \ldots,
\phi(T)(X_{n-1}))$ induced by a measurable learning policy $\phi$. -/
def classifierJointFiltration {N : ℕ} (φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1))
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) :
    Filtration ℕ (inferInstance : MeasurableSpace ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳))) where
  seq n := MeasurableSpace.comap Prod.fst inferInstance ⊔
    ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap
      (fun p : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) ↦ φ p.1 (p.2 k)) inferInstance
  mono' _ _ hmn := sup_le_sup_left (biSup_mono fun _ hk ↦ hk.trans_le hmn) _
  le' _ := sup_le measurable_fst.comap_le (iSup₂_le fun k _ ↦
    (hφ.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))).comap_le)
theorem classifierJointFiltration_def {N : ℕ} (φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1))
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) (n : ℕ) :
    classifierJointFiltration φ hφ n = MeasurableSpace.comap Prod.fst inferInstance ⊔
      ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap
        (fun p : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) ↦ φ p.1 (p.2 k)) inferInstance := rfl
@[simp, grind =] theorem classifierJointFiltration_zero {N : ℕ}
    (φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1))
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) :
    classifierJointFiltration φ hφ 0 = MeasurableSpace.comap Prod.fst inferInstance := by
  simp [classifierJointFiltration_def]

/-- `classifierJointFiltration φ hφ` is coarser than `jointFiltration 𝒳 L N`. -/
theorem classifierJointFiltration_le_jointFiltration {N : ℕ}
    (φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1))
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) :
    classifierJointFiltration φ hφ ≤ jointFiltration 𝒳 L N := fun n ↦
  sup_le le_sup_left (iSup₂_le fun k hk ↦ by
    have h1 : Measurable[jointFiltration 𝒳 L N n]
        (Prod.fst : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) → _) :=
      (comap_measurable Prod.fst).mono le_sup_left le_rfl
    have h2 : Measurable[jointFiltration 𝒳 L N n]
        (fun p : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) ↦ p.2 k) :=
      (comap_measurable _).mono (le_sup_of_le_right (le_iSup₂_of_le k hk le_rfl)) le_rfl
    exact (hφ.comp (h1.prodMk h2)).comap_le)
end OfflineAndJointMeasures

/-! ### Sequential policy classes, minimax tail error, and classifier KL capacity -/

section PoliciesAndMinimax
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L N : ℕ}

/-- Overall classifier-based sequential test $\pi = (\phi, \tau)$: $\phi(T) \in \mathcal{G}$ for
all $T$, $\phi$ is jointly measurable, and $\tau$ is a `classifierJointFiltration`-stopping time. -/
def IsClassifierSeqTest (𝒢 : Set (𝒳 → Fin (L + 1)))
    (π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)) : Prop :=
  (∀ T, π.1 T ∈ 𝒢) ∧
    ∃ hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ π.1 p.1 p.2),
      IsStoppingTime (classifierJointFiltration π.1 hφ) π.2
theorem isClassifierSeqTest_def (𝒢 : Set (𝒳 → Fin (L + 1)))
    (π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)) :
    IsClassifierSeqTest 𝒢 π = ((∀ T, π.1 T ∈ 𝒢) ∧
      ∃ hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ π.1 p.1 p.2),
        IsStoppingTime (classifierJointFiltration π.1 hφ) π.2) := rfl
@[grind =] theorem isClassifierSeqTest_iff {𝒢 : Set (𝒳 → Fin (L + 1))}
    {π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)} :
    IsClassifierSeqTest 𝒢 π ↔ (∀ T, π.1 T ∈ 𝒢) ∧
      ∃ hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ π.1 p.1 p.2),
        IsStoppingTime (classifierJointFiltration π.1 hφ) π.2 := Iff.rfl

/-- Every classifier-based sequential test's stopping rule is a `jointFiltration` stopping time. -/
theorem IsClassifierSeqTest.isStoppingTime_jointFiltration {𝒢 : Set (𝒳 → Fin (L + 1))}
    {π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)} (hπ : IsClassifierSeqTest 𝒢 π) :
    IsStoppingTime (jointFiltration 𝒳 L N) π.2 :=
  let ⟨_, hφ, hτ⟩ := hπ; fun n ↦ classifierJointFiltration_le_jointFiltration π.1 hφ n _ (hτ n)

/-- Level-$\alpha$ power-one criterion under tuple $P$: type-I stopping probability at most $\alpha$
under $P_0$ and finite-time stopping probability $1$ under every alternative $P_\theta$
($\theta \neq 0$). -/
def IsLevelAlphaPowerOne (P : Fin (L + 1) → Measure 𝒳) (α : ℝ)
    (τ : ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ) : Prop :=
  (offlineOnlineMeasure P N 0).real {ω | τ ω < ⊤} ≤ α ∧
    ∀ θ : Fin (L + 1), θ ≠ 0 → (offlineOnlineMeasure P N θ).real {ω | τ ω < ⊤} = 1
theorem isLevelAlphaPowerOne_def (P : Fin (L + 1) → Measure 𝒳) (α : ℝ)
    (τ : ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ) :
    IsLevelAlphaPowerOne P α τ = ((offlineOnlineMeasure P N 0).real {ω | τ ω < ⊤} ≤ α ∧
      ∀ θ : Fin (L + 1), θ ≠ 0 → (offlineOnlineMeasure P N θ).real {ω | τ ω < ⊤} = 1) := rfl
@[grind =] theorem isLevelAlphaPowerOne_iff {P : Fin (L + 1) → Measure 𝒳} {α : ℝ}
    {τ : ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ} :
    IsLevelAlphaPowerOne P α τ ↔ (offlineOnlineMeasure P N 0).real {ω | τ ω < ⊤} ≤ α ∧
      ∀ θ : Fin (L + 1), θ ≠ 0 → (offlineOnlineMeasure P N θ).real {ω | τ ω < ⊤} = 1 := Iff.rfl

/-- Uniformly achievable policy class $\Pi_\alpha(\mathcal{P})$ of classifier-based sequential
tests satisfying `IsLevelAlphaPowerOne` across all $P \in \mathcal{P}$. -/
def uniformlyAchievableTests (𝒢 : Set (𝒳 → Fin (L + 1))) (Pset : Set (Fin (L + 1) → Measure 𝒳))
    (α : ℝ) : Set (((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)) :=
  {π | IsClassifierSeqTest 𝒢 π ∧ ∀ P ∈ Pset, IsLevelAlphaPowerOne P α π.2}
theorem uniformlyAchievableTests_def (𝒢 : Set (𝒳 → Fin (L + 1)))
    (Pset : Set (Fin (L + 1) → Measure 𝒳)) (α : ℝ) :
    uniformlyAchievableTests (N := N) 𝒢 Pset α =
      {π | IsClassifierSeqTest 𝒢 π ∧ ∀ P ∈ Pset, IsLevelAlphaPowerOne P α π.2} := rfl
@[simp, grind =] theorem mem_uniformlyAchievableTests_iff {𝒢 : Set (𝒳 → Fin (L + 1))}
    {Pset : Set (Fin (L + 1) → Measure 𝒳)} {α : ℝ}
    {π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)} :
    π ∈ uniformlyAchievableTests 𝒢 Pset α ↔
      IsClassifierSeqTest 𝒢 π ∧ ∀ P ∈ Pset, IsLevelAlphaPowerOne P α π.2 := Iff.rfl

/-- On any nonempty family `Pset` of probability-measure tuples, membership in
`uniformlyAchievableTests 𝒢 Pset α` is equivalent to $\sup_{P} \mathbb{P}_{P, 0}(\tau < \infty)
\le \alpha$ and $\inf_{P} \mathbb{P}_{P, \theta}(\tau < \infty) = 1$ for all $\theta \neq 0$. -/
theorem mem_uniformlyAchievableTests_iff_sSup_sInf {𝒢 : Set (𝒳 → Fin (L + 1))}
    {Pset : Set (Fin (L + 1) → Measure 𝒳)} (hne : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, ∀ θ, IsProbabilityMeasure (P θ)) {α : ℝ}
    {π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)} :
    π ∈ uniformlyAchievableTests 𝒢 Pset α ↔ IsClassifierSeqTest 𝒢 π ∧
      sSup ((fun P ↦ (offlineOnlineMeasure P N 0).real {ω | π.2 ω < ⊤}) '' Pset) ≤ α ∧
      ∀ θ : Fin (L + 1), θ ≠ 0 →
        sInf ((fun P ↦ (offlineOnlineMeasure P N θ).real {ω | π.2 ω < ⊤}) '' Pset) = 1 := by
  have hle1 (P) (hP : P ∈ Pset) (θ) : (offlineOnlineMeasure P N θ).real {ω | π.2 ω < ⊤} ≤ 1 := by
    have := hprob P hP; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hbddA (θ) :
      BddAbove ((fun P ↦ (offlineOnlineMeasure P N θ).real {ω | π.2 ω < ⊤}) '' Pset) :=
    ⟨1, by rintro _ ⟨P, hP, rfl⟩; exact hle1 P hP θ⟩
  have hbddB (θ) :
      BddBelow ((fun P ↦ (offlineOnlineMeasure P N θ).real {ω | π.2 ω < ⊤}) '' Pset) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
  obtain ⟨P₀, hP₀⟩ := hne
  have himg (θ) :
      ((fun P ↦ (offlineOnlineMeasure P N θ).real {ω | π.2 ω < ⊤}) '' Pset).Nonempty :=
    ⟨_, P₀, hP₀, rfl⟩
  rw [mem_uniformlyAchievableTests_iff]; refine and_congr_right fun _ ↦ ?_
  rw [csSup_le_iff (hbddA 0) (himg 0)]
  refine ⟨fun h ↦ ⟨by rintro _ ⟨P, hP, rfl⟩; exact (h P hP).1, fun θ hθ ↦ ?_⟩,
    fun ⟨h0, h1⟩ P hP ↦ ⟨h0 _ ⟨P, hP, rfl⟩, fun θ hθ ↦ le_antisymm (hle1 P hP θ)
      ((h1 θ hθ).symm.trans_le (csInf_le (hbddB θ) ⟨P, hP, rfl⟩))⟩⟩
  refine le_antisymm ((csInf_le (hbddB θ) ⟨P₀, hP₀, rfl⟩).trans_eq ((h P₀ hP₀).2 θ hθ))
    (le_csInf (himg θ) ?_)
  rintro _ ⟨P, hP, rfl⟩; exact ((h P hP).2 θ hθ).ge

/-- Minimax tail stopping error $\Psi$ at alternative $\theta$ and horizon $n$. -/
noncomputable def minimaxTailError (𝒢 : Set (𝒳 → Fin (L + 1)))
    (Pset : Set (Fin (L + 1) → Measure 𝒳)) (α : ℝ) (θ : Fin (L + 1)) (n : ℕ) : ℝ :=
  sInf ((fun π ↦ sSup ((fun P ↦
    (offlineOnlineMeasure P N θ).real {ω | (n : WithTop ℕ) < π.2 ω}) '' Pset)) ''
    uniformlyAchievableTests (N := N) 𝒢 Pset α)
theorem minimaxTailError_def (𝒢 : Set (𝒳 → Fin (L + 1))) (Pset : Set (Fin (L + 1) → Measure 𝒳))
    (α : ℝ) (θ : Fin (L + 1)) (n : ℕ) : minimaxTailError (N := N) 𝒢 Pset α θ n =
      sInf ((fun π ↦ sSup ((fun P ↦
        (offlineOnlineMeasure P N θ).real {ω | (n : WithTop ℕ) < π.2 ω}) '' Pset)) ''
        uniformlyAchievableTests (N := N) 𝒢 Pset α) := rfl

/-- Optimal pushforward KL divergence $D^*(\mathbf{P})$ over $g \in \mathcal{G}$. -/
noncomputable def optimalClassifierKL (𝒢 : Set (𝒳 → Fin (L + 1))) (P : Fin (L + 1) → Measure 𝒳)
    (θ : Fin (L + 1)) : ℝ :=
  sSup ((fun g ↦ (klDiv (confusionMeasure P g 0) (confusionMeasure P g θ)).toReal) '' 𝒢)
theorem optimalClassifierKL_def (𝒢 : Set (𝒳 → Fin (L + 1))) (P : Fin (L + 1) → Measure 𝒳)
    (θ : Fin (L + 1)) : optimalClassifierKL 𝒢 P θ =
      sSup ((fun g ↦ (klDiv (confusionMeasure P g 0) (confusionMeasure P g θ)).toReal) '' 𝒢) := rfl

/-- Pushforward KL suboptimality $\mathcal{R}(g, \mathbf{P})$ relative to `optimalClassifierKL`. -/
noncomputable def classifierKLSuboptimality (𝒢 : Set (𝒳 → Fin (L + 1)))
    (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1)) (g : 𝒳 → Fin (L + 1)) : ℝ :=
  optimalClassifierKL 𝒢 P θ - (klDiv (confusionMeasure P g 0) (confusionMeasure P g θ)).toReal
theorem classifierKLSuboptimality_def (𝒢 : Set (𝒳 → Fin (L + 1))) (P : Fin (L + 1) → Measure 𝒳)
    (θ : Fin (L + 1)) (g : 𝒳 → Fin (L + 1)) : classifierKLSuboptimality 𝒢 P θ g =
      optimalClassifierKL 𝒢 P θ -
        (klDiv (confusionMeasure P g 0) (confusionMeasure P g θ)).toReal := rfl

/-- Two-point aggregate suboptimality gap $\mathcal{R}_{\nu_0, \nu_1}$ across $P_0$ and $P_1$. -/
noncomputable def twoPointCapacityGap (𝒢 : Set (𝒳 → Fin (L + 1)))
    (P₀ P₁ : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1)) : ℝ :=
  sInf ((fun g ↦ classifierKLSuboptimality 𝒢 P₀ θ g + classifierKLSuboptimality 𝒢 P₁ θ g) '' 𝒢)
theorem twoPointCapacityGap_def (𝒢 : Set (𝒳 → Fin (L + 1))) (P₀ P₁ : Fin (L + 1) → Measure 𝒳)
    (θ : Fin (L + 1)) : twoPointCapacityGap 𝒢 P₀ P₁ θ = sInf ((fun g ↦
      classifierKLSuboptimality 𝒢 P₀ θ g + classifierKLSuboptimality 𝒢 P₁ θ g) '' 𝒢) := rfl
end PoliciesAndMinimax

/-! ### Offline empirical risk minimization and VC preimage families -/

section OfflineERM
variable {𝒳 : Type*} {L N : ℕ}

/-- Pointwise-measurable (countably approximated) discrete-output hypothesis class: there exists a
countable subclass $\mathcal{G}_0 \subseteq \mathcal{G}$ such that every $g \in \mathcal{G}$ is the
pointwise eventual limit of a sequence in $\mathcal{G}_0$. -/
def IsCountablyApproximatedClass {β : Type*} (𝒢 : Set (𝒳 → β)) : Prop :=
  ∃ 𝒢₀ : Set (𝒳 → β), 𝒢₀ ⊆ 𝒢 ∧ 𝒢₀.Countable ∧
    ∀ g ∈ 𝒢, ∃ u : ℕ → 𝒳 → β, (∀ k, u k ∈ 𝒢₀) ∧ ∀ x, ∀ᶠ k in atTop, u k x = g x
theorem isCountablyApproximatedClass_def {β : Type*} (𝒢 : Set (𝒳 → β)) :
    IsCountablyApproximatedClass 𝒢 =
      (∃ 𝒢₀ : Set (𝒳 → β), 𝒢₀ ⊆ 𝒢 ∧ 𝒢₀.Countable ∧
        ∀ g ∈ 𝒢, ∃ u : ℕ → 𝒳 → β, (∀ k, u k ∈ 𝒢₀) ∧ ∀ x, ∀ᶠ k in atTop, u k x = g x) := rfl
@[grind =] theorem isCountablyApproximatedClass_iff {β : Type*} {𝒢 : Set (𝒳 → β)} :
    IsCountablyApproximatedClass 𝒢 ↔
      ∃ 𝒢₀ : Set (𝒳 → β), 𝒢₀ ⊆ 𝒢 ∧ 𝒢₀.Countable ∧
        ∀ g ∈ 𝒢, ∃ u : ℕ → 𝒳 → β, (∀ k, u k ∈ 𝒢₀) ∧ ∀ x, ∀ᶠ k in atTop, u k x = g x := Iff.rfl

/-- Every countable classifier family is countably approximated by itself. -/
theorem IsCountablyApproximatedClass.of_countable {β : Type*} {𝒢 : Set (𝒳 → β)}
    (h𝒢 : 𝒢.Countable) : IsCountablyApproximatedClass 𝒢 :=
  ⟨𝒢, Subset.rfl, h𝒢, fun g hg ↦ ⟨fun _ ↦ g, fun _ ↦ hg, fun _ ↦ Eventually.of_forall fun _ ↦ rfl⟩⟩

/-- Set family $\{\{x \in \mathcal{X} \mid g(x) = m\} : g \in \mathcal{G}\}$ corresponding to the
binary indicator class $F_m = \{x \mapsto \mathbf{1}_{g(x) = m} \mid g \in \mathcal{G}\}$. -/
def labelPreimageFamily (𝒢 : Set (𝒳 → Fin (L + 1))) (m : Fin (L + 1)) : Set (Set 𝒳) :=
  (fun g : 𝒳 → Fin (L + 1) ↦ {x : 𝒳 | g x = m}) '' 𝒢
theorem labelPreimageFamily_def (𝒢 : Set (𝒳 → Fin (L + 1))) (m : Fin (L + 1)) :
    labelPreimageFamily 𝒢 m = (fun g : 𝒳 → Fin (L + 1) ↦ {x : 𝒳 | g x = m}) '' 𝒢 := rfl
@[simp, grind =] theorem mem_labelPreimageFamily_iff {𝒢 : Set (𝒳 → Fin (L + 1))}
    {m : Fin (L + 1)} {C : Set 𝒳} :
    C ∈ labelPreimageFamily 𝒢 m ↔ ∃ g ∈ 𝒢, {x : 𝒳 | g x = m} = C := Iff.rfl

/-- Empirical confusion probability $\hat{p}_{\theta, m}(g)$ on offline sample table $T$. -/
noncomputable def empiricalConfusionProb (T : Fin (L + 1) → Fin N → 𝒳) (g : 𝒳 → Fin (L + 1))
    (θ m : Fin (L + 1)) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, if g (T θ i) = m then (1 : ℝ) else 0
theorem empiricalConfusionProb_def (T : Fin (L + 1) → Fin N → 𝒳) (g : 𝒳 → Fin (L + 1))
    (θ m : Fin (L + 1)) : empiricalConfusionProb T g θ m =
      (N : ℝ)⁻¹ * ∑ i : Fin N, if g (T θ i) = m then (1 : ℝ) else 0 := rfl
theorem empiricalConfusionProb_nonneg (T : Fin (L + 1) → Fin N → 𝒳) (g : 𝒳 → Fin (L + 1))
    (θ m : Fin (L + 1)) : 0 ≤ empiricalConfusionProb T g θ m :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Empirical separability margin
$\hat{\Delta}(g) = \min_{\theta \neq m} (\hat{p}_{\theta, \theta}(g) - \hat{p}_{\theta, m}(g))$. -/
noncomputable def empiricalSeparabilityGap (T : Fin (L + 1) → Fin N → 𝒳)
    (g : 𝒳 → Fin (L + 1)) : ℝ :=
  if h : (Finset.univ : Finset (Fin (L + 1))).offDiag.Nonempty then
    (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' h
      (fun p ↦ empiricalConfusionProb T g p.1 p.1 - empiricalConfusionProb T g p.1 p.2)
  else 0
theorem empiricalSeparabilityGap_def (T : Fin (L + 1) → Fin N → 𝒳) (g : 𝒳 → Fin (L + 1)) :
    empiricalSeparabilityGap T g =
      if h : (Finset.univ : Finset (Fin (L + 1))).offDiag.Nonempty then
        (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' h
          (fun p ↦ empiricalConfusionProb T g p.1 p.1 - empiricalConfusionProb T g p.1 p.2)
      else 0 := rfl
theorem empiricalSeparabilityGap_eq_inf' (hL : 1 ≤ L) (T : Fin (L + 1) → Fin N → 𝒳)
    (g : 𝒳 → Fin (L + 1)) :
    empiricalSeparabilityGap T g = (Finset.univ : Finset (Fin (L + 1))).offDiag.inf'
      (offDiag_fin_nonempty hL)
      (fun p ↦ empiricalConfusionProb T g p.1 p.1 - empiricalConfusionProb T g p.1 p.2) :=
  dite_eq_left_of_eq_true (eq_true (offDiag_fin_nonempty hL))
theorem empiricalSeparabilityGap_le_sub (T : Fin (L + 1) → Fin N → 𝒳) (g : 𝒳 → Fin (L + 1))
    {θ m : Fin (L + 1)} (hm : m ≠ θ) :
    empiricalSeparabilityGap T g ≤
      empiricalConfusionProb T g θ θ - empiricalConfusionProb T g θ m := by
  have hmv : m.val ≠ θ.val := Fin.val_ne_of_ne hm
  rw [empiricalSeparabilityGap_eq_inf' (by omega)]
  exact Finset.inf'_le _
    ((Finset.mem_offDiag (x := (θ, m))).mpr ⟨Finset.mem_univ θ, Finset.mem_univ m, hm.symm⟩)
theorem lt_empiricalSeparabilityGap_iff (hL : 1 ≤ L) (T : Fin (L + 1) → Fin N → 𝒳)
    (g : 𝒳 → Fin (L + 1)) {c : ℝ} :
    c < empiricalSeparabilityGap T g ↔ ∀ θ m : Fin (L + 1), m ≠ θ →
      c < empiricalConfusionProb T g θ θ - empiricalConfusionProb T g θ m := by
  rw [empiricalSeparabilityGap_eq_inf' hL, Finset.lt_inf'_iff]
  exact ⟨fun h θ m hm ↦
      h (θ, m) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ θ, Finset.mem_univ m, hm.symm⟩),
    fun h ⟨θ, m⟩ hmem ↦ h θ m (Finset.mem_offDiag.mp hmem).2.2.symm⟩

/-- Empirical margin maximizer $\hat{g} \in \arg\max_{g \in \mathcal{G}} \hat{\Delta}(g)$. -/
def IsERMClassifier (𝒢 : Set (𝒳 → Fin (L + 1))) (T : Fin (L + 1) → Fin N → 𝒳)
    (ghat : 𝒳 → Fin (L + 1)) : Prop :=
  ghat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empiricalSeparabilityGap T g ≤ empiricalSeparabilityGap T ghat
theorem isERMClassifier_def (𝒢 : Set (𝒳 → Fin (L + 1))) (T : Fin (L + 1) → Fin N → 𝒳)
    (ghat : 𝒳 → Fin (L + 1)) : IsERMClassifier 𝒢 T ghat =
      (ghat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empiricalSeparabilityGap T g ≤ empiricalSeparabilityGap T ghat) := rfl
@[grind =] theorem isERMClassifier_iff {𝒢 : Set (𝒳 → Fin (L + 1))}
    {T : Fin (L + 1) → Fin N → 𝒳} {ghat : 𝒳 → Fin (L + 1)} : IsERMClassifier 𝒢 T ghat ↔
      ghat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empiricalSeparabilityGap T g ≤ empiricalSeparabilityGap T ghat := Iff.rfl

/-- Because `empiricalSeparabilityGap T g` factors through `Fin (L + 1) → Fin N → Fin (L + 1)`,
every nonempty classifier class $\mathcal{G}$ admits an ERM maximizer. -/
theorem exists_isERMClassifier {𝒢 : Set (𝒳 → Fin (L + 1))} (h𝒢 : 𝒢.Nonempty)
    (T : Fin (L + 1) → Fin N → 𝒳) : ∃ ghat, IsERMClassifier 𝒢 T ghat := by
  let gapOnTable : (Fin (L + 1) → Fin N → Fin (L + 1)) → ℝ := fun tbl ↦
    if h : (Finset.univ : Finset (Fin (L + 1))).offDiag.Nonempty then
      (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' h (fun p ↦
        (N : ℝ)⁻¹ * (∑ i : Fin N, if tbl p.1 i = p.1 then (1 : ℝ) else 0) -
          (N : ℝ)⁻¹ * ∑ i : Fin N, if tbl p.1 i = p.2 then (1 : ℝ) else 0)
    else 0
  have hfin : (empiricalSeparabilityGap T '' 𝒢).Finite :=
    (Set.finite_range gapOnTable).subset fun _ ⟨g, _, h⟩ ↦ h ▸ ⟨fun θ i ↦ g (T θ i), rfl⟩
  obtain ⟨g₀, hg₀⟩ := h𝒢
  have hne : hfin.toFinset.Nonempty := ⟨_, hfin.mem_toFinset.mpr ⟨g₀, hg₀, rfl⟩⟩
  obtain ⟨v, hv_mem, hv_sup⟩ := Finset.exists_mem_eq_sup' hne id
  obtain ⟨ghat, hghat, rfl⟩ := hfin.mem_toFinset.mp hv_mem
  exact ⟨ghat, hghat, fun g hg ↦ by
    simpa only [id_eq, hv_sup] using Finset.le_sup' id (hfin.mem_toFinset.mpr ⟨g, hg, rfl⟩)⟩
end OfflineERM

/-! ### Distribution-shift neighborhoods and sequential change-point detection primitives -/

section SCDPrimitives
variable {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))

/-- Restarted (local) candidate wealth process $W_n^{(k)}$ started at `0`-indexed step `k`,
evaluating `classifierWealthProcess` on `s ↦ X (k + s)` of length `n - k`. -/
noncomputable def candidateLocalWealthProcess (k n : ℕ) (X : ℕ → 𝒳) : ℝ :=
  classifierWealthProcess g (n - k) (fun s ↦ X (k + s))
theorem candidateLocalWealthProcess_def (k n : ℕ) (X : ℕ → 𝒳) :
    candidateLocalWealthProcess g k n X =
      classifierWealthProcess g (n - k) (fun s ↦ X (k + s)) := rfl
@[simp, grind =] theorem candidateLocalWealthProcess_zero_left (n : ℕ) (X : ℕ → 𝒳) :
    candidateLocalWealthProcess g 0 n X = classifierWealthProcess g n X := by
  simp [candidateLocalWealthProcess_def]
theorem candidateLocalWealthProcess_of_le {k n : ℕ} (hn : n ≤ k) (X : ℕ → 𝒳) :
    candidateLocalWealthProcess g k n X = 1 := by
  simp [candidateLocalWealthProcess_def, Nat.sub_eq_zero_of_le hn]
theorem candidateLocalWealthProcess_nonneg (k n : ℕ) (X : ℕ → 𝒳) :
    0 ≤ candidateLocalWealthProcess g k n X := classifierWealthProcess_nonneg g (n - k) _

/-- Global-argmax candidate wealth process over `Finset.Ico k n` using full-stream payoffs. -/
noncomputable def candidateGlobalWealthProcess (k n : ℕ) (X : ℕ → 𝒳) : ℝ :=
  ∫ lam in (-1 : ℝ)..0, ∏ s ∈ Finset.Ico k n, (1 + lam * classifierBetPayoff g X s)
theorem candidateGlobalWealthProcess_def (k n : ℕ) (X : ℕ → 𝒳) :
    candidateGlobalWealthProcess g k n X =
      ∫ lam in (-1 : ℝ)..0, ∏ s ∈ Finset.Ico k n, (1 + lam * classifierBetPayoff g X s) := rfl
@[simp, grind =] theorem candidateGlobalWealthProcess_zero_left (n : ℕ) (X : ℕ → 𝒳) :
    candidateGlobalWealthProcess g 0 n X = classifierWealthProcess g n X := by
  simp [candidateGlobalWealthProcess_def, classifierWealthProcess_eq_integral, fixedBetWealth_def,
    fixedLabelWealth_def, classifierBetPayoff_def, Nat.Ico_zero_eq_range]
theorem candidateGlobalWealthProcess_of_le {k n : ℕ} (hn : n ≤ k) (X : ℕ → 𝒳) :
    candidateGlobalWealthProcess g k n X = 1 := by
  simp [candidateGlobalWealthProcess_def, Finset.Ico_eq_empty_of_le hn]
theorem candidateGlobalWealthProcess_nonneg (k n : ℕ) (X : ℕ → 𝒳) :
    0 ≤ candidateGlobalWealthProcess g k n X :=
  intervalIntegral.integral_nonneg (by norm_num) fun lam hlam ↦ Finset.prod_nonneg fun s _ ↦ by
    obtain ⟨h1, h2⟩ := classifierBetPayoff_mem_Icc g X s; nlinarith [hlam.1, hlam.2]
end SCDPrimitives

/-- Maximum e-detector $M_n = \max_{0 \le k < n} W_n^{(k)}$ across active candidates. -/
noncomputable def scdEDetector {Ω : Type*} (Wcand : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : (Finset.range n).Nonempty then (Finset.range n).sup' h (fun k ↦ Wcand k n ω) else 0
theorem scdEDetector_def {Ω : Type*} (Wcand : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    scdEDetector Wcand n ω = if h : (Finset.range n).Nonempty then
      (Finset.range n).sup' h (fun k ↦ Wcand k n ω) else 0 := rfl
@[simp, grind =] theorem scdEDetector_zero {Ω : Type*} (Wcand : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    scdEDetector Wcand 0 ω = 0 := by simp [scdEDetector_def]
theorem scdEDetector_eq_sup' {Ω : Type*} (Wcand : ℕ → ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    scdEDetector Wcand n ω =
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦ Wcand k n ω) :=
  dite_eq_left_of_eq_true (eq_true (Finset.nonempty_range_iff.mpr (by omega)))
theorem le_scdEDetector_of_lt {Ω : Type*} (Wcand : ℕ → ℕ → Ω → ℝ) {k n : ℕ} (hk : k < n)
    (ω : Ω) : Wcand k n ω ≤ scdEDetector Wcand n ω := by
  rw [scdEDetector_eq_sup' Wcand (by omega)]
  exact Finset.le_sup' (fun j ↦ Wcand j n ω) (Finset.mem_range.mpr hk)

/-- When active candidates are nonnegative, `scdEDetector` is bounded by their sum. -/
theorem scdEDetector_le_sum {Ω : Type*} (Wcand : ℕ → ℕ → Ω → ℝ) {n : ℕ} {ω : Ω}
    (hnn : ∀ k < n, 0 ≤ Wcand k n ω) :
    scdEDetector Wcand n ω ≤ ∑ k ∈ Finset.range n, Wcand k n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rw [scdEDetector_eq_sup' Wcand hn]
  exact Finset.sup'_le _ _ fun k hk ↦
    Finset.single_le_sum (fun j hj ↦ hnn j (Finset.mem_range.mp hj)) hk

/-- SCD stopping time $\inf \{n \ge 1 : M_n \ge 1 / \alpha\}$ using local candidate processes. -/
noncomputable def scdLocalStoppingTime {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (α : ℝ)
    (X : ℕ → 𝒳) : WithTop ℕ :=
  wealthStoppingTime (scdEDetector (candidateLocalWealthProcess g)) α X
theorem scdLocalStoppingTime_def {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (α : ℝ) (X : ℕ → 𝒳) :
    scdLocalStoppingTime g α X =
      wealthStoppingTime (scdEDetector (candidateLocalWealthProcess g)) α X := rfl

/-- SCD stopping time $\inf \{n \ge 1 : M_n \ge 1 / \alpha\}$ using global candidate processes. -/
noncomputable def scdGlobalStoppingTime {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (α : ℝ)
    (X : ℕ → 𝒳) : WithTop ℕ :=
  wealthStoppingTime (scdEDetector (candidateGlobalWealthProcess g)) α X
theorem scdGlobalStoppingTime_def {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (α : ℝ)
    (X : ℕ → 𝒳) : scdGlobalStoppingTime g α X =
      wealthStoppingTime (scdEDetector (candidateGlobalWealthProcess g)) α X := rfl

section MismatchAndSCDMeasurability
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

/-- $\varepsilon$-KL mismatch neighborhood $\mathcal{E}_\varepsilon(g, \mathbf{P})$ of testing
probability tuples $Q$ with finite pushforward KL divergence at most $\varepsilon$ in every row. -/
def klMismatchSet (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) (ε : ℝ) :
    Set (Fin (L + 1) → Measure 𝒳) :=
  {Q | (∀ θ, IsProbabilityMeasure (Q θ)) ∧
    ∀ θ, klDiv (confusionMeasure P g θ) (confusionMeasure Q g θ) ≠ ⊤ ∧
      (klDiv (confusionMeasure P g θ) (confusionMeasure Q g θ)).toReal ≤ ε}
theorem klMismatchSet_def (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) (ε : ℝ) :
    klMismatchSet P g ε = {Q | (∀ θ, IsProbabilityMeasure (Q θ)) ∧
      ∀ θ, klDiv (confusionMeasure P g θ) (confusionMeasure Q g θ) ≠ ⊤ ∧
        (klDiv (confusionMeasure P g θ) (confusionMeasure Q g θ)).toReal ≤ ε} := rfl
@[simp, grind =] theorem mem_klMismatchSet_iff {P Q : Fin (L + 1) → Measure 𝒳}
    {g : 𝒳 → Fin (L + 1)} {ε : ℝ} : Q ∈ klMismatchSet P g ε ↔ (∀ θ, IsProbabilityMeasure (Q θ)) ∧
      ∀ θ, klDiv (confusionMeasure P g θ) (confusionMeasure Q g θ) ≠ ⊤ ∧
        (klDiv (confusionMeasure P g θ) (confusionMeasure Q g θ)).toReal ≤ ε := Iff.rfl

/-- For `0 ≤ ε`, membership in `klMismatchSet P g ε` is equivalent to
`klDiv (confusionMeasure P g θ) (confusionMeasure Q g θ) ≤ ENNReal.ofReal ε` for all `θ`. -/
theorem mem_klMismatchSet_iff_ofReal {P Q : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L + 1)}
    {ε : ℝ} (hε : 0 ≤ ε) : Q ∈ klMismatchSet P g ε ↔ (∀ θ, IsProbabilityMeasure (Q θ)) ∧
      ∀ θ, klDiv (confusionMeasure P g θ) (confusionMeasure Q g θ) ≤ ENNReal.ofReal ε := by
  rw [mem_klMismatchSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun θ ↦ ⟨fun ⟨hfin, hle⟩ ↦
    (ENNReal.le_ofReal_iff_toReal_le hfin hε).mpr hle, fun hle ↦ ?_⟩
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact ⟨hfin, (ENNReal.le_ofReal_iff_toReal_le hfin hε).mp hle⟩

/-- $\varepsilon$-TV mismatch set $\mathcal{E}^{\mathrm{TV}}_\varepsilon(g, \mathbf{P})$. -/
def tvMismatchSet (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) (ε : ℝ) :
    Set (Fin (L + 1) → Measure 𝒳) :=
  {Q | (∀ θ, IsProbabilityMeasure (Q θ)) ∧
    ∀ θ, probTvDist (confusionMeasure P g θ) (confusionMeasure Q g θ) ≤ ε}
theorem tvMismatchSet_def (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) (ε : ℝ) :
    tvMismatchSet P g ε = {Q | (∀ θ, IsProbabilityMeasure (Q θ)) ∧
      ∀ θ, probTvDist (confusionMeasure P g θ) (confusionMeasure Q g θ) ≤ ε} := rfl
@[simp, grind =] theorem mem_tvMismatchSet_iff {P Q : Fin (L + 1) → Measure 𝒳}
    {g : 𝒳 → Fin (L + 1)} {ε : ℝ} : Q ∈ tvMismatchSet P g ε ↔ (∀ θ, IsProbabilityMeasure (Q θ)) ∧
      ∀ θ, probTvDist (confusionMeasure P g θ) (confusionMeasure Q g θ) ≤ ε := Iff.rfl

/-- Sequential change-point law on `ℕ → 𝒳` with pre-change law `P 0` for `s < T` and post-change
law `P θ` for `s ≥ T` (no change when `T = ⊤`). -/
noncomputable def changePointMeasure (P : Fin (L + 1) → Measure 𝒳) (T : WithTop ℕ)
    (θ : Fin (L + 1)) : Measure (ℕ → 𝒳) :=
  Measure.infinitePi fun s : ℕ ↦ if (s : WithTop ℕ) < T then P 0 else P θ
theorem changePointMeasure_def (P : Fin (L + 1) → Measure 𝒳) (T : WithTop ℕ) (θ : Fin (L + 1)) :
    changePointMeasure P T θ =
      Measure.infinitePi fun s : ℕ ↦ if (s : WithTop ℕ) < T then P 0 else P θ := rfl
/-- `changePointMeasure P T θ` is a probability measure whenever `P 0` and `P θ` are. -/
instance instIsProbabilityMeasureChangePointMeasure (P : Fin (L + 1) → Measure 𝒳) (T : WithTop ℕ)
    (θ : Fin (L + 1)) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)] :
    IsProbabilityMeasure (changePointMeasure P T θ) := by
  have : ∀ s : ℕ, IsProbabilityMeasure (if (s : WithTop ℕ) < T then P 0 else P θ) :=
    fun _ ↦ by split_ifs <;> infer_instance
  rw [changePointMeasure_def]; infer_instance
@[simp, grind =] theorem changePointMeasure_top (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1)) :
    changePointMeasure P ⊤ θ = onlineMeasure P 0 := by
  simp [changePointMeasure_def, onlineMeasure_def]
@[simp, grind =] theorem changePointMeasure_zero (P : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1)) :
    changePointMeasure P 0 θ = onlineMeasure P θ := by
  simp [changePointMeasure_def, onlineMeasure_def]

/-- `candidateLocalWealthProcess g k` is strongly adapted to `classifierFiltration g hg`. -/
theorem stronglyAdapted_candidateLocalWealthProcess_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (k : ℕ) :
    StronglyAdapted (classifierFiltration g hg) (candidateLocalWealthProcess g k) := fun n ↦
  stronglyMeasurable_classifierFiltration_of_prefix
    (F := fun Z ↦ labelWealthProcess (n - k) (fun s ↦ Z (k + s))) hg
    fun _ _ h ↦ labelWealthProcess_congr fun i hi ↦ h (k + i) (by omega)

/-- `candidateLocalWealthProcess g k` is strongly adapted to `onlineFiltration 𝒳`. -/
theorem stronglyAdapted_candidateLocalWealthProcess {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (k : ℕ) : StronglyAdapted (onlineFiltration 𝒳) (candidateLocalWealthProcess g k) := fun n ↦
  (stronglyAdapted_candidateLocalWealthProcess_classifierFiltration hg k n).mono
    (classifierFiltration_le_onlineFiltration g hg n)

/-- `candidateGlobalWealthProcess g k` is strongly adapted to `classifierFiltration g hg`. -/
theorem stronglyAdapted_candidateGlobalWealthProcess_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (k : ℕ) :
    StronglyAdapted (classifierFiltration g hg) (candidateGlobalWealthProcess g k) := fun n ↦
  stronglyMeasurable_classifierFiltration_of_prefix
    (F := fun Z ↦ ∫ lam in (-1 : ℝ)..0, ∏ s ∈ Finset.Ico k n, (1 + lam * labelBetPayoff Z s)) hg
    fun _ _ h ↦ intervalIntegral.integral_congr fun _ _ ↦ Finset.prod_congr rfl fun s hs ↦ by
      rw [labelBetPayoff_congr fun i hi ↦ h i (hi.trans_lt (Finset.mem_Ico.mp hs).2)]

/-- `candidateGlobalWealthProcess g k` is strongly adapted to `onlineFiltration 𝒳`. -/
theorem stronglyAdapted_candidateGlobalWealthProcess {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (k : ℕ) : StronglyAdapted (onlineFiltration 𝒳) (candidateGlobalWealthProcess g k) := fun n ↦
  (stronglyAdapted_candidateGlobalWealthProcess_classifierFiltration hg k n).mono
    (classifierFiltration_le_onlineFiltration g hg n)

/-- If every candidate `Wcand k` is strongly adapted to `ℱ`, so is `scdEDetector Wcand`. -/
theorem stronglyAdapted_scdEDetector {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {Wcand : ℕ → ℕ → Ω → ℝ} (hW : ∀ k, StronglyAdapted ℱ (Wcand k)) :
    StronglyAdapted ℱ (scdEDetector Wcand) := fun n ↦ by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show scdEDetector Wcand 0 = fun _ ↦ 0 from funext (scdEDetector_zero Wcand)]
    exact stronglyMeasurable_const
  · rw [show scdEDetector Wcand n = _ from funext (scdEDetector_eq_sup' Wcand hn)]
    have hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty),
        (∀ k ∈ s, StronglyMeasurable[ℱ n] (Wcand k n)) →
        StronglyMeasurable[ℱ n] (fun ω ↦ s.sup' hs (fun k ↦ Wcand k n ω)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton k =>
        intro h; simpa using h k (Finset.mem_singleton_self k)
      | cons k t _ hne ih =>
        intro h
        have hk := (h k (Finset.mem_cons_self k t)).measurable
        have ht := (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj)).measurable
        simpa only [Finset.sup'_cons hne] using (hk.max ht).stronglyMeasurable
    exact hsup _ _ fun k _ ↦ hW k n

/-- `scdLocalStoppingTime g α` is a stopping time for `classifierFiltration g hg`. -/
theorem isStoppingTime_scdLocalStoppingTime_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (α : ℝ) :
    IsStoppingTime (classifierFiltration g hg) (scdLocalStoppingTime g α) :=
  isStoppingTime_wealthStoppingTime (stronglyAdapted_scdEDetector
    (stronglyAdapted_candidateLocalWealthProcess_classifierFiltration hg)) α

/-- `scdLocalStoppingTime g α` is a stopping time for `onlineFiltration 𝒳`. -/
theorem isStoppingTime_scdLocalStoppingTime {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (α : ℝ) :
    IsStoppingTime (onlineFiltration 𝒳) (scdLocalStoppingTime g α) :=
  isStoppingTime_wealthStoppingTime
    (stronglyAdapted_scdEDetector (stronglyAdapted_candidateLocalWealthProcess hg)) α

/-- `scdGlobalStoppingTime g α` is a stopping time for `classifierFiltration g hg`. -/
theorem isStoppingTime_scdGlobalStoppingTime_classifierFiltration {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (α : ℝ) :
    IsStoppingTime (classifierFiltration g hg) (scdGlobalStoppingTime g α) :=
  isStoppingTime_wealthStoppingTime (stronglyAdapted_scdEDetector
    (stronglyAdapted_candidateGlobalWealthProcess_classifierFiltration hg)) α

/-- `scdGlobalStoppingTime g α` is a stopping time for `onlineFiltration 𝒳`. -/
theorem isStoppingTime_scdGlobalStoppingTime {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (α : ℝ) :
    IsStoppingTime (onlineFiltration 𝒳) (scdGlobalStoppingTime g α) :=
  isStoppingTime_wealthStoppingTime
    (stronglyAdapted_scdEDetector (stronglyAdapted_candidateGlobalWealthProcess hg)) α
end MismatchAndSCDMeasurability

end Papers.arxiv_2603_20135
