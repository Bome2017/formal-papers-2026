module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles", arXiv:2607.22211,
   https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.Baseline
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Memory Learning Kernels and Regret-to-Sojourn Conversion

Formalization of Section 4.1 (`\S 4.1`, lines 930–1108) of Fackeldey & Schütte (`arXiv:2607.22211`),
proved under standard Lean axioms.

## Main declarations

- **Full-memory kernel and history Markov chain**: `HistoryState`, `HistoryState.last`,
  `HistoryState.snoc`, `measurable_fullMemoryKernel_sigma`, `measurable_fullMemoryKernel_at`,
  `fullMemoryPathLaw`, `historyProcess`, `historyStepKernel`, `adapted_historyProcess`,
  `stronglyMeasurable_historyProcess`, `isMarkovChain_historyProcess`,
  `isMarkovChain_historyProcess_natural`.
- **Uniform positivity, convergence, and layered bound**: `HasFullUniformPositivity`, `full_conv`,
  `fullSingleEscapeProb`, `fullBatchEscapeProb`, `mul_ncard_le_fullSingleEscapeProb`,
  `fullSingleEscapeProb_pos`, `full_htb`, `full_htb_explicit`, `uniformBaselineEscapeProb`,
  `uniformBaselineEscapeProb_inv_card_eq`, `uniformBaselineEscapeProb_le_fullSingleEscapeProb`,
  `sum_inv_fullBatchEscapeProb_le_uniformBaseline`, `full_htb_le_uniformBaseline`.
- **Regret-to-sojourn conversion**: `regret_to_sojourn_tsum_le`, `regret_to_sojourn_fullMemory`,
  `regret_to_sojourn_hittingTime_fullMemory`, `one_sub_exp_neg_lt_self`,
  `exp_mul_div_lt_regretSojournBound`, `tendsto_mul_regretSojournBound_nhdsGT_zero`,
  `summable_regret_rpow_neg_one_sub`, `not_summable_regret_inv_sqrt`.

## Source correspondence

`paper-FINAL-for-SubmissionArxiv.tex` (`\S 4.1`, ll. 930–1108):
`\label{def:full}`, baseline comparison remark (ll. 1031–1037), and `\label{rem:online}`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

/-! ### 1. Full-memory kernel and history state space -/

section HistoryStateSpace

/-- State space $S_\infty = \bigcup_{t \ge 0} \Omega_N^{t + 1}$ of finite population histories
$(P_0, \dots, P_t)$ indexed by round $t \in \mathbb{N}$. -/
@[expose] def HistoryState (X : Type*) (N : ℕ) : Type _ :=
  Σ t : ℕ, (Fin (t + 1) → Population X N)
/-- Countability of `HistoryState X N` for finite chemical space `X`. -/
instance instCountableHistoryState (X : Type*) [Finite X] (N : ℕ) :
    Countable (HistoryState X N) :=
  let _ := Fintype.ofFinite X
  inferInstanceAs (Countable (Σ t : ℕ, (Fin (t + 1) → Population X N)))
/-- Decidable equality on `HistoryState X N` when `X` has decidable equality. -/
instance instDecidableEqHistoryState (X : Type*) [DecidableEq X] (N : ℕ) :
    DecidableEq (HistoryState X N) :=
  inferInstanceAs (DecidableEq (Σ t : ℕ, (Fin (t + 1) → Population X N)))
/-- Discrete topology on `HistoryState X N`. -/
instance instTopologicalSpaceHistoryState (X : Type*) (N : ℕ) :
    TopologicalSpace (HistoryState X N) := ⊥
/-- Witness that `HistoryState X N` carries the discrete topology. -/
instance instDiscreteTopologyHistoryState (X : Type*) (N : ℕ) :
    DiscreteTopology (HistoryState X N) := ⟨rfl⟩
/-- Discrete measurable space `⊤` on `HistoryState X N`. -/
instance instMeasurableSpaceHistoryState (X : Type*) (N : ℕ) :
    MeasurableSpace (HistoryState X N) := ⊤
/-- Witness that `HistoryState X N` is a discrete measurable space. -/
instance instDiscreteMeasurableSpaceHistoryState (X : Type*) (N : ℕ) :
    DiscreteMeasurableSpace (HistoryState X N) := ⟨fun _ ↦ trivial⟩
/-- Singleton measurability on `HistoryState X N`. -/
instance instMeasurableSingletonClassHistoryState (X : Type*) (N : ℕ) :
    MeasurableSingletonClass (HistoryState X N) := inferInstance
/-- Borel compatibility for the discrete topology and measurable space on `HistoryState X N`. -/
instance instBorelSpaceHistoryState (X : Type*) (N : ℕ) :
    BorelSpace (HistoryState X N) := ⟨borel_eq_top_of_discrete.symm⟩
/-- Nonemptiness of `HistoryState X N` whenever $N \le |X|$. -/
instance instNonemptyHistoryState (X : Type*) [Fintype X] (N : ℕ)
    [Fact (N ≤ Fintype.card X)] : Nonempty (HistoryState X N) :=
  let ⟨P₀⟩ := (inferInstance : Nonempty (Population X N)); ⟨⟨0, fun _ ↦ P₀⟩⟩

section HistoryOps
variable {X : Type*} {N : ℕ}

/-- Terminal population $\mathrm{last}(h) = P_t$ of a finite history $h \in S_\infty$. -/
def HistoryState.last (h : HistoryState X N) : Population X N := h.2 (Fin.last h.1)
lemma HistoryState.last_def : @HistoryState.last X N = fun h ↦ h.2 (Fin.last h.1) := (rfl)
lemma HistoryState.last_apply (h : HistoryState X N) : h.last = h.2 (Fin.last h.1) := (rfl)
@[simp] lemma HistoryState.last_mk (t : ℕ) (w : Fin (t + 1) → Population X N) :
    HistoryState.last (⟨t, w⟩ : HistoryState X N) = w (Fin.last t) := (rfl)

/-- One-step extension $(h, P) = (P_0, \dots, P_t, P)$ appending $P$ to $h \in S_\infty$. -/
def HistoryState.snoc (h : HistoryState X N) (P : Population X N) : HistoryState X N :=
  ⟨h.1 + 1, Fin.snoc h.2 P⟩
lemma HistoryState.snoc_def :
    @HistoryState.snoc X N = fun h P ↦ (⟨h.1 + 1, Fin.snoc h.2 P⟩ : HistoryState X N) := (rfl)
lemma HistoryState.snoc_apply (h : HistoryState X N) (P : Population X N) :
    h.snoc P = (⟨h.1 + 1, Fin.snoc h.2 P⟩ : HistoryState X N) := (rfl)
@[simp] lemma HistoryState.snoc_fst (h : HistoryState X N) (P : Population X N) :
    (h.snoc P).1 = h.1 + 1 := (rfl)
/-- The terminal population of `h.snoc P` is `P`. -/
@[simp] theorem HistoryState.last_snoc (h : HistoryState X N) (P : Population X N) :
    (h.snoc P).last = P := by
  exact @Fin.snoc_last (h.1 + 1) (fun _ ↦ Population X N) P h.2

/-- The history process $\mathbf{H}_t(\omega) = (\omega_0, \dots, \omega_t) \in S_\infty$. -/
def historyProcess (t : ℕ) (ω : ℕ → Population X N) : HistoryState X N := ⟨t, fun i ↦ ω i.1⟩
lemma historyProcess_def :
    @historyProcess X N = fun t ω ↦ (⟨t, fun i ↦ ω i.1⟩ : HistoryState X N) := (rfl)
lemma historyProcess_apply (t : ℕ) (ω : ℕ → Population X N) :
    historyProcess t ω = (⟨t, fun i ↦ ω i.1⟩ : HistoryState X N) := (rfl)
@[simp] lemma historyProcess_fst (t : ℕ) (ω : ℕ → Population X N) :
    (historyProcess t ω).1 = t := (rfl)
@[simp] lemma historyProcess_snd_apply (t : ℕ) (ω : ℕ → Population X N)
    (i : Fin ((historyProcess t ω).1 + 1)) : (historyProcess t ω).2 i = ω i.1 := (rfl)
/-- The terminal pool of `historyProcess t ω` is the current population `ω t`. -/
@[simp] theorem historyProcess_last (t : ℕ) (ω : ℕ → Population X N) :
    (historyProcess t ω).last = ω t := (rfl)
/-- Recursive update $\mathbf{H}_{t + 1}(\omega) = (\mathbf{H}_t(\omega), \omega_{t + 1})$. -/
theorem historyProcess_succ (t : ℕ) (ω : ℕ → Population X N) :
    historyProcess (t + 1) ω = (historyProcess t ω).snoc (ω (t + 1)) := by
  change (⟨t + 1, fun i ↦ ω i.1⟩ : HistoryState X N) =
    ⟨t + 1, Fin.snoc (fun i ↦ ω i.1) (ω (t + 1))⟩
  congr 1; funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
end HistoryOps

section HistoryProcessAndLaw
variable {X : Type*} [Fintype X] {N M : ℕ}

/-- Every kernel map $F : S_\infty \to \mathcal{G}$ on countable discrete `HistoryState` is
measurable. -/
theorem measurable_fullMemoryKernel_sigma (F : HistoryState X N → GenKernelSpace X N) :
    Measurable F := measurable_of_countable F

/-- At each round $t \in \mathbb{N}$, any map $F_t : \Omega_N^{t + 1} \to \mathcal{G}$ is
measurable. -/
theorem measurable_fullMemoryKernel_at
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (t : ℕ) :
    Measurable (F t) := measurable_of_countable (F t)

/-- Path law on $\mathbb{N} \to \Omega_N$ of the full-memory generative selection algorithm. -/
noncomputable def fullMemoryPathLaw (ν₀ : Measure (Population X N))
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) : Measure (ℕ → Population X N) :=
  adaptivePathLaw ν₀ (fun t h ↦ genKernelToPMF (F t h)) M sel
lemma fullMemoryPathLaw_def (ν₀ : Measure (Population X N))
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    fullMemoryPathLaw ν₀ F M sel = adaptivePathLaw ν₀ (fun t h ↦ genKernelToPMF (F t h)) M sel :=
  (rfl)
/-- Finite-measure instance for `fullMemoryPathLaw` when `ν₀` is finite. -/
instance instIsFiniteMeasureFullMemoryPathLaw (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    IsFiniteMeasure (fullMemoryPathLaw ν₀ F M sel) := by rw [fullMemoryPathLaw_def]; infer_instance
/-- Probability-measure instance for `fullMemoryPathLaw` when `ν₀` is a probability measure. -/
instance instIsProbabilityMeasureFullMemoryPathLaw (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀] (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    IsProbabilityMeasure (fullMemoryPathLaw ν₀ F M sel) := by
  rw [fullMemoryPathLaw_def]; infer_instance
/-- S-finite-measure instance for `fullMemoryPathLaw` when `ν₀` is s-finite. -/
instance instSFiniteFullMemoryPathLaw (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    SFinite (fullMemoryPathLaw ν₀ F M sel) := by rw [fullMemoryPathLaw_def]; infer_instance

/-- Time-zero marginal of `fullMemoryPathLaw` recovers `ν₀`. -/
@[simp] theorem fullMemoryPathLaw_map_eval_zero (ν₀ : Measure (Population X N))
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    (fullMemoryPathLaw ν₀ F M sel).map (fun ω ↦ ω 0) = ν₀ := by
  rw [fullMemoryPathLaw_def, adaptivePathLaw_map_eval_zero]

/-- One-step transition Markov kernel on $S_\infty$ for the full-memory history process. -/
noncomputable def historyStepKernel
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    ProbabilityTheory.Kernel (HistoryState X N) (HistoryState X N) :=
  ProbabilityTheory.Kernel.ofPMF fun h ↦
    (stepPMF M sel (genKernelToPMF (F h.1 h.2)) h.last).map (HistoryState.snoc h)
lemma historyStepKernel_def (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    historyStepKernel F M sel = ProbabilityTheory.Kernel.ofPMF fun h ↦
      (stepPMF M sel (genKernelToPMF (F h.1 h.2)) h.last).map (HistoryState.snoc h) := (rfl)
/-- Markov-kernel instance for `historyStepKernel`. -/
instance instIsMarkovKernelHistoryStepKernel
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    ProbabilityTheory.IsMarkovKernel (historyStepKernel F M sel) := by
  rw [historyStepKernel_def]; infer_instance
/-- Evaluation of `historyStepKernel` at `h` as pushforward along `HistoryState.snoc h`. -/
theorem historyStepKernel_apply
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) (h : HistoryState X N) :
    historyStepKernel F M sel h =
      ((stepPMF M sel (genKernelToPMF (F h.1 h.2)) h.last).toMeasure).map
        (HistoryState.snoc h) := by
  rw [historyStepKernel_def, ProbabilityTheory.Kernel.ofPMF_apply,
    ← PMF.toMeasure_map _ _ Measurable.of_discrete]

end HistoryProcessAndLaw
end HistoryStateSpace

/-! ### 2. Markov property of the history process -/

section HistoryMarkovProperty

private def historyFromPrefix {X : Type*} {N : ℕ} (t : ℕ)
    (u : (_ : Finset.Iic t) → Population X N) : HistoryState X N :=
  ⟨t, fun i ↦ u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩⟩

private lemma historyFromPrefix_frestrictLe {X : Type*} {N : ℕ} (t : ℕ)
    (ω : ℕ → Population X N) :
    historyFromPrefix t (Preorder.frestrictLe t ω) = historyProcess t ω := by
  rw [historyProcess_apply]; rfl

/-- `historyProcess` is adapted to the coordinate history filtration `Filtration.piLE`. -/
theorem adapted_historyProcess {X : Type*} [Finite X] {N : ℕ} :
    Adapted Filtration.piLE (historyProcess (X := X) (N := N)) := fun t ↦ by
  let _ := Fintype.ofFinite X
  have hcomp : historyProcess (X := X) (N := N) t =
      historyFromPrefix t ∘ Preorder.frestrictLe t := by
    ext ω; exact (historyFromPrefix_frestrictLe t ω).symm
  rw [hcomp, Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_of_countable (historyFromPrefix t)).comp (comap_measurable _)

/-- Each coordinate `historyProcess t` is strongly measurable on trajectories. -/
theorem stronglyMeasurable_historyProcess {X : Type*} [Finite X] {N : ℕ} (t : ℕ) :
    StronglyMeasurable (historyProcess (X := X) (N := N) t) :=
  ((adapted_historyProcess t).mono (Filtration.piLE.le t) le_rfl).stronglyMeasurable

variable {X : Type*} [Fintype X] {N M : ℕ}

/-- Under the full-memory algorithm, $(\mathbf{H}_t)_{t \ge 0}$ is a time-homogeneous Markov chain
on $S_\infty$ with kernel `historyStepKernel F M sel` relative to `Filtration.piLE`. -/
theorem isMarkovChain_historyProcess (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    TauCeti.Probability.IsMarkovChain Filtration.piLE historyProcess
      (historyStepKernel F M sel) (fullMemoryPathLaw ν₀ F M sel) := by
  let μ := fullMemoryPathLaw ν₀ F M sel
  let Fpmf : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun t h ↦ genKernelToPMF (F t h)
  refine ⟨adapted_historyProcess, fun t f hf hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb
  let g : (ℕ → Population X N) → ℝ :=
    fun ω ↦ ∫ y, f y ∂historyStepKernel F M sel (historyProcess t ω)
  have hg_meas : StronglyMeasurable[Filtration.piLE t] g :=
    hf.stronglyMeasurable.integral_kernel.comp_measurable (adapted_historyProcess t)
  have hg_int : Integrable g μ :=
    ⟨(hg_meas.mono (Filtration.piLE.le t)).aestronglyMeasurable, .of_bounded (C := C)
      (Eventually.of_forall fun ω ↦ (norm_integral_le_of_norm_le_const
        (μ := historyStepKernel F M sel (historyProcess t ω))
        (Eventually.of_forall hC)).trans_eq (by rw [probReal_univ, mul_one]))⟩
  have hf_int : Integrable (fun ω ↦ f (historyProcess (t + 1) ω)) μ :=
    ⟨(hf.comp ((adapted_historyProcess (t + 1)).mono
        (Filtration.piLE.le (t + 1)) le_rfl)).aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ hC (historyProcess (t + 1) ω))⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le t) hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs; obtain ⟨A, hA, rfl⟩ := hs
  let Y : (ℕ → Population X N) → ((_ : Finset.Iic t) → Population X N) := Preorder.frestrictLe t
  have hY : Measurable Y := Preorder.measurable_frestrictLe t
  have hpair : Measurable (fun ω : ℕ → Population X N ↦ (Y ω, ω (t + 1))) :=
    hY.prodMk (measurable_pi_apply (t + 1))
  let φProd : (((_ : Finset.Iic t) → Population X N) × Population X N) → ℝ :=
    fun p ↦ A.indicator (fun _ ↦ f ((historyFromPrefix t p.1).snoc p.2)) p.1
  have hφ_meas : Measurable φProd :=
    (hf.comp (measurable_of_countable _)).indicator (hA.preimage measurable_fst)
  have hφ_int : Integrable φProd (μ.map Y ⊗ₘ adaptiveStepKernel Fpmf M sel t) :=
    ⟨hφ_meas.aestronglyMeasurable, .of_bounded (C := max C 0) (Eventually.of_forall fun p ↦ by
      by_cases hp : p.1 ∈ A
      · simp only [φProd, hp, Set.indicator_of_mem]; exact (hC _).trans (le_max_left C 0)
      · simp [φProd, hp])⟩
  have hlhs : ∫ ω in Y ⁻¹' A, f (historyProcess (t + 1) ω) ∂μ =
      ∫ p, φProd p ∂(μ.map Y ⊗ₘ adaptiveStepKernel Fpmf M sel t) := by
    have hcomp_eq : (Y ⁻¹' A).indicator (fun ω ↦ f (historyProcess (t + 1) ω)) =
        fun ω ↦ φProd (Y ω, ω (t + 1)) := by
      ext ω; by_cases hω : Y ω ∈ A
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hω), historyProcess_succ,
          ← historyFromPrefix_frestrictLe]; simp [φProd, hω, Y]
      · simp [φProd, hω]
    have hmap_eq : μ.map Y ⊗ₘ adaptiveStepKernel Fpmf M sel t =
        μ.map (fun ω ↦ (Y ω, ω (t + 1))) := by
      dsimp only [μ, Y]; rw [fullMemoryPathLaw_def, adaptivePathLaw_def]
      exact
        ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
          t
    rw [← integral_indicator (hA.preimage hY), hcomp_eq, hmap_eq,
      integral_map hpair.aemeasurable hφ_meas.aestronglyMeasurable]
  have hinner_eq : ∀ u : ((_ : Finset.Iic t) → Population X N),
      ∫ P', φProd (u, P') ∂adaptiveStepKernel Fpmf M sel t u =
        A.indicator (fun u' ↦ ∫ y, f y ∂historyStepKernel F M sel (historyFromPrefix t u')) u :=
    fun u ↦ by
      by_cases hu : u ∈ A
      · simp only [φProd, hu, Set.indicator_of_mem]
        have hstep : adaptiveStepKernel Fpmf M sel t u =
            (stepPMF M sel (genKernelToPMF (F (historyFromPrefix t u).1
              (historyFromPrefix t u).2)) (historyFromPrefix t u).last).toMeasure := by
          rw [adaptiveStepKernel_apply]; rfl
        rw [historyStepKernel_apply, ← hstep,
          integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable]
      · simp [φProd, hu]
  rw [hlhs, Measure.integral_compProd hφ_int]; simp_rw [hinner_eq]
  have hg_ind : Measurable (A.indicator fun u : ((_ : Finset.Iic t) → Population X N) ↦
      ∫ y, f y ∂historyStepKernel F M sel (historyFromPrefix t u)) :=
    (measurable_of_countable _).indicator hA
  rw [integral_map hY.aemeasurable hg_ind.aestronglyMeasurable,
    ← integral_indicator (hA.preimage hY)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : Y ω ∈ A <;> simp [hω, g, historyFromPrefix_frestrictLe, Y]

/-- Natural-filtration corollary: $(\mathbf{H}_t)_{t \ge 0}$ is a Markov chain on $S_\infty$
relative to its own natural filtration. -/
theorem isMarkovChain_historyProcess_natural (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    TauCeti.Probability.IsMarkovChain
      (Filtration.natural historyProcess (stronglyMeasurable_historyProcess (X := X) (N := N)))
      historyProcess (historyStepKernel F M sel) (fullMemoryPathLaw ν₀ F M sel) := by
  have hle : Filtration.natural historyProcess
      (stronglyMeasurable_historyProcess (X := X) (N := N)) ≤ Filtration.piLE := fun t ↦
    iSup₂_le fun j hjt ↦ (adapted_historyProcess j).comap_le.trans (Filtration.piLE.mono hjt)
  exact (isMarkovChain_historyProcess ν₀ F M sel).mono hle
    (Filtration.stronglyAdapted_natural
      (stronglyMeasurable_historyProcess (X := X) (N := N))).adapted

/-- Elite fitness is almost surely non-decreasing along `fullMemoryPathLaw` under `IsTopN`. -/
theorem ae_eliteFitness_mono_fullMemoryPathLaw [DecidableEq X] (φ : X → ℝ) [NeZero N]
    (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (t : ℕ) :
    ∀ᵐ ω ∂(fullMemoryPathLaw ν₀ F M sel), eliteFitness φ (ω t) ≤ eliteFitness φ (ω (t + 1)) := by
  rw [fullMemoryPathLaw_def]
  exact ae_eliteFitness_mono_adaptivePathLaw φ ν₀ (fun t h ↦ genKernelToPMF (F t h)) sel hsel t

/-- Almost-sure monotonicity of fitness levels and absorption of $\Omega^*$ along
`fullMemoryPathLaw`. -/
theorem monotone_level_and_absorbing_fullMemoryPathLaw [DecidableEq X] [Nonempty X]
    (φ : X → ℝ) (ε : ℝ) [NeZero N] (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c)) :
    ∀ᵐ ω ∂(fullMemoryPathLaw ν₀ F M sel), Monotone (fun t ↦ levelNat φ ε (ω t)) ∧
      ∀ t s : ℕ, t ≤ s → ω t ∈ OmegaStar φ ε N → ω s ∈ OmegaStar φ ε N := by
  rw [fullMemoryPathLaw_def]
  exact monotone_level_and_absorbing_adaptivePathLaw φ ε ν₀
    (fun t h ↦ genKernelToPMF (F t h)) sel hsel

end HistoryMarkovProperty

/-! ### 3. Full-memory uniform positivity, convergence, and layered bound -/

section FullMemoryConvergenceAndLayeredBound

/-- Full-memory uniform positivity: uniform floor $\alpha > 0$ on every history's terminal-pool
proposal distribution. -/
def HasFullUniformPositivity {X : Type*} [Fintype X] {N : ℕ} (α : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) : Prop :=
  ∀ (t : ℕ) (h : Fin (t + 1) → Population X N),
    HasUniformFloor α (genKernelToPMF (F t h) (h (Fin.last t)))
lemma hasFullUniformPositivity_def {X : Type*} [Fintype X] {N : ℕ} (α : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) :
    HasFullUniformPositivity α F = ∀ (t : ℕ) (h : Fin (t + 1) → Population X N),
      HasUniformFloor α (genKernelToPMF (F t h) (h (Fin.last t))) := (rfl)
@[simp] lemma hasFullUniformPositivity_iff {X : Type*} [Fintype X] {N : ℕ} {α : ℝ}
    {F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N} :
    HasFullUniformPositivity α F ↔ ∀ (t : ℕ) (h : Fin (t + 1) → Population X N),
      HasUniformFloor α (genKernelToPMF (F t h) (h (Fin.last t))) := (Iff.rfl)

/-- Escape probability $q_k^0 = \alpha |A_k^+|$ of non-adaptive uniform exploration at floor
$\alpha$. -/
noncomputable def uniformBaselineEscapeProb {X : Type*} [Fintype X] (α : ℝ) (φ : X → ℝ)
    (k : Fin (numLevels φ)) : ℝ := α * (Set.ncard (escapeSet φ k) : ℝ)
lemma uniformBaselineEscapeProb_def {X : Type*} [Fintype X] (α : ℝ) (φ : X → ℝ)
    (k : Fin (numLevels φ)) :
    uniformBaselineEscapeProb α φ k = α * (Set.ncard (escapeSet φ k) : ℝ) := (rfl)
@[simp] lemma uniformBaselineEscapeProb_apply {X : Type*} [Fintype X] (α : ℝ) (φ : X → ℝ)
    (k : Fin (numLevels φ)) :
    uniformBaselineEscapeProb α φ k = α * (Set.ncard (escapeSet φ k) : ℝ) := (rfl)

section EscapeDefsAndBounds
variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

/-- Full-memory convergence and geometric tail: under elitist top-$N$ selection and
`HasFullUniformPositivity α F` with $\varepsilon \ge 0$ and $M \ge 1$, $\tau_\varepsilon$ has
geometric tail $(1 - \beta)^T$ with $\beta = 1 - (1 - \alpha)^M$, is a.s.\ finite, integrable, and
satisfies $\mathbb{E}[\tau_\varepsilon] \le 1 / \beta$. -/
theorem full_conv [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasFullUniformPositivity α F) :
    let β : ℝ := batchEscapeProb α M
    0 < β ∧ β ≤ 1 ∧
      (∀ T : ℕ, (fullMemoryPathLaw ν₀ F M sel).real
        {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} ≤
        (1 - β) ^ T) ∧
      (∀ᵐ ω ∂(fullMemoryPathLaw ν₀ F M sel), hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ))
        (fullMemoryPathLaw ν₀ F M sel) ∧
      (∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(fullMemoryPathLaw ν₀ F M sel) ≤ 1 / β) := by
  let F' : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun t h _ ↦ genKernelToPMF (F t h) (h (Fin.last t))
  have hlaw : fullMemoryPathLaw ν₀ F M sel = adaptivePathLaw ν₀ F' M sel := by
    rw [fullMemoryPathLaw_def]; rfl
  rw [hlaw]; exact base_conv_adaptive φ hε hM ν₀ F' sel hsel fun t h _ ↦ hpos t h

/-- Under elitism and `HasFullUniformPositivity`, every intermediate level hitting time
$\tau_j$ ($j \le K(\varepsilon)$) is almost surely finite under `fullMemoryPathLaw`. -/
theorem ae_levelHittingTime_lt_top_of_fullUniformPositivity [DecidableEq X] (φ : X → ℝ)
    {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M) (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasFullUniformPositivity α F)
    {j : ℕ} (hj : j ≤ (targetLevel φ ε).1) :
    ∀ᵐ ω ∂(fullMemoryPathLaw ν₀ F M sel),
      levelHittingTime φ ε (fun t ω' ↦ ω' t) j ω < ⊤ := by
  obtain ⟨_, _, _, hae_fin, _, _⟩ := full_conv φ hε hM ν₀ F sel hsel hpos
  filter_upwards [hae_fin] with ω hω
  rw [hittingTime_eq_levelHittingTime_targetLevel] at hω
  exact (MeasureTheory.hittingAfter_anti _ 0 (Set.Ici_subset_Ici.mpr hj) ω).trans_lt hω

/-- Worst-case single-proposal full-memory escape probability $q_k^\infty$ at fitness level $k$. -/
noncomputable def fullSingleEscapeProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) : ℝ :=
  sInf {r : ℝ | ∃ (t : ℕ) (h : Fin (t + 1) → Population X N), level φ ε (h (Fin.last t)) = k ∧
    r = pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k)}
lemma fullSingleEscapeProb_def (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) : fullSingleEscapeProb φ ε F k =
      sInf {r : ℝ | ∃ (t : ℕ) (h : Fin (t + 1) → Population X N), level φ ε (h (Fin.last t)) = k ∧
        r = pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k)} := (rfl)

/-- Batch full-memory escape probability $p_k^\infty = 1 - (1 - q_k^\infty)^M$ at level $k$. -/
noncomputable def fullBatchEscapeProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (k : Fin (numLevels φ)) : ℝ := batchEscapeProb (fullSingleEscapeProb φ ε F k) M
lemma fullBatchEscapeProb_def (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (k : Fin (numLevels φ)) :
    fullBatchEscapeProb φ ε F M k = batchEscapeProb (fullSingleEscapeProb φ ε F k) M := (rfl)
@[simp] lemma fullBatchEscapeProb_apply (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (k : Fin (numLevels φ)) :
    fullBatchEscapeProb φ ε F M k = batchEscapeProb (fullSingleEscapeProb φ ε F k) M := (rfl)

/-- Nonnegativity $0 \le q_k^\infty$ of `fullSingleEscapeProb`. -/
theorem fullSingleEscapeProb_nonneg (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) : 0 ≤ fullSingleEscapeProb φ ε F k :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _
/-- Pointwise lower-bound property $q_k^\infty \le F(h)(A_k^+ \mid \mathrm{last}(h))$ when
$\ell(\mathrm{last}(h)) = k$. -/
theorem fullSingleEscapeProb_le_pmfSetProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) (t : ℕ) {h : Fin (t + 1) → Population X N}
    (hh : level φ ε (h (Fin.last t)) = k) :
    fullSingleEscapeProb φ ε F k ≤
      pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k) :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _⟩ ⟨t, h, hh, rfl⟩
/-- Upper bound $q_k^\infty \le 1$ on `fullSingleEscapeProb`. -/
theorem fullSingleEscapeProb_le_one (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) : fullSingleEscapeProb φ ε F k ≤ 1 := by
  by_cases hne : ∃ P : Population X N, level φ ε P = k
  · obtain ⟨P, hP⟩ := hne
    exact (fullSingleEscapeProb_le_pmfSetProb φ ε F k 0 (h := fun _ ↦ P) hP).trans
      (pmfSetProb_le_one _ _)
  · have hEmpty : {r : ℝ | ∃ (t : ℕ) (h : Fin (t + 1) → Population X N),
        level φ ε (h (Fin.last t)) = k ∧
          r = pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun t h hh _ ↦ hne ⟨h (Fin.last t), hh⟩
    rw [fullSingleEscapeProb_def, hEmpty, Real.sInf_empty]; norm_num
/-- Under `HasFullUniformPositivity α F`, $\alpha |A_k^+| \le q_k^\infty$ at inhabited levels. -/
theorem mul_ncard_le_fullSingleEscapeProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    {α : ℝ} (hpos : HasFullUniformPositivity α F) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) :
    α * (Set.ncard (escapeSet φ k) : ℝ) ≤ fullSingleEscapeProb φ ε F k := by
  obtain ⟨P₀, hP₀⟩ := hk; rw [fullSingleEscapeProb_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (F 0 (fun _ ↦ P₀)) P₀) (escapeSet φ k),
    0, fun _ ↦ P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨t, h, -, rfl⟩; exact mul_ncard_le_pmfSetProb (hpos t h) (escapeSet φ k)
/-- Strict positivity $q_k^\infty > 0$ at every inhabited transient level $k < K(\varepsilon)$. -/
theorem fullSingleEscapeProb_pos (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    {α : ℝ} (hpos : HasFullUniformPositivity α F) {k : Fin (numLevels φ)}
    (hkt : k < targetLevel φ ε) (hk : ∃ P : Population X N, level φ ε P = k) :
    0 < fullSingleEscapeProb φ ε F k := by
  obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
  have hncard_pos : 0 < Set.ncard (escapeSet φ k) := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨x, by rw [mem_escapeSet_iff]; exact ((lt_targetLevel_iff φ hε).mp hkt).trans_le hx⟩
  obtain ⟨P₀, hP₀⟩ := hk
  exact (mul_pos (hpos 0 (fun _ ↦ P₀)).pos (Nat.cast_pos.mpr hncard_pos)).trans_le
    (mul_ncard_le_fullSingleEscapeProb φ ε F hpos ⟨P₀, hP₀⟩)

/-- Layered hitting-time bound under full memory:
$\mathbb{E}[\tau_\varepsilon \mid P_0] \le \sum_{k = \ell(P_0)}^{K(\varepsilon) - 1}
1 / p_k^\infty$. -/
theorem full_htb [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (P₀ : Population X N) (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasFullUniformPositivity α F) :
    let μ := fullMemoryPathLaw (Measure.dirac P₀) F M sel
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 1 / fullBatchEscapeProb φ ε F M k := by
  have hae_init : ∀ᵐ ω ∂(fullMemoryPathLaw (Measure.dirac P₀) F M sel), ω 0 = P₀ := by
    rw [ae_iff, show (fullMemoryPathLaw (Measure.dirac P₀) F M sel)
        {ω : ℕ → Population X N | ¬ ω 0 = P₀} =
        ((fullMemoryPathLaw (Measure.dirac P₀) F M sel).map (fun ω ↦ ω 0)) {P₀}ᶜ by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]; rfl,
      fullMemoryPathLaw_map_eval_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
  have hae_mono : ∀ᵐ ω ∂(fullMemoryPathLaw (Measure.dirac P₀) F M sel),
      Monotone (fun t ↦ levelNat φ ε (ω t)) :=
    (monotone_level_and_absorbing_fullMemoryPathLaw φ ε (Measure.dirac P₀) F sel hsel).mono
      fun _ h ↦ h.1
  obtain ⟨_, _, _, hae_fin, _, _⟩ := full_conv φ hε hM (Measure.dirac P₀) F sel hsel hpos
  refine layered_hittingTime_bound (fullMemoryPathLaw (Measure.dirac P₀) F M sel) φ ε P₀
    (fullBatchEscapeProb φ ε F M) hae_init hae_mono hae_fin (fun k hk ↦ ?_)
    (fun k _ ↦ batchEscapeProb_le_one (fullSingleEscapeProb_le_one φ ε F k) M) (fun k hk t ↦ ?_)
  · rw [Finset.mem_Ico] at hk
    exact batchEscapeProb_pos (fullSingleEscapeProb_pos φ hε F hpos hk.2
      (exists_population_at_level_of_le φ ε hk.1 hk.2.le))
      (fullSingleEscapeProb_le_one φ ε F k) hM
  · rw [Finset.mem_Ico] at hk; rw [fullMemoryPathLaw_def]
    refine (adaptivePathLaw_condExp_succ_ge (Measure.dirac P₀)
      (fun t h ↦ genKernelToPMF (F t h)) sel t
      {ω | levelNat φ ε (ω t) = k.1} {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}
      fun ω hω ↦ ?_).mono fun _ h hω' ↦ h hω'
    let hist : Fin (t + 1) → Population X N := fun i ↦ ω i.1
    have hlast : hist (Fin.last t) = ω t := rfl
    have hlev : level φ ε (hist (Fin.last t)) = k := Fin.ext (hlast ▸ hω)
    have hp_le := batchEscapeProb_mono
      (hlast ▸ fullSingleEscapeProb_le_pmfSetProb φ ε F k t hlev) (pmfSetProb_le_one _ _) M
    exact (ENNReal.ofReal_le_ofReal hp_le).trans
      (stepPMF_toMeasure_level_ge_succ φ ε M sel (ω t) (hsel (ω t))
        (genKernelToPMF (F t hist) (ω t)) hk.2)

/-- Expanded form $\sum_{k = \ell(P_0)}^{K(\varepsilon) - 1} 1 / (1 - (1 - q_k^\infty)^M)$ of
`full_htb`. -/
theorem full_htb_explicit [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (P₀ : Population X N) (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasFullUniformPositivity α F) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(fullMemoryPathLaw (Measure.dirac P₀) F M sel) ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / (1 - (1 - fullSingleEscapeProb φ ε F k) ^ M) := by
  simpa only [fullBatchEscapeProb_apply, batchEscapeProb_def] using
    full_htb φ hε hM P₀ F sel hsel hpos

/-- For $\alpha = 1 / |X|$, `uniformBaselineEscapeProb` equals `pmfSetProb (uniformPMF X) A_k^+`. -/
theorem uniformBaselineEscapeProb_inv_card_eq (φ : X → ℝ) (k : Fin (numLevels φ)) :
    uniformBaselineEscapeProb (1 / (Fintype.card X : ℝ)) φ k =
      pmfSetProb (uniformPMF X) (escapeSet φ k) := by
  classical
  have hfin : (escapeSet φ k).Finite := Set.toFinite _
  rw [uniformBaselineEscapeProb_apply, pmfSetProb_eq_sum, Set.ncard_eq_toFinset_card _ hfin]
  have hsum : ∑ x : X, (escapeSet φ k).indicator (fun y ↦ (uniformPMF X y).toReal) x =
      ∑ _x ∈ hfin.toFinset, (1 / (Fintype.card X : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ hfin.toFinset)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset hfin).mp hx), toReal_uniformPMF_apply,
        one_div]
    · exact fun x _ hx ↦ Set.indicator_of_notMem (by simpa [Set.Finite.mem_toFinset] using hx) _
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_comm]
/-- Under `HasFullUniformPositivity α F`, $q_k^0 \le q_k^\infty$ at every inhabited level $k$. -/
theorem uniformBaselineEscapeProb_le_fullSingleEscapeProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    {α : ℝ} (hpos : HasFullUniformPositivity α F) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) :
    uniformBaselineEscapeProb α φ k ≤ fullSingleEscapeProb φ ε F k :=
  mul_ncard_le_fullSingleEscapeProb φ ε F hpos hk
/-- Under `HasFullUniformPositivity α F`, the full-memory layered hitting-time bound is at most the
uniform-exploration baseline bound $\sum_{k = \ell(P_0)}^{K(\varepsilon) - 1}
1 / (1 - (1 - q_k^0)^M)$. -/
theorem sum_inv_fullBatchEscapeProb_le_uniformBaseline (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (hpos : HasFullUniformPositivity α F) :
    ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 1 / fullBatchEscapeProb φ ε F M k ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / batchEscapeProb (uniformBaselineEscapeProb α φ k) M := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hinh := exists_population_at_level_of_le φ ε hk.1 hk.2.le
  obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
  have hncard_pos : 0 < Set.ncard (escapeSet φ k) := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨x, by rw [mem_escapeSet_iff]; exact ((lt_targetLevel_iff φ hε).mp hk.2).trans_le hx⟩
  have hq0_pos : 0 < uniformBaselineEscapeProb α φ k :=
    mul_pos (hpos 0 (fun _ ↦ P₀)).pos (Nat.cast_pos.mpr hncard_pos)
  have hq_le := uniformBaselineEscapeProb_le_fullSingleEscapeProb φ ε F hpos hinh
  have hqInf_le_one := fullSingleEscapeProb_le_one φ ε F k
  exact one_div_le_one_div_of_le (batchEscapeProb_pos hq0_pos (hq_le.trans hqInf_le_one) hM)
    (batchEscapeProb_mono hq_le hqInf_le_one M)
/-- Expected hitting time under full memory bounded by the uniform-exploration baseline sum. -/
theorem full_htb_le_uniformBaseline [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasFullUniformPositivity α F) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(fullMemoryPathLaw (Measure.dirac P₀) F M sel) ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / batchEscapeProb (uniformBaselineEscapeProb α φ k) M :=
  (full_htb φ hε hM P₀ F sel hsel hpos).trans
    (sum_inv_fullBatchEscapeProb_le_uniformBaseline φ hε hM P₀ F hpos)
end EscapeDefsAndBounds
end FullMemoryConvergenceAndLayeredBound

/-! ### 4. Regret-to-sojourn conversion and small-$M q_k^\infty$ asymptotics -/

section RegretToSojourn

/-- Exact analytical regret-to-sojourn conversion: for $q_\infty > 0$, $M \ge 1$,
$q^{(s)} \in [0, 1]$, and summable $r_s \ge 0$ with $q_\infty (1 - r_s) \le q^{(s)}$, each
survival product $\prod_{j < s} (1 - p^{(j)})$ is at most $e^{M q_\infty R_\infty - M q_\infty s}$,
the series is summable, and its sum is at most
$e^{M q_\infty R_\infty} / (1 - e^{-M q_\infty})$. -/
theorem regret_to_sojourn_tsum_le {qInf : ℝ} (hqInf : 0 < qInf) {M : ℕ} (hM : 1 ≤ M)
    (qSeq : ℕ → ℝ) (hqSeq : ∀ s : ℕ, 0 ≤ qSeq s ∧ qSeq s ≤ 1)
    (r : ℕ → ℝ) (hr0 : ∀ s : ℕ, 0 ≤ r s) (hr_sum : Summable r)
    (hreg : ∀ s : ℕ, qInf * (1 - r s) ≤ qSeq s) :
    (∀ s : ℕ, ∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M) ≤
        Real.exp ((M : ℝ) * qInf * (∑' i : ℕ, r i) - (M : ℝ) * qInf * (s : ℝ))) ∧
      Summable (fun s : ℕ ↦ ∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M)) ∧
      (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M)) ≤
        Real.exp ((M : ℝ) * qInf * (∑' i : ℕ, r i)) / (1 - Real.exp (-(M : ℝ) * qInf))) := by
  have hMq_pos : 0 < (M : ℝ) * qInf :=
    mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)) hqInf
  have hprod_le : ∀ s : ℕ, ∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M) ≤
      Real.exp ((M : ℝ) * qInf * (∑' i : ℕ, r i) - (M : ℝ) * qInf * (s : ℝ)) := fun s ↦ by
    have hfactor : ∀ j : ℕ, 1 - batchEscapeProb (qSeq j) M ≤ Real.exp (-(M : ℝ) * qSeq j) :=
      fun j ↦ by
        have h1 : 1 - batchEscapeProb (qSeq j) M = (1 - qSeq j) ^ M := by
          rw [batchEscapeProb_def]; ring
        have h2 : 1 - qSeq j ≤ Real.exp (-qSeq j) := by
          have := Real.add_one_le_exp (-qSeq j); linarith
        rw [h1]
        calc (1 - qSeq j) ^ M ≤ (Real.exp (-qSeq j)) ^ M :=
              pow_le_pow_left₀ (sub_nonneg.mpr (hqSeq j).2) h2 M
          _ = Real.exp (-(M : ℝ) * qSeq j) := by rw [← Real.exp_nat_mul]; ring_nf
    have hprod_exp : ∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M) ≤
        Real.exp (∑ j ∈ Finset.range s, -(M : ℝ) * qSeq j) := by
      calc ∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M)
          ≤ ∏ j ∈ Finset.range s, Real.exp (-(M : ℝ) * qSeq j) := by
            gcongr with j _
            · intro i _; exact sub_nonneg.mpr (batchEscapeProb_le_one (hqSeq i).2 M)
            · exact hfactor j
        _ = Real.exp (∑ j ∈ Finset.range s, -(M : ℝ) * qSeq j) := (Real.exp_sum _ _).symm
    have hsum_exp : ∑ j ∈ Finset.range s, -(M : ℝ) * qSeq j ≤
        (M : ℝ) * qInf * (∑' i : ℕ, r i) - (M : ℝ) * qInf * (s : ℝ) := by
      have hstep : ∀ j ∈ Finset.range s,
          -(M : ℝ) * qSeq j ≤ (M : ℝ) * qInf * r j - (M : ℝ) * qInf := fun j _ ↦ by
        have := mul_le_mul_of_nonneg_left (hreg j) (Nat.cast_nonneg (α := ℝ) M); linarith
      have hpart : ∑ j ∈ Finset.range s, r j ≤ ∑' i : ℕ, r i :=
        hr_sum.sum_le_tsum (Finset.range s) fun i _ ↦ hr0 i
      calc ∑ j ∈ Finset.range s, -(M : ℝ) * qSeq j
          ≤ ∑ j ∈ Finset.range s, ((M : ℝ) * qInf * r j - (M : ℝ) * qInf) := Finset.sum_le_sum hstep
        _ = (M : ℝ) * qInf * (∑ j ∈ Finset.range s, r j) - (M : ℝ) * qInf * (s : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_comm (s : ℝ)]
        _ ≤ (M : ℝ) * qInf * (∑' i : ℕ, r i) - (M : ℝ) * qInf * (s : ℝ) := by gcongr
    exact hprod_exp.trans (Real.exp_le_exp.mpr hsum_exp)
  let c : ℝ := Real.exp ((M : ℝ) * qInf * (∑' i : ℕ, r i))
  let ρ : ℝ := Real.exp (-(M : ℝ) * qInf)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hrhs_eq : ∀ s : ℕ,
      Real.exp ((M : ℝ) * qInf * (∑' i : ℕ, r i) - (M : ℝ) * qInf * (s : ℝ)) = c * ρ ^ s :=
    fun s ↦ by simp only [c, ρ]; rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have hgeom_sum : Summable (fun s : ℕ ↦ c * ρ ^ s) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left c
  have hsum : Summable (fun s : ℕ ↦ ∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M)) :=
    Summable.of_nonneg_of_le
      (fun s ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (batchEscapeProb_le_one (hqSeq j).2 M))
      (fun s ↦ (hprod_le s).trans_eq (hrhs_eq s)) hgeom_sum
  have htsum_le : ∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M)) ≤
      c / (1 - ρ) := by
    calc ∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - batchEscapeProb (qSeq j) M))
        ≤ ∑' s : ℕ, c * ρ ^ s :=
          hsum.tsum_le_tsum (fun s ↦ (hprod_le s).trans_eq (hrhs_eq s)) hgeom_sum
      _ = c * (∑' s : ℕ, ρ ^ s) := tsum_mul_left
      _ = c / (1 - ρ) := by rw [tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  exact ⟨hprod_le, hsum, htsum_le⟩

section RegretProcessBounds
variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X] {N M : ℕ} [NeZero N]

/-- Trajectory-level regret-to-sojourn bound on `fullMemoryPathLaw` at transient level
$k < K(\varepsilon)$: summable per-round escape regret yields a.s.\ finite, integrable sojourn at
level $k$ with expectation at most $e^{M q_\infty R_\infty} / (1 - e^{-M q_\infty})$. -/
theorem regret_to_sojourn_fullMemory (φ : X → ℝ) (ε : ℝ) (hM : 1 ≤ M)
    (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) {k : Fin (numLevels φ)} (hk : k < targetLevel φ ε)
    {qInf : ℝ} (hqInf : 0 < qInf) (qSeq : ℕ → ℝ) (hqSeq : ∀ s : ℕ, 0 ≤ qSeq s ∧ qSeq s ≤ 1)
    (r : ℕ → ℝ) (hr0 : ∀ s : ℕ, 0 ≤ r s) (hr_sum : Summable r)
    (hreg : ∀ s : ℕ, qInf * (1 - r s) ≤ qSeq s)
    (hesc : ∀ (t₀ s : ℕ) (ω : ℕ → Population X N),
      levelHittingTime φ ε (fun t ω' ↦ ω' t) k.1 ω = (t₀ : WithTop ℕ) →
      levelNat φ ε (ω (t₀ + s)) = k.1 →
      qSeq s ≤ pmfSetProb (genKernelToPMF (F (t₀ + s) (fun i ↦ ω i.1)) (ω (t₀ + s)))
        (escapeSet φ k)) :
    let μ := fullMemoryPathLaw ν₀ F M sel
    let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
    (∀ᵐ ω ∂μ, levelSojourn φ ε Pseq k.1 ω < ⊤) ∧
      Integrable (fun ω ↦ ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) ∂μ ≤
        Real.exp ((M : ℝ) * qInf * (∑' i : ℕ, r i)) / (1 - Real.exp (-(M : ℝ) * qInf))) := by
  let μ := fullMemoryPathLaw ν₀ F M sel
  let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
  obtain ⟨_, hsum_surv, htsum_le⟩ :=
    regret_to_sojourn_tsum_le hqInf hM qSeq hqSeq r hr0 hr_sum hreg
  have hmono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (Pseq t ω)) :=
    (monotone_level_and_absorbing_fullMemoryPathLaw φ ε ν₀ F sel hsel).mono fun _ h ↦ h.1
  have hpSeq : ∀ s : ℕ, 0 ≤ batchEscapeProb (qSeq s) M ∧ batchEscapeProb (qSeq s) M ≤ 1 :=
    fun s ↦ ⟨batchEscapeProb_nonneg (hqSeq s).1 (hqSeq s).2 M,
      batchEscapeProb_le_one (hqSeq s).2 M⟩
  have hstep : ∀ (t₀ s : ℕ) (B : Set (ℕ → Population X N)),
      MeasurableSet[Filtration.piLE (t₀ + s)] B →
      B ⊆ {ω : ℕ → Population X N | levelHittingTime φ ε Pseq k.1 ω = (t₀ : WithTop ℕ) ∧
        levelNat φ ε (Pseq (t₀ + s) ω) = k.1} →
      μ.real (B ∩ {ω : ℕ → Population X N | levelNat φ ε (Pseq (t₀ + s + 1) ω) ≤ k.1}) ≤
        (1 - batchEscapeProb (qSeq s) M) * μ.real B := fun t₀ s B hB hBsub ↦ by
    let C_esc : Set (Population X N) := {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}
    let C_stay : Set (Population X N) := {P' : Population X N | levelNat φ ε P' ≤ k.1}
    have hstay_compl : C_stay = C_escᶜ := by ext P'; simp [C_stay, C_esc]
    dsimp only [μ, Pseq]; rw [fullMemoryPathLaw_def]
    refine adaptivePathLaw_inter_succ_le_real ν₀ (fun t h ↦ genKernelToPMF (F t h)) sel
      (t₀ + s) hB C_stay (sub_nonneg.mpr (hpSeq s).2) fun ω hωB ↦ ?_
    obtain ⟨ht₀, hLk⟩ := hBsub hωB
    let p : PMF X := genKernelToPMF (F (t₀ + s) (fun i ↦ ω i.1)) (ω (t₀ + s))
    have hp_le : batchEscapeProb (qSeq s) M ≤ batchEscapeProb (pmfSetProb p (escapeSet φ k)) M :=
      batchEscapeProb_mono (hesc t₀ s ω ht₀ hLk) (pmfSetProb_le_one p _) M
    have hesc_meas : ENNReal.ofReal (batchEscapeProb (qSeq s) M) ≤
        (stepPMF M sel (genKernelToPMF (F (t₀ + s) (fun i ↦ ω i.1))) (ω (t₀ + s))).toMeasure
          C_esc :=
      (ENNReal.ofReal_le_ofReal hp_le).trans
        (stepPMF_toMeasure_level_ge_succ φ ε M sel (ω (t₀ + s)) (hsel (ω (t₀ + s))) p hk)
    let νstep := (stepPMF M sel (genKernelToPMF (F (t₀ + s) (fun i ↦ ω i.1)))
      (ω (t₀ + s))).toMeasure
    have hcompl_eq : νstep C_stay = 1 - νstep C_esc := by
      rw [hstay_compl]
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
        (by rw [add_comm, measure_add_measure_compl MeasurableSet.of_discrete, measure_univ])
    rw [hcompl_eq, ENNReal.ofReal_sub 1 (hpSeq s).1, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hesc_meas 1
  obtain ⟨_, hae_soj, hint_soj, hint_le⟩ := inhomogeneous_sojourn_le μ Filtration.piLE φ ε Pseq
    Filtration.adapted_piLE k.1 hmono (fun s ↦ batchEscapeProb (qSeq s) M) hpSeq hsum_surv hstep
  exact ⟨hae_soj, hint_soj, hint_le.trans htsum_le⟩

/-- Hitting-time difference form $\mathbb{E}[\tau_{k + 1} - \tau_k] \le
e^{M q_\infty R_\infty} / (1 - e^{-M q_\infty})$ when $\tau_k < \infty$ almost surely. -/
theorem regret_to_sojourn_hittingTime_fullMemory (φ : X → ℝ) (ε : ℝ) (hM : 1 ≤ M)
    (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) {k : Fin (numLevels φ)} (hk : k < targetLevel φ ε)
    (hfin_k : ∀ᵐ ω ∂(fullMemoryPathLaw ν₀ F M sel),
      levelHittingTime φ ε (fun t ω' ↦ ω' t) k.1 ω < ⊤)
    {qInf : ℝ} (hqInf : 0 < qInf) (qSeq : ℕ → ℝ) (hqSeq : ∀ s : ℕ, 0 ≤ qSeq s ∧ qSeq s ≤ 1)
    (r : ℕ → ℝ) (hr0 : ∀ s : ℕ, 0 ≤ r s) (hr_sum : Summable r)
    (hreg : ∀ s : ℕ, qInf * (1 - r s) ≤ qSeq s)
    (hesc : ∀ (t₀ s : ℕ) (ω : ℕ → Population X N),
      levelHittingTime φ ε (fun t ω' ↦ ω' t) k.1 ω = (t₀ : WithTop ℕ) →
      levelNat φ ε (ω (t₀ + s)) = k.1 →
      qSeq s ≤ pmfSetProb (genKernelToPMF (F (t₀ + s) (fun i ↦ ω i.1)) (ω (t₀ + s)))
        (escapeSet φ k)) :
    let μ := fullMemoryPathLaw ν₀ F M sel
    let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
    (∀ᵐ ω ∂μ, levelHittingTime φ ε Pseq (k.1 + 1) ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (levelHittingTime φ ε Pseq (k.1 + 1) ω) : ℝ) -
        (ENat.toNat (levelHittingTime φ ε Pseq k.1 ω) : ℝ)) μ ∧
      (∫ ω, ((ENat.toNat (levelHittingTime φ ε Pseq (k.1 + 1) ω) : ℝ) -
        (ENat.toNat (levelHittingTime φ ε Pseq k.1 ω) : ℝ)) ∂μ ≤
        Real.exp ((M : ℝ) * qInf * (∑' i : ℕ, r i)) / (1 - Real.exp (-(M : ℝ) * qInf))) := by
  let μ := fullMemoryPathLaw ν₀ F M sel
  let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
  obtain ⟨hae_soj, hint_soj, hint_le⟩ :=
    regret_to_sojourn_fullMemory φ ε hM ν₀ F sel hsel hk hqInf qSeq hqSeq r hr0 hr_sum hreg hesc
  have hmono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (Pseq t ω)) :=
    (monotone_level_and_absorbing_fullMemoryPathLaw φ ε ν₀ F sel hsel).mono fun _ h ↦ h.1
  have hae_fin1 : ∀ᵐ ω ∂μ, levelHittingTime φ ε Pseq (k.1 + 1) ω < ⊤ := by
    filter_upwards [hmono, hfin_k, hae_soj] with ω hω hτk hsoj
    by_contra htop
    have hτ_eq : levelHittingTime φ ε Pseq (k.1 + 1) ω = ⊤ := top_unique (not_lt.mp htop)
    obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hτk.ne
    have hLt₀ : k.1 ≤ levelNat φ ε (Pseq t₀ ω) := by
      have hle : levelHittingTime φ ε Pseq k.1 ω ≤ WithTop.some t₀ := le_of_eq ht₀.symm
      rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
      obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle; exact (Set.mem_Ici.mp hj).trans (hω hjt)
    have hlt_all : ∀ t : ℕ, levelNat φ ε (Pseq t ω) < k.1 + 1 := fun t ↦ by
      simpa using MeasureTheory.hittingAfter_eq_top_iff.mp hτ_eq t (Nat.zero_le t)
    have hsub : Set.Ici t₀ ⊆ {t : ℕ | levelNat φ ε (Pseq t ω) = k.1} := fun t ht ↦
      le_antisymm (Nat.lt_succ_iff.mp (hlt_all t)) (hLt₀.trans (hω ht))
    exact hsoj.ne (by rw [levelSojourn_apply, ((Set.Ici_infinite t₀).mono hsub).encard_eq])
  have hae_diff : (fun ω ↦ ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) =ᵐ[μ]
      fun ω ↦ (ENat.toNat (levelHittingTime φ ε Pseq (k.1 + 1) ω) : ℝ) -
        (ENat.toNat (levelHittingTime φ ε Pseq k.1 ω) : ℝ) := by
    filter_upwards [hmono, hae_fin1] with ω hω hfin1
    exact levelSojourn_toNat_eq_hittingTime_sub φ ε Pseq k.1 ω hω hfin1
  refine ⟨hae_fin1, hint_soj.congr hae_diff, ?_⟩
  rw [← integral_congr_ae hae_diff]; exact hint_le

end RegretProcessBounds

section OnlineRemarkAsymptotics

private lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
  rw [sub_pos, Real.exp_lt_one_iff]; linarith

/-- Strict inequality $1 - e^{-x} < x$ for every $x > 0$. -/
theorem one_sub_exp_neg_lt_self {x : ℝ} (hx : 0 < x) : 1 - Real.exp (-x) < x := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne'); linarith

/-- Replacing $1 - e^{-x}$ by $x$ in the denominator strictly underestimates the exact
regret-to-sojourn bound whenever $x > 0$. -/
theorem exp_mul_div_lt_regretSojournBound {x : ℝ} (hx : 0 < x) (R : ℝ) :
    Real.exp (x * R) / x < Real.exp (x * R) / (1 - Real.exp (-x)) :=
  div_lt_div_of_pos_left (Real.exp_pos _) (one_sub_exp_neg_pos hx) (one_sub_exp_neg_lt_self hx)

/-- Small-$M q_k^\infty$ asymptotic: $x \cdot \frac{e^{x R}}{1 - e^{-x}} \to 1$ as $x \to 0^+$. -/
theorem tendsto_mul_regretSojournBound_nhdsGT_zero (R : ℝ) :
    Tendsto (fun x : ℝ ↦ x * (Real.exp (x * R) / (1 - Real.exp (-x)))) (𝓝[>] 0) (𝓝 1) := by
  have hslope : Tendsto (slope Real.exp 0) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hasDerivAt_iff_tendsto_slope_left_right.mp (Real.hasDerivAt_exp 0)).2
  have hdiv : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[>] 0) (𝓝 1) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp [slope_def_field]
  have hinv : Tendsto (fun x : ℝ ↦ x / (Real.exp x - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa [inv_div] using hdiv.inv₀ one_ne_zero
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (x * R + x)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ Real.exp (x * R + x)) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have hprod := hinv.mul hexp; rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have h1 : 1 - Real.exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  have h2 : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne'
  have hid : (1 - Real.exp (-x)) * Real.exp x = Real.exp x - 1 := by
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.exp_add]; field_simp [h1, h2]; rw [← hid]; ring

/-- Per-step regret $r_s = (s + 1)^{-1 - \delta}$ is summable whenever $\delta > 0$. -/
theorem summable_regret_rpow_neg_one_sub {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun s : ℕ ↦ ((s + 1 : ℕ) : ℝ) ^ (-1 - δ)) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-1 - δ)) 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))

/-- Borderline $O(\sqrt{T})$ cumulative-regret decay $r_s = (s + 1)^{-1/2}$ is not summable. -/
theorem not_summable_regret_inv_sqrt :
    ¬ Summable (fun s : ℕ ↦ ((s + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) 1, Real.summable_nat_rpow]
  norm_num

end OnlineRemarkAsymptotics
end RegretToSojourn

end Papers.arxiv_2607_22211
