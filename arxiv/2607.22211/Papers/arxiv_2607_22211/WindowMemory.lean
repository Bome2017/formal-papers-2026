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
public import Papers.arxiv_2607_22211.ProfileAnalysis

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Finite-Window Memory Markov Chain, Monotonicity, and Memory Hierarchy

Formalization of Sections 4.2–4.4 (`paper-FINAL-for-SubmissionArxiv.tex`, ll. 1109–1427) of
Fackeldey & Schütte (`arXiv:2607.22211`), proved under standard Lean axioms.

## Main declarations

- **Window kernel & Markov property**:
  `lastPool`, `paddedWindow`, `windowPathLaw`, `windowProcess`, `windowShift`, `windowStepKernel`,
  `windowFiltration`, `isMarkovChain_windowProcess`, `isMarkovChain_windowProcess_natural`,
  `windowPathLaw_one_eq_staticChainLaw`.
- **Uniform positivity, escape probabilities, and layered bound**: `HasWindowUniformPositivity`,
  `windowSingleEscapeProb`, `windowBatchEscapeProb`, `window_conv`, `window_htb`.
- **Monotonicity, counterexample & single-level exactness**: `dropOldest`, `IsMonotoneLearner`,
  `windowSingleEscapeProb_mono`,
  `windowLayeredBound_anti`, `exists_counterexample_monotoneLearner_expected_hittingTime`,
  `expected_hittingTime_anti_of_single_transient_level`.
- **Chain, hierarchy, limit & difficulty**: `limitSingleEscapeProb`, `limitBatchEscapeProb`,
  `monotone_chain_windowEscapeProb`, `memory_hierarchy_layeredBound`, `tendsto_windowLayeredBound`,
  `memoryAdjustedDifficulty`, `memoryAdjustedDifficulty_anti`.

## Source correspondence & errata

Source ll. 1109–1427: `\label{def:m-kernel}` (1111–1119), `\label{thm:m-markov}` & Remark
(1121–1141), `\label{ass:m-pos}`/`\label{def:m-qk}`/`\label{thm:m-htb}` (1145–1178),
`\label{ass:mono}`/`\label{thm:mono}` (1187–1231), `\label{cor:chain}` (1233–1241),
`\label{thm:hierarchy}`/`\label{thm:limit}`/difficulty (1363–1406). Erratum in `\label{thm:mono}`
(1209–1231): `IsMonotoneLearner` yields `windowLayeredBound_anti`, not literal `𝔼[τ_ε]`
monotonicity; on `X = Fin 4`, `N = 1`, `M = 1`, `φ i = i`, `ε = 0`, `𝔼[τ_0]` increases strictly
from `208 / 49` (`m = 1`) to `736 / 49` (`m = 2`)
(`exists_counterexample_monotoneLearner_expected_hittingTime`). Exact antitone ordering holds for a
single transient level with depth-constant level-`ℓ(P₀)` escape probability
(`expected_hittingTime_anti_of_single_transient_level`).
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

/-! ### 1. $m$-Step memory kernel and sliding window process -/

section WindowKernelAndProcess

variable {X : Type*} {N : ℕ}

/-- Most recent pool $Q_m$ in an $m$-step window $S = (Q_1, \dots, Q_m)$ for $m \ge 1$. -/
def lastPool {m : ℕ} (hm : 1 ≤ m) (S : Fin m → Population X N) : Population X N :=
  S ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
lemma lastPool_def {m : ℕ} (hm : 1 ≤ m) :
    (lastPool hm : (Fin m → Population X N) → Population X N) =
      fun S ↦ S ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := (rfl)
@[simp] lemma lastPool_apply {m : ℕ} (hm : 1 ≤ m) (S : Fin m → Population X N) :
    lastPool hm S = S ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := (rfl)

/-- History-padded $m$-step window $(P_{\max(0, t-m+1)}, \dots, P_t)$ from a prefix up to time
$t$. -/
def paddedWindow (m : ℕ) {t : ℕ} (h : Fin (t + 1) → Population X N) : Fin m → Population X N :=
  fun i ↦ h ⟨(t + 1 + i.1) - m, by omega⟩
lemma paddedWindow_def (m : ℕ) {t : ℕ} :
    (paddedWindow m (t := t) : (Fin (t + 1) → Population X N) → Fin m → Population X N) =
      fun h i ↦ h ⟨(t + 1 + i.1) - m, by omega⟩ := (rfl)
@[simp] lemma paddedWindow_apply (m : ℕ) {t : ℕ} (h : Fin (t + 1) → Population X N) (i : Fin m) :
    paddedWindow m h i = h ⟨(t + 1 + i.1) - m, by omega⟩ := (rfl)

/-- The most recent entry of `paddedWindow m h` is always `h (Fin.last t)`. -/
theorem lastPool_paddedWindow {m : ℕ} (hm : 1 ≤ m) {t : ℕ}
    (h : Fin (t + 1) → Population X N) : lastPool hm (paddedWindow m h) = h (Fin.last t) := by
  rw [lastPool_apply, paddedWindow_apply]; congr 1; ext; dsimp [Fin.last]; omega

/-- Once $t \ge m - 1$, `paddedWindow m h` reads $(P_{t-m+1}, \dots, P_t)$. -/
theorem paddedWindow_eq_of_ge {m : ℕ} {t : ℕ} (ht : m - 1 ≤ t) (h : Fin (t + 1) → Population X N)
    (i : Fin m) : paddedWindow m h i = h ⟨t - (m - 1) + i.1, by omega⟩ := by
  rw [paddedWindow_apply]; congr 1; apply Fin.ext; dsimp; omega

/-- During warm-up ($t < m - 1$), coordinates with $t + 1 + i \le m$ are padded with $P_0$. -/
theorem paddedWindow_eq_zero_of_le {m : ℕ} {t : ℕ} (h : Fin (t + 1) → Population X N) (i : Fin m)
    (hi : t + 1 + i.1 ≤ m) : paddedWindow m h i = h 0 := by
  rw [paddedWindow_apply]; congr 1; apply Fin.ext; dsimp; omega

/-- At $m = 1$, `paddedWindow 1 h` is constantly `h (Fin.last t)`. -/
theorem paddedWindow_one {t : ℕ} (h : Fin (t + 1) → Population X N) (i : Fin 1) :
    paddedWindow 1 h i = h (Fin.last t) := by
  rw [Fin.fin_one_eq_zero i]; exact lastPool_paddedWindow le_rfl h

/-- Sliding window process $S_{m-1+n}^m = (P_n, \dots, P_{n+m-1})$. -/
def windowProcess (m : ℕ) (n : ℕ) (ω : ℕ → Population X N) : Fin m → Population X N :=
  fun i ↦ ω (n + i.1)
lemma windowProcess_def (m : ℕ) :
    (windowProcess m : ℕ → (ℕ → Population X N) → Fin m → Population X N) =
      fun n ω i ↦ ω (n + i.1) := (rfl)
@[simp] lemma windowProcess_apply (m : ℕ) (n : ℕ) (ω : ℕ → Population X N) (i : Fin m) :
    windowProcess m n ω i = ω (n + i.1) := (rfl)

/-- At $m = 1$, `windowProcess 1 t ω i` equals `ω t`. -/
theorem windowProcess_one (t : ℕ) (ω : ℕ → Population X N) (i : Fin 1) :
    windowProcess 1 t ω i = ω t := by
  rw [windowProcess_apply, Fin.fin_one_eq_zero i, Fin.val_zero, Nat.add_zero]

/-- For $m \ge 1$, the last pool of `windowProcess m n ω` is `ω (m - 1 + n)`. -/
theorem lastPool_windowProcess {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (ω : ℕ → Population X N) :
    lastPool hm (windowProcess m n ω) = ω (m - 1 + n) := by
  rw [lastPool_apply, windowProcess_apply, Nat.add_comm]

/-- For $m \ge 1$, `windowProcess m n ω` equals `paddedWindow m` on the prefix to $m - 1 + n$. -/
theorem windowProcess_eq_paddedWindow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (ω : ℕ → Population X N) :
    windowProcess m n ω = paddedWindow m (fun j : Fin ((m - 1 + n) + 1) ↦ ω j.1) := by
  funext i; rw [windowProcess_apply, paddedWindow_apply]; dsimp; congr 1; omega

/-- Deterministic shift map sending $(Q_1, \dots, Q_m)$ and $P'$ to $(Q_2, \dots, Q_m, P')$. -/
def windowShift {m : ℕ} (S : Fin m → Population X N) (P' : Population X N) :
    Fin m → Population X N :=
  fun i ↦ if hi : i.1 + 1 < m then S ⟨i.1 + 1, hi⟩ else P'
lemma windowShift_def {m : ℕ} :
    (windowShift (X := X) (N := N) (m := m) :
        (Fin m → Population X N) → Population X N → Fin m → Population X N) =
      fun S P' i ↦ if hi : i.1 + 1 < m then S ⟨i.1 + 1, hi⟩ else P' := (rfl)
@[simp] lemma windowShift_apply {m : ℕ} (S : Fin m → Population X N) (P' : Population X N)
    (i : Fin m) : windowShift S P' i = if hi : i.1 + 1 < m then S ⟨i.1 + 1, hi⟩ else P' := (rfl)

/-- Shifting `windowProcess m n ω` by `ω (m + n)` produces `windowProcess m (n + 1) ω`. -/
theorem windowShift_windowProcess {m : ℕ} (n : ℕ) (ω : ℕ → Population X N) :
    windowShift (windowProcess m n ω) (ω (m + n)) = windowProcess m (n + 1) ω := by
  funext i; rw [windowShift_apply, windowProcess_apply]
  split_ifs with hi
  · rw [windowProcess_apply]; dsimp; congr 1; omega
  · congr 1; omega

/-- Window filtration $\mathcal{F}_{m-1+n}$ for $(S_{m-1+n}^m)_{n \ge 0}$. -/
def windowFiltration (m : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Population X N))
    where
  seq n := Filtration.piLE (m - 1 + n)
  mono' _ _ h := Filtration.piLE.mono (Nat.add_le_add_left h (m - 1))
  le' n := Filtration.piLE.le (m - 1 + n)
lemma windowFiltration_def (m : ℕ) (n : ℕ) :
    windowFiltration (X := X) (N := N) m n = Filtration.piLE (m - 1 + n) := (rfl)
@[simp] lemma windowFiltration_apply (m : ℕ) (n : ℕ) :
    windowFiltration (X := X) (N := N) m n = Filtration.piLE (m - 1 + n) := (rfl)

/-- `windowProcess m` is adapted to `windowFiltration m` for all $m \ge 1$. -/
theorem adapted_windowProcess {m : ℕ} (hm : 1 ≤ m) :
    Adapted (windowFiltration (X := X) (N := N) m) (windowProcess m) := fun n ↦ by
  rw [windowFiltration_apply]
  refine @measurable_pi_iff _ _ _ (Filtration.piLE (m - 1 + n)) _ _ |>.mpr fun i ↦ ?_
  exact (Filtration.adapted_piLE (n + i.1)).mono (Filtration.piLE.mono (by omega)) le_rfl

/-- Each coordinate `windowProcess m n` is strongly measurable on path space. -/
theorem stronglyMeasurable_windowProcess [Finite X] (m n : ℕ) :
    StronglyMeasurable (windowProcess (X := X) (N := N) m n) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  exact (StronglyMeasurable.of_discrete (α := Fin m → Population X N) (f := id)).comp_measurable
    (measurable_pi_iff.mpr fun i ↦ by
      simpa [windowProcess_apply] using
        (measurable_pi_apply (n + i.1) : Measurable fun ω : ℕ → Population X N ↦ ω (n + i.1)))

variable [Fintype X]

/-- Path law on $\mathbb{N} \to \Omega_N$ for an $m$-step memory generative kernel
$G : \Omega_N^m \to \mathcal{G}$. -/
noncomputable def windowPathLaw {m : ℕ} (_hm : 1 ≤ m) (ν₀ : Measure (Population X N))
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) : Measure (ℕ → Population X N) :=
  adaptivePathLaw ν₀ (fun _ h ↦ genKernelToPMF (G (paddedWindow m h))) M sel
lemma windowPathLaw_def {m : ℕ} (hm : 1 ≤ m) (ν₀ : Measure (Population X N))
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    windowPathLaw hm ν₀ G M sel =
      adaptivePathLaw ν₀ (fun _ h ↦ genKernelToPMF (G (paddedWindow m h))) M sel := (rfl)

/-- Finite-measure instance for `windowPathLaw`. -/
instance instIsFiniteMeasureWindowPathLaw {m : ℕ} (hm : 1 ≤ m) (ν₀ : Measure (Population X N))
    [IsFiniteMeasure ν₀] (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    IsFiniteMeasure (windowPathLaw hm ν₀ G M sel) := by rw [windowPathLaw_def]; infer_instance
/-- Probability-measure instance for `windowPathLaw`. -/
instance instIsProbabilityMeasureWindowPathLaw {m : ℕ} (hm : 1 ≤ m) (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀] (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    IsProbabilityMeasure (windowPathLaw hm ν₀ G M sel) := by rw [windowPathLaw_def]; infer_instance
/-- S-finite-measure instance for `windowPathLaw`. -/
instance instSFiniteWindowPathLaw {m : ℕ} (hm : 1 ≤ m) (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    SFinite (windowPathLaw hm ν₀ G M sel) := by rw [windowPathLaw_def]; infer_instance

/-- Initial marginal of `windowPathLaw` at time $t = 0$. -/
@[simp] theorem windowPathLaw_map_eval_zero {m : ℕ} (hm : 1 ≤ m) (ν₀ : Measure (Population X N))
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    (windowPathLaw hm ν₀ G M sel).map (fun ω ↦ ω 0) = ν₀ := by
  rw [windowPathLaw_def]; exact adaptivePathLaw_map_eval_zero ν₀ _ M sel

/-- One-step time-homogeneous Markov transition kernel on $\Omega_N^m$. -/
noncomputable def windowStepKernel {m : ℕ} (hm : 1 ≤ m)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    Kernel (Fin m → Population X N) (Fin m → Population X N) :=
  Kernel.ofPMF fun S ↦
    (stepPMF M sel (genKernelToPMF (G S)) (lastPool hm S)).map (windowShift S)
lemma windowStepKernel_def {m : ℕ} (hm : 1 ≤ m)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    windowStepKernel hm G M sel = Kernel.ofPMF (fun S ↦
      (stepPMF M sel (genKernelToPMF (G S)) (lastPool hm S)).map (windowShift S)) := (rfl)

/-- Markov-kernel instance for `windowStepKernel`. -/
instance instIsMarkovKernelWindowStepKernel {m : ℕ} (hm : 1 ≤ m)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    IsMarkovKernel (windowStepKernel hm G M sel) := by rw [windowStepKernel_def]; infer_instance

/-- Row measure of `windowStepKernel` evaluated at window $S$. -/
theorem windowStepKernel_apply {m : ℕ} (hm : 1 ≤ m)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) (S : Fin m → Population X N) :
    windowStepKernel hm G M sel S =
      ((stepPMF M sel (genKernelToPMF (G S)) (lastPool hm S)).map (windowShift S)).toMeasure := by
  rw [windowStepKernel_def, Kernel.ofPMF_apply]

end WindowKernelAndProcess

/-! ### 2. $m$-Step Markov property and $m = 1$ recovery -/

section WindowMarkovProperty

variable {X : Type*} [Fintype X] {N M : ℕ}

private theorem adaptivePathLaw_condExp_succ_fn (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N) (t : ℕ)
    (g : ((_ : Finset.Iic t) → Population X N) → Population X N → ℝ)
    (hb : ∃ C : ℝ, ∀ u y, ‖g u y‖ ≤ C) :
    (adaptivePathLaw ν₀ F M sel)[fun ω ↦ g (Preorder.frestrictLe t ω) (ω (t + 1)) |
        Filtration.piLE t] =ᵐ[adaptivePathLaw ν₀ F M sel]
      fun ω ↦ ∫ y, g (Preorder.frestrictLe t ω) y
        ∂(stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure := by
  classical
  obtain ⟨C, hC⟩ := hb
  let μ := adaptivePathLaw ν₀ F M sel
  let P := Population X N
  let _ : Fintype P := Fintype.ofFinite P
  let hP_fin : Finset P := Finset.univ
  have hdecomp : (fun ω ↦ g (Preorder.frestrictLe t ω) (ω (t + 1))) =
      fun ω ↦ ∑ y ∈ hP_fin, g (Preorder.frestrictLe t ω) y *
        ((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp [Set.indicator, hP_fin]
  have hterm_meas : ∀ y : P, StronglyMeasurable[Filtration.piLE t]
      (fun ω : ℕ → P ↦ g (Preorder.frestrictLe t ω) y) := fun y ↦ by
    refine ((measurable_of_countable
      (fun u : (_ : Finset.Iic t) → P ↦ g u y)).comp ?_).stronglyMeasurable
    rw [Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _
  have hterm_int : ∀ y : P, Integrable
      (fun ω : ℕ → P ↦ g (Preorder.frestrictLe t ω) y *
        ((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun y ↦ by
    have hm1 : Measurable (fun ω : ℕ → P ↦ g (Preorder.frestrictLe t ω) y) :=
      (hterm_meas y).mono (Filtration.piLE.le t) |>.measurable
    have hm2 : Measurable (((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) :=
      (measurable_const.indicator ((measurable_pi_apply (t + 1)) MeasurableSet.of_discrete))
    refine ⟨(hm1.mul hm2).aestronglyMeasurable, .of_bounded (C := max C 0)
      (Eventually.of_forall fun ω ↦ ?_)⟩
    rw [norm_mul]
    calc ‖g (Preorder.frestrictLe t ω) y‖ *
          ‖((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω‖
        ≤ C * 1 := by
          refine mul_le_mul (hC _ _) ?_ (norm_nonneg _)
            ((norm_nonneg _).trans (hC (Preorder.frestrictLe t ω) y))
          by_cases hy : ω (t + 1) = y <;> simp [hy]
      _ ≤ max C 0 := by rw [mul_one]; exact le_max_left _ _
  have hind_int : ∀ y : P, Integrable
      (((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) μ := fun y ↦
    (integrable_const (1 : ℝ)).indicator ((measurable_pi_apply (t + 1)) MeasurableSet.of_discrete)
  have hsum_cond : ∀ s : Finset P, Integrable (fun ω ↦ ∑ y ∈ s, g (Preorder.frestrictLe t ω) y *
        ((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω) μ ∧
      μ[fun ω ↦ ∑ y ∈ s, g (Preorder.frestrictLe t ω) y *
        ((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω |
          Filtration.piLE t] =ᵐ[μ]
      fun ω ↦ ∑ y ∈ s, μ[fun ω' ↦ g (Preorder.frestrictLe t ω') y *
        ((fun ω'' : ℕ → P ↦ ω'' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω' |
          Filtration.piLE t] ω := by
    intro s; induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ μ, (condExp_zero (μ := μ) (m := Filtration.piLE t)).eventuallyEq⟩
    | cons a s _ ih =>
      have hfun : (fun ω ↦ ∑ y ∈ Finset.cons a s ‹_›, g (Preorder.frestrictLe t ω) y *
          ((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω) =
          (fun ω ↦ g (Preorder.frestrictLe t ω) a *
            ((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω) +
          (fun ω ↦ ∑ y ∈ s, g (Preorder.frestrictLe t ω) y *
            ((fun ω' : ℕ → P ↦ ω' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω) :=
        funext fun ω ↦ Finset.sum_cons _
      refine ⟨hfun ▸ (hterm_int a).add ih.1, ?_⟩
      have hadd := condExp_add (hterm_int a) ih.1 (Filtration.piLE t)
      filter_upwards [hadd, ih.2] with ω hω1 hω2
      rw [hfun]; simp only [Finset.sum_cons]; rw [hω1]; exact congrArg _ hω2
  have hsum_eq : μ[fun ω ↦ g (Preorder.frestrictLe t ω) (ω (t + 1)) | Filtration.piLE t] =ᵐ[μ]
      fun ω ↦ ∑ y ∈ hP_fin, μ[fun ω' ↦ g (Preorder.frestrictLe t ω') y *
        ((fun ω'' : ℕ → P ↦ ω'' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω' |
          Filtration.piLE t] ω := by
    rw [hdecomp]; exact (hsum_cond hP_fin).2
  have hpull : ∀ y : P, μ[fun ω' ↦ g (Preorder.frestrictLe t ω') y *
        ((fun ω'' : ℕ → P ↦ ω'' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω' |
          Filtration.piLE t] =ᵐ[μ]
      fun ω ↦ g (Preorder.frestrictLe t ω) y *
        (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure.real {y} := fun y ↦ by
    have h1 := condExp_mul_of_stronglyMeasurable_left (hterm_meas y) (hterm_int y) (hind_int y)
    have h2 := adaptivePathLaw_condExp_succ ν₀ F sel t {y}
    filter_upwards [h1, h2] with ω hω1 hω2
    exact hω1.trans (congrArg (g (Preorder.frestrictLe t ω) y * ·) hω2)
  have hfin : (fun ω ↦ ∑ y ∈ hP_fin, μ[fun ω' ↦ g (Preorder.frestrictLe t ω') y *
        ((fun ω'' : ℕ → P ↦ ω'' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω' |
          Filtration.piLE t] ω) =ᵐ[μ]
      fun ω ↦ ∑ y ∈ hP_fin, g (Preorder.frestrictLe t ω) y *
        (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure.real {y} := by
    have hforall : ∀ᵐ ω ∂μ, ∀ y ∈ hP_fin,
        μ[fun ω' ↦ g (Preorder.frestrictLe t ω') y *
          ((fun ω'' : ℕ → P ↦ ω'' (t + 1)) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω' |
            Filtration.piLE t] ω =
        g (Preorder.frestrictLe t ω) y *
          (stepPMF M sel (F t (fun i ↦ ω i.1)) (ω t)).toMeasure.real {y} :=
      (ae_ball_iff hP_fin.countable_toSet).mpr fun y _ ↦ hpull y
    filter_upwards [hforall] with ω hω
    exact Finset.sum_congr rfl hω
  refine (hsum_eq.trans hfin).trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp [hP_fin]; rw [integral_fintype (Integrable.of_finite)]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Theorem: for $m \ge 1$, the sliding window process
$(S_{m-1+n}^m)_{n \ge 0}$ is a time-homogeneous Markov chain on $\Omega_N^m$ relative to
`windowFiltration m`. -/
theorem isMarkovChain_windowProcess {m : ℕ} (hm : 1 ≤ m) (ν₀ : Measure (Population X N))
    [IsFiniteMeasure ν₀] (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) :
    TauCeti.Probability.IsMarkovChain (windowFiltration m) (windowProcess m)
      (windowStepKernel hm G M sel) (windowPathLaw hm ν₀ G M sel) := by
  refine ⟨adapted_windowProcess hm, fun n f _ ⟨C, hC⟩ ↦ ?_⟩
  let t : ℕ := m - 1 + n
  have htn : t + 1 = m + n := by omega
  let F : (k : ℕ) → (Fin (k + 1) → Population X N) → (Population X N → PMF X) :=
    fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
  let winOf : ((_ : Finset.Iic t) → Population X N) → Fin m → Population X N :=
    fun u i ↦ u ⟨n + i.1, Finset.mem_Iic.2 (by omega)⟩
  let g : ((_ : Finset.Iic t) → Population X N) → Population X N → ℝ :=
    fun u P' ↦ f (windowShift (winOf u) P')
  have hfun_eq : (fun ω : ℕ → Population X N ↦ f (windowProcess m (n + 1) ω)) =
      fun ω ↦ g (Preorder.frestrictLe t ω) (ω (t + 1)) := by
    ext ω; dsimp [g, winOf]; rw [htn]; exact congrArg f (windowShift_windowProcess n ω).symm
  rw [windowPathLaw_def, windowFiltration_apply, hfun_eq]
  filter_upwards [adaptivePathLaw_condExp_succ_fn ν₀ F sel t g ⟨C, fun _ _ ↦ hC _⟩] with ω hω
  rw [hω, windowStepKernel_apply]
  have hpad : paddedWindow m (fun i : Fin (t + 1) ↦ ω i.1) = windowProcess m n ω :=
    (windowProcess_eq_paddedWindow hm n ω).symm
  have hlast : ω t = lastPool hm (windowProcess m n ω) := (lastPool_windowProcess hm n ω).symm
  have hshift : Measurable (windowShift (windowProcess m n ω)) := Measurable.of_discrete
  rw [← PMF.toMeasure_map _ _ hshift,
    integral_map hshift.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable]
  change ∫ x, f (windowShift (windowProcess m n ω) x)
      ∂(stepPMF M sel (F t fun i ↦ ω i.1) (ω t)).toMeasure =
    ∫ x, f (windowShift (windowProcess m n ω) x)
      ∂(stepPMF M sel (genKernelToPMF (G (windowProcess m n ω)))
        (lastPool hm (windowProcess m n ω))).toMeasure
  simp only [F, hpad, hlast]

/-- Corollary (`\label{thm:m-markov}`, natural filtration): $(S_{m-1+n}^m)_{n \ge 0}$ is a
time-homogeneous Markov chain relative to its own natural filtration. -/
theorem isMarkovChain_windowProcess_natural {m : ℕ} (hm : 1 ≤ m) (ν₀ : Measure (Population X N))
    [IsFiniteMeasure ν₀] (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) :
    TauCeti.Probability.IsMarkovChain
      (Filtration.natural (windowProcess m) (stronglyMeasurable_windowProcess m))
      (windowProcess m) (windowStepKernel hm G M sel) (windowPathLaw hm ν₀ G M sel) :=
  (isMarkovChain_windowProcess hm ν₀ G sel).mono
    ((Filtration.natural_le_iff _ _ _).mpr (adapted_windowProcess hm))
    (Filtration.stronglyAdapted_natural (stronglyMeasurable_windowProcess m)).adapted

/-- Any `adaptivePathLaw` whose proposal kernel depends only on the current pool `h (Fin.last t)`
coincides with `staticChainLaw`. -/
theorem adaptivePathLaw_eq_staticChainLaw_of_pool_only (ν₀ : Measure (Population X N))
    [IsFiniteMeasure ν₀] (G : Population X N → PMF X)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (hF : ∀ t (h : Fin (t + 1) → Population X N), F t h (h (Fin.last t)) = G (h (Fin.last t))) :
    adaptivePathLaw ν₀ F M sel = staticChainLaw ν₀ G M sel := by
  by_cases hne : Nonempty (Population X N)
  · have hX : ∀ n : ℕ, StronglyMeasurable (fun ω : ℕ → Population X N ↦ ω n) :=
      fun n ↦ (measurable_pi_apply n).stronglyMeasurable
    have hmc : TauCeti.Probability.IsMarkovChain Filtration.piLE
        (fun n (ω : ℕ → Population X N) ↦ ω n) (stepKernel G M sel)
        (adaptivePathLaw ν₀ F M sel) := by
      refine ⟨Filtration.adapted_piLE, fun n f _ ⟨C, hC⟩ ↦ ?_⟩
      filter_upwards [adaptivePathLaw_condExp_succ_fn ν₀ F sel n (fun _ P' ↦ f P')
        ⟨C, fun _ P' ↦ hC P'⟩] with ω hω
      rw [hω, stepKernel_apply, stepPMF_def, stepPMF_def,
        show F n (fun i : Fin (n + 1) ↦ ω i.1) (ω n) = G (ω n) by
          simpa [Fin.last] using hF n (fun i : Fin (n + 1) ↦ ω i.1)]
    have hlaw : HasLaw (fun ω n ↦ ω n) (TauCeti.Probability.markovChainLaw ν₀ (stepKernel G M sel))
        (adaptivePathLaw ν₀ F M sel) :=
      (TauCeti.Probability.hasLaw_markovChainLaw_iff_isMarkovChain_natural ν₀ hX).mpr
        ⟨adaptivePathLaw_map_eval_zero ν₀ F M sel,
          hmc.mono ((Filtration.natural_le_iff _ _ _).mpr Filtration.adapted_piLE)
            (Filtration.stronglyAdapted_natural hX).adapted⟩
    rw [staticChainLaw_def, ← hlaw.map_eq, show (fun (ω : ℕ → Population X N) (n : ℕ) ↦ ω n) = id
      from rfl, Measure.map_id]
  · have : IsEmpty (ℕ → Population X N) := ⟨fun ω ↦ hne ⟨ω 0⟩⟩; exact Subsingleton.elim _ _

/-- Remark (`\S 4.2`, $m = 1$ recovery): at memory depth $m = 1$, `windowPathLaw` coincides with
the static single-step chain `staticChainLaw`. -/
theorem windowPathLaw_one_eq_staticChainLaw (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (G : (Fin 1 → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) :
    windowPathLaw le_rfl ν₀ G M sel =
      staticChainLaw ν₀ (fun P ↦ genKernelToPMF (G (fun _ ↦ P)) P) M sel := by
  rw [windowPathLaw_def]
  refine adaptivePathLaw_eq_staticChainLaw_of_pool_only ν₀ _ _ sel fun t h ↦ ?_
  rw [show paddedWindow 1 h = fun _ ↦ h (Fin.last t) from funext (paddedWindow_one h)]

end WindowMarkovProperty

/-! ### 3. Uniform positivity, escape probabilities, and layered bound -/

section WindowBounds

variable {X : Type*} [Fintype X] {N M : ℕ}

/-- $m$-step uniform positivity: every window $S \in \Omega_N^m$ induces a
proposal distribution with uniform floor $\alpha > 0$ at $Q_m = \mathrm{lastPool}(S)$. -/
def HasWindowUniformPositivity {m : ℕ} (hm : 1 ≤ m) (α : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) : Prop :=
  ∀ S : Fin m → Population X N, HasUniformFloor α (genKernelToPMF (G S) (lastPool hm S))
lemma hasWindowUniformPositivity_def {m : ℕ} (hm : 1 ≤ m) (α : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) :
    HasWindowUniformPositivity hm α G =
      ∀ S : Fin m → Population X N, HasUniformFloor α (genKernelToPMF (G S) (lastPool hm S)) :=
  (rfl)
@[simp, grind =] lemma hasWindowUniformPositivity_iff {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    {G : (Fin m → Population X N) → GenKernelSpace X N} :
    HasWindowUniformPositivity hm α G ↔
      ∀ S : Fin m → Population X N, HasUniformFloor α (genKernelToPMF (G S) (lastPool hm S)) :=
  Iff.rfl

variable [Nonempty X] [NeZero N]

/-- Worst-case $m$-step single-proposal escape probability $q_k^m$ at level $k$. -/
noncomputable def windowSingleEscapeProb {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) : ℝ :=
  sInf {r : ℝ | ∃ S : Fin m → Population X N, level φ ε (lastPool hm S) = k ∧
    r = pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k)}
lemma windowSingleEscapeProb_def {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) :
    windowSingleEscapeProb hm φ ε G k = sInf {r : ℝ | ∃ S : Fin m → Population X N,
      level φ ε (lastPool hm S) = k ∧
        r = pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k)} := (rfl)

/-- Worst-case $m$-step batch escape probability $p_k^m = 1 - (1 - q_k^m)^M$ at level $k$. -/
noncomputable def windowBatchEscapeProb {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ) (k : Fin (numLevels φ)) : ℝ :=
  batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M
lemma windowBatchEscapeProb_def {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ) (k : Fin (numLevels φ)) :
    windowBatchEscapeProb hm φ ε G M k = batchEscapeProb (windowSingleEscapeProb hm φ ε G k) M :=
  (rfl)

lemma windowSingleEscapeProb_nonneg {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) :
    0 ≤ windowSingleEscapeProb hm φ ε G k :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _

lemma windowSingleEscapeProb_le_pmfSetProb {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ))
    {S : Fin m → Population X N} (hS : level φ ε (lastPool hm S) = k) :
    windowSingleEscapeProb hm φ ε G k ≤
      pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k) :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ pmfSetProb_nonneg _ _⟩ ⟨S, hS, rfl⟩

lemma windowSingleEscapeProb_le_one {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) :
    windowSingleEscapeProb hm φ ε G k ≤ 1 := by
  by_cases hne : ∃ P : Population X N, level φ ε P = k
  · obtain ⟨P, hP⟩ := hne
    exact (windowSingleEscapeProb_le_pmfSetProb hm φ ε G k (S := fun _ ↦ P) hP).trans
      (pmfSetProb_le_one _ _)
  · have hEmpty : {r : ℝ | ∃ S : Fin m → Population X N, level φ ε (lastPool hm S) = k ∧
        r = pmfSetProb (genKernelToPMF (G S) (lastPool hm S)) (escapeSet φ k)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun S hS _ ↦ hne ⟨lastPool hm S, hS⟩
    rw [windowSingleEscapeProb_def, hEmpty, Real.sInf_empty]; norm_num

/-- Uniform-exploration lower bound $\alpha |A_k^+| \le q_k^m$ at inhabited levels $k$. -/
theorem mul_ncard_le_windowSingleEscapeProb {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {α : ℝ}
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) :
    α * (Set.ncard (escapeSet φ k) : ℝ) ≤ windowSingleEscapeProb hm φ ε G k := by
  obtain ⟨P₀, hP₀⟩ := hk; rw [windowSingleEscapeProb_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (G (fun _ ↦ P₀)) P₀) (escapeSet φ k),
    fun _ ↦ P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨S, -, rfl⟩; exact mul_ncard_le_pmfSetProb (hpos S) (escapeSet φ k)

/-- Strict positivity $q_k^m > 0$ at every inhabited transient level $k < K(\varepsilon)$. -/
theorem windowSingleEscapeProb_pos {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (G : (Fin m → Population X N) → GenKernelSpace X N) {α : ℝ}
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk : ∃ P : Population X N, level φ ε P = k) : 0 < windowSingleEscapeProb hm φ ε G k := by
  obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
  have hncard_pos : 0 < Set.ncard (escapeSet φ k) := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨x, by rw [mem_escapeSet_iff]; exact ((lt_targetLevel_iff φ hε).mp hkt).trans_le hx⟩
  obtain ⟨P₀, hP₀⟩ := hk
  exact (mul_pos (hpos (fun _ ↦ P₀)).pos (Nat.cast_pos.mpr hncard_pos)).trans_le
    (mul_ncard_le_windowSingleEscapeProb hm φ ε G hpos ⟨P₀, hP₀⟩)

private lemma windowBatchEscapeProb_pos {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)} (hkt : k < targetLevel φ ε)
    (hk : ∃ P : Population X N, level φ ε P = k) : 0 < windowBatchEscapeProb hm φ ε G M k :=
  batchEscapeProb_pos (windowSingleEscapeProb_pos hm φ hε G hpos hkt hk)
    (windowSingleEscapeProb_le_one hm φ ε G k) hM

/-- Convergence and geometric tail for the $m$-step window algorithm. -/
theorem window_conv [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (ν₀ : Measure (Population X N)) [IsProbabilityMeasure ν₀]
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasWindowUniformPositivity hm α G) :
    let β : ℝ := batchEscapeProb α M
    0 < β ∧ β ≤ 1 ∧
      (∀ T : ℕ, (windowPathLaw hm ν₀ G M sel).real
        {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} ≤
        (1 - β) ^ T) ∧
      (∀ᵐ ω ∂(windowPathLaw hm ν₀ G M sel), hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤) ∧
      Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ))
        (windowPathLaw hm ν₀ G M sel) ∧
      (∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(windowPathLaw hm ν₀ G M sel) ≤ 1 / β) := by
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun t h _ ↦ genKernelToPMF (G (paddedWindow m h)) (h (Fin.last t))
  rw [show windowPathLaw hm ν₀ G M sel = adaptivePathLaw ν₀ F M sel by
    rw [windowPathLaw_def, adaptivePathLaw_def, adaptivePathLaw_def]; congr 1]
  refine base_conv_adaptive φ hε hM ν₀ F sel hsel fun t h _ ↦ ?_
  have hp := hpos (paddedWindow m h); rwa [lastPool_paddedWindow hm h] at hp

omit [Nonempty X] [NeZero N] in
private theorem windowPathLaw_ae_init {m : ℕ} (hm : 1 ≤ m) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N) :
    ∀ᵐ ω ∂(windowPathLaw hm (Measure.dirac P₀) G M sel), ω 0 = P₀ := by
  rw [ae_iff, show (windowPathLaw hm (Measure.dirac P₀) G M sel)
      {ω : ℕ → Population X N | ¬ ω 0 = P₀} =
      ((windowPathLaw hm (Measure.dirac P₀) G M sel).map (fun ω ↦ ω 0)) {P₀}ᶜ by
    rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]; rfl,
    windowPathLaw_map_eval_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp

private theorem windowPathLaw_ae_mono_levelNat [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ)
    (ε : ℝ) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) :
    ∀ᵐ ω ∂(windowPathLaw hm (Measure.dirac P₀) G M sel),
      Monotone (fun t ↦ levelNat φ ε (ω t)) := by
  rw [windowPathLaw_def]
  exact (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀)
    (fun _ h ↦ genKernelToPMF (G (paddedWindow m h))) sel hsel).mono fun _ h ↦ h.1

/-- Layered expected hitting-time bound for the $m$-step window algorithm. -/
theorem window_htb [DecidableEq X] {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : HasWindowUniformPositivity hm α G) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(windowPathLaw hm (Measure.dirac P₀) G M sel) ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb hm φ ε G M k := by
  let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
    fun _ h ↦ genKernelToPMF (G (paddedWindow m h))
  obtain ⟨_, _, _, hae_fin, _, _⟩ := window_conv hm φ hε hM (Measure.dirac P₀) G sel hsel hpos
  refine layered_hittingTime_bound (windowPathLaw hm (Measure.dirac P₀) G M sel) φ ε P₀
    (windowBatchEscapeProb hm φ ε G M) (windowPathLaw_ae_init hm P₀ G sel)
    (windowPathLaw_ae_mono_levelNat hm φ ε P₀ G sel hsel) hae_fin
    (fun k hk ↦ let ⟨h0, h1⟩ := Finset.mem_Ico.mp hk
      windowBatchEscapeProb_pos hm φ hε hM G hpos h1
        (exists_population_at_level_of_le φ ε h0 h1.le))
    (fun k _ ↦ batchEscapeProb_le_one (windowSingleEscapeProb_le_one hm φ ε G k) M)
    (fun k hk t ↦ ?_)
  rw [Finset.mem_Ico] at hk; rw [windowPathLaw_def]
  refine (adaptivePathLaw_condExp_succ_ge (Measure.dirac P₀) F sel t
    {ω | levelNat φ ε (ω t) = k.1} {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}
    fun ω hω ↦ ?_).mono fun _ h hω' ↦ h hω'
  let hpref : Fin (t + 1) → Population X N := fun i ↦ ω i.1
  have hlast : lastPool hm (paddedWindow m hpref) = ω t := by
    simpa [hpref, Fin.last] using lastPool_paddedWindow hm hpref
  have hle := windowSingleEscapeProb_le_pmfSetProb hm φ ε G k
    (S := paddedWindow m hpref) (by rw [hlast]; exact Fin.ext hω)
  rw [hlast] at hle; rw [windowBatchEscapeProb_def]
  exact (ENNReal.ofReal_le_ofReal (batchEscapeProb_mono hle (pmfSetProb_le_one _ _) M)).trans
    (stepPMF_toMeasure_level_ge_succ φ ε M sel (ω t) (hsel (ω t)) (F t hpref (ω t)) hk.2)

end WindowBounds

/-! ### 4. Monotonicity in memory depth -/

section MonotonicityInDepth

variable {X : Type*} {N : ℕ}

/-- Drop the oldest pool from an `(m + 1)`-window $(Q_0, Q_1, \dots, Q_m)$ to obtain
$(Q_1, \dots, Q_m)$. -/
def dropOldest {m : ℕ} (S : Fin (m + 1) → Population X N) : Fin m → Population X N :=
  fun i ↦ S i.succ
lemma dropOldest_def {m : ℕ} :
    (dropOldest (X := X) (N := N) (m := m) :
        (Fin (m + 1) → Population X N) → Fin m → Population X N) = fun S i ↦ S i.succ := (rfl)
@[simp] lemma dropOldest_apply {m : ℕ} (S : Fin (m + 1) → Population X N) (i : Fin m) :
    dropOldest S i = S i.succ := (rfl)

/-- Dropping the oldest pool preserves `lastPool` whenever $m \ge 1$. -/
theorem lastPool_dropOldest {m : ℕ} (hm : 1 ≤ m) (S : Fin (m + 1) → Population X N) :
    lastPool hm (dropOldest S) = lastPool (Nat.le_succ_of_le hm) S := by
  rw [lastPool_apply, dropOldest_apply, lastPool_apply]; congr 1; ext; simp; omega

variable [Fintype X]

/-- Monotone learning across window depths: conditioning on one additional past
pool never decreases the probability of proposing into any escape set $A_k^+$. -/
def IsMonotoneLearner (φ : X → ℝ) (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) :
    Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m) (S : Fin (m + 1) → Population X N) (k : Fin (numLevels φ)),
    pmfSetProb (genKernelToPMF (Gfam m (dropOldest S)) (lastPool hm (dropOldest S)))
        (escapeSet φ k) ≤
      pmfSetProb (genKernelToPMF (Gfam (m + 1) S) (lastPool (Nat.le_succ_of_le hm) S))
        (escapeSet φ k)
lemma isMonotoneLearner_def (φ : X → ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) :
    IsMonotoneLearner φ Gfam =
      ∀ (m : ℕ) (hm : 1 ≤ m) (S : Fin (m + 1) → Population X N) (k : Fin (numLevels φ)),
        pmfSetProb (genKernelToPMF (Gfam m (dropOldest S)) (lastPool hm (dropOldest S)))
            (escapeSet φ k) ≤
          pmfSetProb (genKernelToPMF (Gfam (m + 1) S) (lastPool (Nat.le_succ_of_le hm) S))
            (escapeSet φ k) := (rfl)
@[simp, grind =] lemma isMonotoneLearner_iff {φ : X → ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N} :
    IsMonotoneLearner φ Gfam ↔
      ∀ (m : ℕ) (hm : 1 ≤ m) (S : Fin (m + 1) → Population X N) (k : Fin (numLevels φ)),
        pmfSetProb (genKernelToPMF (Gfam m (dropOldest S)) (lastPool hm (dropOldest S)))
            (escapeSet φ k) ≤
          pmfSetProb (genKernelToPMF (Gfam (m + 1) S) (lastPool (Nat.le_succ_of_le hm) S))
            (escapeSet φ k) := Iff.rfl

section MonotonicityTheorems

variable [Nonempty X] [NeZero N]

private lemma windowSingleEscapeProb_le_succ {φ : X → ℝ} {ε : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hmono : IsMonotoneLearner φ Gfam) {m : ℕ} (hm : 1 ≤ m) (k : Fin (numLevels φ)) :
    windowSingleEscapeProb hm φ ε (Gfam m) k ≤
      windowSingleEscapeProb (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) k := by
  by_cases hne : ∃ P : Population X N, level φ ε P = k
  · obtain ⟨P₀, hP₀⟩ := hne; rw [windowSingleEscapeProb_def (Nat.le_succ_of_le hm)]
    refine le_csInf ⟨pmfSetProb (genKernelToPMF (Gfam (m + 1) (fun _ ↦ P₀)) P₀) (escapeSet φ k),
      fun _ ↦ P₀, hP₀, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact (windowSingleEscapeProb_le_pmfSetProb hm φ ε (Gfam m) k
      (by rw [lastPool_dropOldest hm S]; exact hS)).trans (hmono m hm S k)
  · have hEmpty : ∀ (d : ℕ) (hd : 1 ≤ d),
        {r : ℝ | ∃ S : Fin d → Population X N, level φ ε (lastPool hd S) = k ∧
          r = pmfSetProb (genKernelToPMF (Gfam d S) (lastPool hd S)) (escapeSet φ k)} = ∅ :=
      fun d hd ↦ by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        exact fun S hS _ ↦ hne ⟨lastPool hd S, hS⟩
    rw [windowSingleEscapeProb_def, windowSingleEscapeProb_def, hEmpty m hm,
      hEmpty (m + 1) (Nat.le_succ_of_le hm)]

/-- Theorem (`\label{thm:mono}`, single-proposal escape probability): under monotone learning,
$q_k^{m_1} \le q_k^{m_2}$ for all $1 \le m_1 \le m_2$ and all levels $k$. -/
theorem windowSingleEscapeProb_mono {φ : X → ℝ} (ε : ℝ)
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hmono : IsMonotoneLearner φ Gfam) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂)
    (k : Fin (numLevels φ)) :
    windowSingleEscapeProb hm₁ φ ε (Gfam m₁) k ≤
      windowSingleEscapeProb (hm₁.trans h12) φ ε (Gfam m₂) k := by
  induction h12 with
  | refl => exact le_rfl
  | @step n hmn ih => exact ih.trans (windowSingleEscapeProb_le_succ hmono (hm₁.trans hmn) k)

/-- Theorem (`\label{thm:mono}`, batch escape probability): under monotone learning,
$p_k^{m_1} \le p_k^{m_2}$ for all $1 \le m_1 \le m_2$, all $M$, and all levels $k$. -/
theorem windowBatchEscapeProb_mono {φ : X → ℝ} (ε : ℝ)
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hmono : IsMonotoneLearner φ Gfam) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂)
    (M : ℕ) (k : Fin (numLevels φ)) :
    windowBatchEscapeProb hm₁ φ ε (Gfam m₁) M k ≤
      windowBatchEscapeProb (hm₁.trans h12) φ ε (Gfam m₂) M k := by
  rw [windowBatchEscapeProb_def, windowBatchEscapeProb_def]
  exact batchEscapeProb_mono (windowSingleEscapeProb_mono ε hmono hm₁ h12 k)
    (windowSingleEscapeProb_le_one (hm₁.trans h12) φ ε (Gfam m₂) k) M

/-- Theorem (`\label{thm:mono}`, layered hitting-time bound): under monotone learning and uniform
positivity at depth $m_1$, the layered upper bound $\sum_{k=k_0}^{K(\varepsilon)-1} 1 / p_k^m$ is
antitone in memory depth $m$. -/
theorem windowLayeredBound_anti {φ : X → ℝ} {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M)
    (P₀ : Population X N) {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hmono : IsMonotoneLearner φ Gfam) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂)
    (hpos₁ : HasWindowUniformPositivity hm₁ α (Gfam m₁)) :
    ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb (hm₁.trans h12) φ ε (Gfam m₂) M k ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb hm₁ φ ε (Gfam m₁) M k := by
  refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
  exact one_div_le_one_div_of_le
    (windowBatchEscapeProb_pos hm₁ φ hε hM (Gfam m₁) hpos₁ hk.2
      (exists_population_at_level_of_le φ ε hk.1 hk.2.le))
    (windowBatchEscapeProb_mono ε hmono hm₁ h12 M k)

end MonotonicityTheorems

end MonotonicityInDepth

/-! ### 5. Exact expectation formula, `thm:mono` counterexample, and single-level exactness -/

section ExactExpectationAndCounterexample

private theorem expectation_hittingTime_eq_tsum_tail {X : Type*} [Fintype X] [Nonempty X]
    {N : ℕ} [NeZero N] (μ : Measure (ℕ → Population X N)) [IsProbabilityMeasure μ]
    (φ : X → ℝ) (ε : ℝ) (hfin : ∀ᵐ ω ∂μ, hittingTime φ ε (fun t ω ↦ ω t) ω < ⊤)
    (hsum : Summable (fun T : ℕ ↦
      μ.real {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω})) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ =
      ∑' T : ℕ, μ.real
        {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} := by
  let Pseq : ℕ → (ℕ → Population X N) → Population X N := fun t ω ↦ ω t
  have hτ_meas : Measurable (hittingTime φ ε Pseq) := by
    have hstop : IsStoppingTime Filtration.piLE (hittingTime φ ε Pseq) := by
      rw [hittingTime_def]; exact Filtration.adapted_piLE.isStoppingTime_hittingAfter
        MeasurableSet.of_discrete
    exact hstop.measurable'
  have hreal_meas : Measurable (fun ω ↦ (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ (ENat.toNat t : ℝ))).comp hτ_meas
  have hae_enat : (fun ω ↦ ENNReal.ofReal (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ)) =ᵐ[μ]
      fun ω ↦ ENat.toENNReal (hittingTime φ ε Pseq ω) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    have hto : ENat.toNat (hittingTime φ ε Pseq ω) = n := by rw [← hn]; exact WithTop.untopD_coe 0 n
    rw [hto, ENNReal.ofReal_natCast, ← hn]; exact (ENat.toENNReal_coe n).symm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hreal_meas.aestronglyMeasurable, lintegral_congr_ae hae_enat,
    lintegral_toENNReal_eq_tsum_measure_gt μ hτ_meas]
  have htsum_eq : (∑' T : ℕ, μ {ω | (T : WithTop ℕ) < hittingTime φ ε Pseq ω}) =
      ENNReal.ofReal (∑' T : ℕ, μ.real {ω | (T : WithTop ℕ) < hittingTime φ ε Pseq ω}) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    exact tsum_congr fun T ↦ (MeasureTheory.ofReal_measureReal).symm
  rw [htsum_eq, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]

private theorem hittingTime_gt_iff_eval_mem_omegaTrans {X : Type*} [Fintype X] [Nonempty X]
    {N : ℕ} [NeZero N] {φ : X → ℝ} {ε : ℝ} {ω : ℕ → Population X N}
    (hmono : Monotone (fun t ↦ levelNat φ ε (ω t))) (T : ℕ) :
    (T : WithTop ℕ) < hittingTime φ ε (fun t ω' ↦ ω' t) ω ↔ ω T ∈ OmegaTrans φ ε N := by
  rw [← not_le, hittingTime_apply, ← WithTop.coe_natCast T, MeasureTheory.hittingAfter_le_iff,
    mem_OmegaTrans_iff]
  simp only [not_exists, not_and, Set.mem_Icc, mem_OmegaStar_iff]
  refine ⟨fun h ↦ h T ⟨Nat.zero_le T, le_rfl⟩, fun hT j hj hEq ↦ hT ?_⟩
  exact le_antisymm (level_le_targetLevel φ ε (ω T)) (Fin.le_def.mpr (hEq ▸ hmono hj.2))

private theorem staticChainLaw_tail_eq_eval_omegaTrans {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] {N M : ℕ} [NeZero N] (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    (G : Population X N → PMF X) (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (T : ℕ) :
    (staticChainLaw (Measure.dirac P₀) G M sel).real
        {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω' ↦ ω' t) ω} =
      (staticChainLaw (Measure.dirac P₀) G M sel).real
        {ω : ℕ → Population X N | ω T ∈ OmegaTrans φ ε N} := by
  have hlaw : adaptivePathLaw (Measure.dirac P₀) (fun _ _ ↦ G) M sel =
      staticChainLaw (Measure.dirac P₀) G M sel :=
    adaptivePathLaw_eq_staticChainLaw_of_pool_only (Measure.dirac P₀) G _ sel fun _ _ ↦ rfl
  have hae_mono : ∀ᵐ ω ∂(staticChainLaw (Measure.dirac P₀) G M sel),
      Monotone (fun t ↦ levelNat φ ε (ω t)) := by
    rw [← hlaw]
    exact (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀)
      (fun _ _ ↦ G) sel hsel).mono fun _ h ↦ h.1
  exact congrArg ENNReal.toReal (measure_congr (by
    filter_upwards [hae_mono] with ω hω
    exact hittingTime_gt_iff_eval_mem_omegaTrans hω T))

private theorem staticChainLaw_eval_singleton_succ {X : Type*} [Fintype X] {N M : ℕ}
    (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀] (G : Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N) (t : ℕ) (Q : Population X N) :
    (staticChainLaw ν₀ G M sel).real {ω : ℕ → Population X N | ω (t + 1) = Q} =
      ∑ P : Population X N,
        (staticChainLaw ν₀ G M sel).real {ω : ℕ → Population X N | ω t = P} *
          (stepPMF M sel G P Q).toReal := by
  let μ := staticChainLaw ν₀ G M sel
  have hmap_eval : ∀ (k : ℕ) (R : Population X N), μ {ω : ℕ → Population X N | ω k = R} =
      (μ.map fun ω ↦ ω k) {R} := fun k R ↦ by
    rw [show {ω : ℕ → Population X N | ω k = R} = (fun ω ↦ ω k) ⁻¹' {R} from rfl,
      Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete]
  have hmap_succ : (μ.map fun ω ↦ ω (t + 1)) {Q} =
      ∑ P : Population X N, stepPMF M sel G P Q * (μ.map fun ω ↦ ω t) {P} := by
    rw [show μ = staticChainLaw ν₀ G M sel from rfl, staticChainLaw_def,
      TauCeti.Probability.markovChainLaw_map_eval_succ ν₀ (stepKernel G M sel) t,
      Measure.bind_apply MeasurableSet.of_discrete (Kernel.aemeasurable _), lintegral_fintype]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [stepKernel_apply_singleton]
  change (μ {ω : ℕ → Population X N | ω (t + 1) = Q}).toReal = _
  rw [hmap_eval (t + 1) Q, hmap_succ, ENNReal.toReal_sum (fun P _ ↦
    ENNReal.mul_ne_top ((stepPMF M sel G P).apply_ne_top Q) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [ENNReal.toReal_mul, mul_comm, Measure.real, hmap_eval t P]

private noncomputable def mkFin4ProbDist (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d = 1) : ProbDistSpace (Fin 4) :=
  ⟨![a, b, c, d], ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [ha, hb, hc, hd], by
      rw [Fin.sum_univ_four]; simpa [add_assoc] using hsum⟩⟩

private def fin4Pop (i : Fin 4) : Population (Fin 4) 1 := ⟨{i}, Finset.card_singleton i⟩

private lemma fin4Pop_inj {i j : Fin 4} (h : fin4Pop i = fin4Pop j) : i = j :=
  Finset.singleton_injective (congrArg Subtype.val h)

private lemma fin4Pop_eq_of_mem {P : Population (Fin 4) 1} {i : Fin 4} (hi : i ∈ P.1) :
    P = fin4Pop i := by
  ext x; simp only [fin4Pop, Finset.mem_singleton]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp P.2
  have hiy : i = y := by simpa [hy] using hi
  simp [hy, hiy]

private lemma defaultTopN_fin4Pop (i j : Fin 4) :
    defaultTopN (fun x : Fin 4 ↦ (x : ℝ)) (fin4Pop i) (fun _ : Fin 1 ↦ j) = fin4Pop (max i j) := by
  let φ : Fin 4 → ℝ := fun x ↦ (x : ℝ)
  have htop := isTopN_defaultTopN φ (fin4Pop i) (fun _ : Fin 1 ↦ j)
  have hfit := eliteFitness_eq_max_of_isTopN htop
  obtain ⟨y, hy, hfy⟩ := exists_mem_eliteFitness φ (defaultTopN φ (fin4Pop i) (fun _ : Fin 1 ↦ j))
  have hy_cases : y = i ∨ y = j := by simpa [fin4Pop] using htop.1 hy
  have hi_le : (i : ℝ) ≤ (y : ℝ) := by
    change φ i ≤ φ y; rw [hfy, hfit]
    exact Finset.le_sup' φ (Finset.mem_union_left _ (by simp [fin4Pop]))
  have hj_le : (j : ℝ) ≤ (y : ℝ) := by
    change φ j ≤ φ y; rw [hfy, hfit]
    exact Finset.le_sup' φ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun _ : Fin 1 ↦ j) (Finset.mem_univ (0 : Fin 1))))
  have hy_eq : y = max i j := by
    rcases hy_cases with hyeq | hyeq
    · subst hyeq; exact (max_eq_left (by exact_mod_cast hj_le : j ≤ y)).symm
    · subst hyeq; exact (max_eq_right (by exact_mod_cast hi_le : i ≤ y)).symm
  exact fin4Pop_eq_of_mem (hy_eq ▸ hy)

private lemma stepPMF_fin4Pop_apply (G : Population (Fin 4) 1 → PMF (Fin 4)) (i k : Fin 4) :
    stepPMF 1 (defaultTopN (fun x : Fin 4 ↦ (x : ℝ))) G (fin4Pop i) (fin4Pop k) =
      ∑ j : Fin 4, if max i j = k then G (fin4Pop i) j else 0 := by
  rw [stepPMF_apply]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun c ↦ ?_
  have hc : c = fun _ : Fin 1 ↦ c 0 := funext fun x ↦ by rw [Fin.fin_one_eq_zero x]
  rw [show defaultTopN (fun x : Fin 4 ↦ (x : ℝ)) (fin4Pop i) c = fin4Pop (max i (c 0)) by
    rw [hc]; exact defaultTopN_fin4Pop i (c 0), Fin.prod_univ_one]
  have heq : (fin4Pop k = fin4Pop (max i (c 0))) ↔ max i (c 0) = k :=
    ⟨fun h ↦ (fin4Pop_inj h).symm, fun h ↦ by rw [h]⟩
  simp [heq, Equiv.funUnique]

/-- Genuine counterexample to literal expected hitting-time monotonicity in `\label{thm:mono}`
(lines 1209–1231, for `README.md#formalization-notes`): on `X = Fin 4`, `N = 1`, `M = 1`, `φ i = i`,
`ε = 0`,
`P₀ = {0}`, `sel = defaultTopN φ`, there exists a learner family `Gfam` satisfying uniform
positivity `1 / 16` at every depth `m ≥ 1` and `IsMonotoneLearner φ Gfam`, yet the expected
hitting time under `m = 2` (`736 / 49`) strictly exceeds that under `m = 1` (`208 / 49`). -/
theorem exists_counterexample_monotoneLearner_expected_hittingTime :
    let φ : Fin 4 → ℝ := fun i ↦ (i : ℝ)
    let P₀ : Population (Fin 4) 1 := ⟨{0}, by decide⟩
    ∃ Gfam : (m : ℕ) → (Fin m → Population (Fin 4) 1) → GenKernelSpace (Fin 4) 1,
      (∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm (1 / 16 : ℝ) (Gfam m)) ∧
      IsMonotoneLearner φ Gfam ∧
      ∫ ω, (ENat.toNat (hittingTime φ 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw le_rfl (Measure.dirac P₀) (Gfam 1) 1 (defaultTopN φ)) <
        ∫ ω, (ENat.toNat (hittingTime φ 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw (by decide : 1 ≤ 2) (Measure.dirac P₀) (Gfam 2) 1 (defaultTopN φ)) := by
  intro φ P₀
  let q0_fast := mkFin4ProbDist (2 / 16) (12 / 16) (1 / 16) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let q0_slow := mkFin4ProbDist (2 / 16) (1 / 16) (12 / 16) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let q1 := mkFin4ProbDist (1 / 16) (1 / 16) (1 / 16) (13 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let q2 := mkFin4ProbDist (1 / 16) (1 / 16) (13 / 16) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let q3 := mkFin4ProbDist (1 / 4) (1 / 4) (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let Gfast : GenKernelSpace (Fin 4) 1 := fun P ↦
    if (0 : Fin 4) ∈ P.1 then q0_fast else if (1 : Fin 4) ∈ P.1 then q1
    else if (2 : Fin 4) ∈ P.1 then q2 else q3
  let Gslow : GenKernelSpace (Fin 4) 1 := fun P ↦
    if (0 : Fin 4) ∈ P.1 then q0_slow else if (1 : Fin 4) ∈ P.1 then q1
    else if (2 : Fin 4) ∈ P.1 then q2 else q3
  let Gfam : (m : ℕ) → (Fin m → Population (Fin 4) 1) → GenKernelSpace (Fin 4) 1 :=
    fun m _ ↦ if m ≤ 1 then Gfast else Gslow
  have hfloor : ∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm (1 / 16 : ℝ) (Gfam m) := by
    intro m hm S; rw [hasUniformFloor_iff]; refine ⟨by norm_num, fun x ↦ ?_⟩
    rw [toReal_genKernelToPMF_apply]; dsimp only [Gfam, Gfast, Gslow]
    by_cases hm1 : m ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]
      split_ifs <;> fin_cases x <;> norm_num [q0_fast, q1, q2, q3, mkFin4ProbDist]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
      split_ifs <;> fin_cases x <;> norm_num [q0_slow, q1, q2, q3, mkFin4ProbDist]
  have himg : fitnessImage φ = {(0 : ℝ), 1, 2, 3} := by
    ext v; rw [mem_fitnessImage_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [φ], ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [φ]⟩
    · exact ⟨1, by simp [φ]⟩
    · exact ⟨2, by simp [φ]⟩
    · exact ⟨3, by simp [φ]⟩
  have hnumL : numLevels φ = 4 := by rw [numLevels_def, himg]; norm_num
  have hvalL : ∀ k : Fin (numLevels φ), levelVal φ k = (k.1 : ℝ) := by
    have hEq := Finset.orderEmbOfFin_unique (s := fitnessImage φ) (h := rfl)
      (f := fun k : Fin (numLevels φ) ↦ (k.1 : ℝ))
      (fun k ↦ by
        have hklt : k.1 < 4 := lt_of_lt_of_eq k.isLt hnumL
        rw [himg]; have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
        rcases hk with h | h | h | h <;> simp [h])
      (fun _ _ h ↦ Nat.cast_lt.mpr h)
    intro k; rw [levelVal_def]; exact (congrFun hEq k).symm
  have hmono : IsMonotoneLearner φ Gfam := by
    intro m hm S k; rw [lastPool_dropOldest hm S]
    by_cases hm1 : m = 1
    · subst hm1
      rw [show Gfam 1 (dropOldest S) = Gfast from rfl, show Gfam 2 S = Gslow from rfl,
        pmfSetProb_eq_sum, pmfSetProb_eq_sum]
      simp_rw [toReal_genKernelToPMF_apply]; dsimp only [Gfast, Gslow]
      by_cases h0 : (0 : Fin 4) ∈ (lastPool (Nat.le_succ_of_le (le_refl 1)) S).1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
          Fin.sum_univ_four, Fin.sum_univ_four]
        have hklt : k.1 < 4 := lt_of_lt_of_eq k.isLt hnumL
        have hk4 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
        rcases hk4 with h | h | h | h <;>
          simp [Set.indicator, mem_escapeSet_iff, hvalL, φ, h, q0_fast, q0_slow, mkFin4ProbDist] <;>
          norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    · simp [Gfam, show ¬ m ≤ 1 by omega, show ¬ m + 1 ≤ 1 by omega]
  refine ⟨Gfam, hfloor, hmono, ?_⟩
  have hP0_eq : P₀ = fin4Pop 0 := rfl
  have hlaw₁ : windowPathLaw le_rfl (Measure.dirac P₀) (Gfam 1) 1 (defaultTopN φ) =
      staticChainLaw (Measure.dirac (fin4Pop 0)) (genKernelToPMF Gfast) 1 (defaultTopN φ) := by
    rw [hP0_eq, windowPathLaw_one_eq_staticChainLaw]; rfl
  have hlaw₂ : windowPathLaw (by decide : 1 ≤ 2) (Measure.dirac P₀) (Gfam 2) 1 (defaultTopN φ) =
      staticChainLaw (Measure.dirac (fin4Pop 0)) (genKernelToPMF Gslow) 1 (defaultTopN φ) := by
    rw [hP0_eq, windowPathLaw_def]
    exact adaptivePathLaw_eq_staticChainLaw_of_pool_only _ (genKernelToPMF Gslow) _ _ fun _ _ ↦ rfl
  rw [hlaw₁, hlaw₂]
  have hopt : optimalFitness φ = 3 := le_antisymm
    (optimalFitness_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num [φ])
    (by simpa [φ] using le_optimalFitness φ 3)
  have hfitP : ∀ i : Fin 4, eliteFitness φ (fin4Pop i) = (i : ℝ) := fun i ↦ le_antisymm
    (eliteFitness_le_iff.mpr fun x hx ↦ by
      simp only [fin4Pop, Finset.mem_singleton] at hx; rw [hx])
    (le_eliteFitness φ (by simp [fin4Pop]))
  have htrans_iff : ∀ P : Population (Fin 4) 1,
      P ∈ OmegaTrans φ 0 1 ↔ P = fin4Pop 0 ∨ P = fin4Pop 1 ∨ P = fin4Pop 2 := by
    intro P; obtain ⟨i, hi⟩ := Population.val_nonempty P
    rw [fin4Pop_eq_of_mem hi, mem_OmegaTrans_iff_eliteFitness le_rfl, hopt, sub_zero, hfitP]
    fin_cases i <;> simp [show ∀ j : Fin 4, j ≠ 3 → fin4Pop 3 ≠ fin4Pop j from
      fun j hj h ↦ hj (fin4Pop_inj h).symm]; norm_num
  have hexact : ∀ (G : GenKernelSpace (Fin 4) 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 13 / 16),
      G (fin4Pop 0) = mkFin4ProbDist (2 / 16) a b (1 / 16) (by norm_num) ha hb (by norm_num)
        (by linarith) →
      G (fin4Pop 1) = q1 → G (fin4Pop 2) = q2 → G (fin4Pop 3) = q3 →
      (∀ P, HasUniformFloor (1 / 16 : ℝ) (genKernelToPMF G P)) →
      ∫ ω, (ENat.toNat (hittingTime φ 0 (fun t ω ↦ ω t) ω) : ℝ)
          ∂(staticChainLaw (Measure.dirac (fin4Pop 0)) (genKernelToPMF G) 1 (defaultTopN φ)) =
        (8 / 7 : ℝ) * (1 + (16 / 7 : ℝ) * a + 16 * b) := by
    intro G a b ha hb hab hGP0 hGP1 hGP2 hGP3 hGpos
    let μ := staticChainLaw (Measure.dirac (fin4Pop 0)) (genKernelToPMF G) 1 (defaultTopN φ)
    let p0 : ℕ → ℝ := fun t ↦ μ.real {ω | ω t = fin4Pop 0}
    let p1 : ℕ → ℝ := fun t ↦ μ.real {ω | ω t = fin4Pop 1}
    let p2 : ℕ → ℝ := fun t ↦ μ.real {ω | ω t = fin4Pop 2}
    have hstep_toReal : ∀ i k : Fin 4,
        (stepPMF 1 (defaultTopN φ) (genKernelToPMF G) (fin4Pop i) (fin4Pop k)).toReal =
          ∑ j : Fin 4, if max i j = k then (G (fin4Pop i)).1 j else 0 := fun i k ↦ by
      rw [stepPMF_fin4Pop_apply,
        ENNReal.toReal_sum (fun j _ ↦ by by_cases h : max i j = k <;> simp [h])]
      exact Finset.sum_congr rfl fun j _ ↦ by
        split_ifs
        · exact toReal_genKernelToPMF_apply G (fin4Pop i) j
        · simp
    have hsum4 : ∀ f : Population (Fin 4) 1 → ℝ,
        ∑ P : Population (Fin 4) 1, f P =
          f (fin4Pop 0) + f (fin4Pop 1) + f (fin4Pop 2) + f (fin4Pop 3) := fun f ↦ by
      have huniv : ({fin4Pop 0, fin4Pop 1, fin4Pop 2, fin4Pop 3} :
          Finset (Population (Fin 4) 1)) = Finset.univ := by
        ext P; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := Population.val_nonempty P; have hPeq := fin4Pop_eq_of_mem hi
        fin_cases i <;> simp [hPeq]
      have hne : ∀ {i j : Fin 4}, i ≠ j → fin4Pop i ≠ fin4Pop j := fun hij h ↦ hij (fin4Pop_inj h)
      rw [← huniv, Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp [hne]),
        Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; ring
    have heval0 : ∀ i : Fin 4, μ {ω | ω 0 = fin4Pop i} = Measure.dirac (fin4Pop 0) {fin4Pop i} :=
      fun i ↦ by
        rw [show {ω : ℕ → Population (Fin 4) 1 | ω 0 = fin4Pop i} = (fun ω ↦ ω 0) ⁻¹' {fin4Pop i}
            from rfl, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
          show μ = staticChainLaw _ _ _ _ from rfl, staticChainLaw_def,
          TauCeti.Probability.markovChainLaw_map_eval_zero]
    have hp0_zero : p0 0 = 1 := by
      change (μ {ω | ω 0 = fin4Pop 0}).toReal = 1
      rw [heval0 0, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
    have hp1_zero : p1 0 = 0 := by
      change (μ {ω | ω 0 = fin4Pop 1}).toReal = 0
      rw [heval0 1, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp [show fin4Pop 0 ≠ fin4Pop 1 from fun h ↦ by have := fin4Pop_inj h; omega]
    have hp2_zero : p2 0 = 0 := by
      change (μ {ω | ω 0 = fin4Pop 2}).toReal = 0
      rw [heval0 2, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp [show fin4Pop 0 ≠ fin4Pop 2 from fun h ↦ by have := fin4Pop_inj h; omega]
    have hmax_eval : ∀ (i j k : Fin 4), (max i j = k) ↔ (max i.1 j.1 = k.1) := fun i j k ↦ by
      rw [← Fin.val_eq_val, Fin.val_max]
    have hp0_succ : ∀ t : ℕ, p0 (t + 1) = (1 / 8 : ℝ) * p0 t := fun t ↦ by
      dsimp only [p0]; rw [staticChainLaw_eval_singleton_succ, hsum4]
      simp only [hstep_toReal, Fin.sum_univ_four, hmax_eval, hGP0, hGP1, hGP2, hGP3,
        mkFin4ProbDist, q1, q2, q3]; norm_num; ring
    have hp1_succ : ∀ t : ℕ, p1 (t + 1) = a * p0 t + (2 / 16 : ℝ) * p1 t := fun t ↦ by
      dsimp only [p0, p1]; rw [staticChainLaw_eval_singleton_succ, hsum4]
      simp only [hstep_toReal, Fin.sum_univ_four, hmax_eval, hGP0, hGP1, hGP2, hGP3,
        mkFin4ProbDist, q1, q2, q3]; norm_num; ring
    have hp2_succ : ∀ t : ℕ, p2 (t + 1) = b * p0 t + (1 / 16 : ℝ) * p1 t + (15 / 16 : ℝ) * p2 t :=
      fun t ↦ by
        dsimp only [p0, p1, p2]; rw [staticChainLaw_eval_singleton_succ, hsum4]
        simp only [hstep_toReal, Fin.sum_univ_four, hmax_eval, hGP0, hGP1, hGP2, hGP3,
          mkFin4ProbDist, q1, q2, q3]; norm_num; ring
    have hp0_form : ∀ t : ℕ, p0 t = (1 / 8 : ℝ) ^ t := fun t ↦ by
      induction t with | zero => simp [hp0_zero] | succ t ih => rw [hp0_succ, ih, pow_succ']
    obtain ⟨hβ0, hβ1, htail_le, hae_fin, _, _⟩ := base_conv_static φ le_rfl le_rfl
      (Measure.dirac (fin4Pop 0)) (genKernelToPMF G) (defaultTopN φ) (isTopN_defaultTopN φ) hGpos
    have htail_split : ∀ T : ℕ,
        μ.real {ω | (T : WithTop ℕ) < hittingTime φ 0 (fun t ω ↦ ω t) ω} =
          p0 T + p1 T + p2 T := fun T ↦ by
      rw [staticChainLaw_tail_eq_eval_omegaTrans φ 0 (fin4Pop 0) _ _ (isTopN_defaultTopN φ) T]
      have hset : {ω : ℕ → Population (Fin 4) 1 | ω T ∈ OmegaTrans φ 0 1} =
          ({ω | ω T = fin4Pop 0} ∪ {ω | ω T = fin4Pop 1}) ∪ {ω | ω T = fin4Pop 2} := by
        ext ω; simp [htrans_iff, or_assoc]
      have hmeas_at : ∀ i : Fin 4, MeasurableSet {ω : ℕ → Population (Fin 4) 1 | ω T = fin4Pop i} :=
        fun i ↦ (measurable_pi_apply T : Measurable fun ω : ℕ → Population (Fin 4) 1 ↦ ω T)
          (MeasurableSet.of_discrete (s := {fin4Pop i}))
      have hd01 : Disjoint {ω : ℕ → Population (Fin 4) 1 | ω T = fin4Pop 0}
          {ω | ω T = fin4Pop 1} := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        have := fin4Pop_inj (h1.symm.trans h2); omega
      have hd012 : Disjoint ({ω : ℕ → Population (Fin 4) 1 | ω T = fin4Pop 0} ∪
          {ω | ω T = fin4Pop 1}) {ω | ω T = fin4Pop 2} := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        rcases h1 with h1 | h1 <;> (have := fin4Pop_inj (h1.symm.trans h2); omega)
      rw [hset, measureReal_union hd012 (hmeas_at 2), measureReal_union hd01 (hmeas_at 1)]
    have hsum_tail : Summable (fun T : ℕ ↦
        μ.real {ω | (T : WithTop ℕ) < hittingTime φ 0 (fun t ω ↦ ω t) ω}) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) htail_le
        (summable_geometric_of_lt_one (sub_nonneg.mpr hβ1) (by linarith))
    have hsum_p0 : Summable p0 := by
      rw [show p0 = fun t : ℕ ↦ (1 / 8 : ℝ) ^ t from funext hp0_form]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_p1 : Summable p1 := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun T ↦ by linarith [htail_split T, show 0 ≤ p0 T from measureReal_nonneg,
        show 0 ≤ p2 T from measureReal_nonneg]) hsum_tail
    have hsum_p2 : Summable p2 := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun T ↦ by linarith [htail_split T, show 0 ≤ p0 T from measureReal_nonneg,
        show 0 ≤ p1 T from measureReal_nonneg]) hsum_tail
    have hS0 : (∑' t : ℕ, p0 t) = 8 / 7 := by
      rw [show p0 = fun t : ℕ ↦ (1 / 8 : ℝ) ^ t from funext hp0_form,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hS1 : (∑' t : ℕ, p1 t) = (8 / 7 : ℝ) * a * (8 / 7 : ℝ) := by
      have hshift := hsum_p1.tsum_eq_zero_add
      have hrec : (∑' t : ℕ, p1 (t + 1)) = a * (∑' t : ℕ, p0 t) + (2 / 16 : ℝ) * ∑' t : ℕ, p1 t :=
        by
          simp_rw [hp1_succ]
          rw [(hsum_p0.mul_left a).tsum_add (hsum_p1.mul_left (2 / 16 : ℝ)),
            tsum_mul_left, tsum_mul_left]
      rw [hp1_zero, zero_add, hrec, hS0] at hshift; linarith
    have hS2 : (∑' t : ℕ, p2 t) = 16 * (b * (8 / 7 : ℝ) + (1 / 16 : ℝ) * (∑' t : ℕ, p1 t)) := by
      have hshift := hsum_p2.tsum_eq_zero_add
      have hrec : (∑' t : ℕ, p2 (t + 1)) =
          b * (∑' t : ℕ, p0 t) + (1 / 16 : ℝ) * (∑' t : ℕ, p1 t) +
            (15 / 16 : ℝ) * ∑' t : ℕ, p2 t := by
        simp_rw [hp2_succ]
        rw [((hsum_p0.mul_left b).add (hsum_p1.mul_left (1 / 16 : ℝ))).tsum_add
            (hsum_p2.mul_left (15 / 16 : ℝ)),
          (hsum_p0.mul_left b).tsum_add (hsum_p1.mul_left (1 / 16 : ℝ)),
          tsum_mul_left, tsum_mul_left, tsum_mul_left]
      rw [hp2_zero, zero_add, hrec, hS0] at hshift; linarith
    rw [expectation_hittingTime_eq_tsum_tail μ φ 0 hae_fin hsum_tail]
    simp_rw [htail_split]
    rw [(hsum_p0.add hsum_p1).tsum_add hsum_p2, hsum_p0.tsum_add hsum_p1, hS2, hS1, hS0]; ring
  have hE1 := hexact Gfast (12 / 16) (1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by simp [Gfast, fin4Pop, q0_fast]) (by simp [Gfast, fin4Pop]) (by simp [Gfast, fin4Pop])
    (by simp [Gfast, fin4Pop]) (fun P ↦ by simpa [Gfam] using hfloor 1 le_rfl (fun _ ↦ P))
  have hE2 := hexact Gslow (1 / 16) (12 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by simp [Gslow, fin4Pop, q0_slow]) (by simp [Gslow, fin4Pop]) (by simp [Gslow, fin4Pop])
    (by simp [Gslow, fin4Pop]) (fun P ↦ by simpa [Gfam] using hfloor 2 (by decide) (fun _ ↦ P))
  rw [hE1, hE2]; norm_num

/-- Positive exactness companion to `\label{thm:mono}`: when there is a single transient level
($K(\varepsilon) = \ell(P_0) + 1$) and at each memory depth $m$ every window at level $\ell(P_0)$
has identical single-proposal escape probability, monotone learning implies exact antitone
ordering $\mathbb{E}_{m_2}[\tau_\varepsilon \mid P_0] \le \mathbb{E}_{m_1}[\tau_\varepsilon \mid
P_0]$. -/
theorem expected_hittingTime_anti_of_single_transient_level {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] {N M : ℕ} [NeZero N] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (P₀ : Population X N) (hsingle : (targetLevel φ ε).1 = levelNat φ ε P₀ + 1)
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (hmono : IsMonotoneLearner φ Gfam) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂)
    (hpos₁ : HasWindowUniformPositivity hm₁ α (Gfam m₁))
    (hpos₂ : HasWindowUniformPositivity (hm₁.trans h12) α (Gfam m₂))
    (hconst : ∀ (m : ℕ) (hm : 1 ≤ m), ∃ q : ℝ, ∀ (S : Fin m → Population X N),
      level φ ε (lastPool hm S) = level φ ε P₀ →
      pmfSetProb (genKernelToPMF (Gfam m S) (lastPool hm S)) (escapeSet φ (level φ ε P₀)) = q) :
    ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(windowPathLaw (hm₁.trans h12) (Measure.dirac P₀) (Gfam m₂) M sel) ≤
      ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(windowPathLaw hm₁ (Measure.dirac P₀) (Gfam m₁) M sel) := by
  have hexact_one : ∀ (m : ℕ) (hm : 1 ≤ m) (hpos : HasWindowUniformPositivity hm α (Gfam m)),
      ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
          ∂(windowPathLaw hm (Measure.dirac P₀) (Gfam m) M sel) =
        1 / windowBatchEscapeProb hm φ ε (Gfam m) M (level φ ε P₀) := by
    intro m hm hpos
    let μ := windowPathLaw hm (Measure.dirac P₀) (Gfam m) M sel
    let F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X) :=
      fun _ h ↦ genKernelToPMF (Gfam m (paddedWindow m h))
    let k₀ : Fin (numLevels φ) := level φ ε P₀
    have hk0_nat : k₀.1 = levelNat φ ε P₀ := rfl
    obtain ⟨qm, hqm⟩ := hconst m hm
    have hq_eq : windowSingleEscapeProb hm φ ε (Gfam m) k₀ = qm := by
      have hset : {r : ℝ | ∃ S : Fin m → Population X N, level φ ε (lastPool hm S) = k₀ ∧
          r = pmfSetProb (genKernelToPMF (Gfam m S) (lastPool hm S)) (escapeSet φ k₀)} = {qm} := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨S, hS, hr⟩ ↦ hr.trans (hqm S hS),
          fun hr ↦ ⟨fun _ ↦ P₀, rfl, hr.trans (hqm (fun _ ↦ P₀) rfl).symm⟩⟩
      rw [windowSingleEscapeProb_def, hset, csInf_singleton]
    have hkt : k₀ < targetLevel φ ε := by change k₀.1 < (targetLevel φ ε).1; omega
    have hqm_pos : 0 < qm := hq_eq ▸ windowSingleEscapeProb_pos hm φ hε (Gfam m) hpos hkt ⟨P₀, rfl⟩
    have hqm_le1 : qm ≤ 1 := hq_eq ▸ windowSingleEscapeProb_le_one hm φ ε (Gfam m) k₀
    have hp_pos : 0 < batchEscapeProb qm M := batchEscapeProb_pos hqm_pos hqm_le1 hM
    have hp_le1 : batchEscapeProb qm M ≤ 1 := batchEscapeProb_le_one hqm_le1 M
    have hpre_eq_notMem : ∀ (P : Population X N) (hP : level φ ε P = k₀),
        sel P ⁻¹' OmegaTrans φ ε N = {c : Fin M → X | ∀ i : Fin M, c i ∉ escapeSet φ k₀} := by
      intro P hP; ext c
      simp only [Set.mem_preimage, mem_OmegaTrans_iff_level_lt, Set.mem_ofPred_eq,
        mem_escapeSet_iff, not_lt]
      have hfitP : eliteFitness φ P = levelVal φ k₀ := by
        have hrk : eliteRank φ P = k₀ := by
          by_contra hne; rw [level_def] at hP
          rcases le_total (targetLevel φ ε) (eliteRank φ P) with hge | hlt
          · rw [min_eq_left hge] at hP; exact hkt.ne hP.symm
          · rw [min_eq_right hlt] at hP; exact hne hP
        rw [← hrk, levelVal_eliteRank]
      constructor
      · intro hlt i
        have hsel_le : level φ ε (sel P c) ≤ k₀ := by
          change (level φ ε (sel P c)).1 ≤ k₀.1
          have : (level φ ε (sel P c)).1 < (targetLevel φ ε).1 := hlt; omega
        have hrk : eliteRank φ (sel P c) < targetLevel φ ε := by
          by_contra! hge; exact hlt.not_ge (by rw [level_def, min_eq_left hge])
        have hsel_eq : eliteFitness φ (sel P c) ≤ levelVal φ k₀ := by
          rw [← levelVal_eliteRank φ (sel P c), levelVal_le_iff]
          rwa [level_def, min_eq_right hrk.le] at hsel_le
        exact (apply_le_eliteFitness_of_isTopN (hsel P c) i).trans hsel_eq
      · intro hall
        have hmax_le : eliteFitness φ (sel P c) ≤ levelVal φ k₀ := by
          rw [eliteFitness_eq_max_of_isTopN (hsel P c)]
          refine Finset.sup'_le _ _ fun x hx ↦ ?_
          rcases Finset.mem_union.mp hx with hxP | hxC
          · exact (le_eliteFitness φ hxP).trans hfitP.le
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxC; exact hall i
        exact (level_le_eliteRank φ ε (sel P c)).trans_lt
          (((levelVal_le_iff.mp (by rw [levelVal_eliteRank]; exact hmax_le))).trans_lt hkt)
    have hstep_trans : ∀ (P : Population X N) (p : PMF X),
        level φ ε P = k₀ → pmfSetProb p (escapeSet φ k₀) = qm →
        (stepPMF M sel (fun _ ↦ p) P).toMeasure (OmegaTrans φ ε N) =
          ENNReal.ofReal (1 - batchEscapeProb qm M) := by
      intro P p hP hpq
      rw [stepPMF_def, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply,
        hpre_eq_notMem P hP, prodPMF_outer_forall_notMem, ← ofReal_pmfSetProb, hpq,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hqm_pos.le,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hqm_le1), batchEscapeProb_def, sub_sub_cancel]
    have hae_init := windowPathLaw_ae_init hm P₀ (Gfam m) sel
    have hae_mono := windowPathLaw_ae_mono_levelNat hm φ ε P₀ (Gfam m) sel hsel
    have htail_eq : ∀ T : ℕ,
        μ.real {ω : ℕ → Population X N | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} =
          (1 - batchEscapeProb qm M) ^ T := by
      intro T; induction T with
      | zero =>
        rw [pow_zero]
        have h0_ae : {ω : ℕ → Population X N |
            ((0 : ℕ) : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} =ᵐ[μ] Set.univ := by
          filter_upwards [hae_init, hae_mono] with ω h0 hmo
          simp only [Set.mem_univ, iff_true]
          exact (hittingTime_gt_iff_eval_mem_omegaTrans hmo 0).mpr
            (by rw [h0, mem_OmegaTrans_iff_level_lt]; exact hkt)
        rw [Measure.real, measure_congr h0_ae, measure_univ, ENNReal.toReal_one]
      | succ T ih =>
        let E : ℕ → Set (ℕ → Population X N) := fun n ↦
          {ω : ℕ → Population X N | ∀ j ≤ n, level φ ε (ω j) = k₀}
        have hE_ae : ∀ n : ℕ, {ω : ℕ → Population X N |
            (n : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} =ᵐ[μ] E n := fun n ↦ by
          filter_upwards [hae_init, hae_mono] with ω h0 hmo
          simp only [Set.mem_ofPred_eq, E]
          rw [hittingTime_gt_iff_eval_mem_omegaTrans hmo n, mem_OmegaTrans_iff_level_lt]
          refine ⟨fun hlt j hj ↦ ?_, fun hall ↦ by rw [hall n le_rfl]; exact hkt⟩
          have h1 : k₀.1 ≤ (level φ ε (ω j)).1 := by
            rw [hk0_nat, ← h0]; exact hmo (Nat.zero_le j)
          have h2 : (level φ ε (ω j)).1 < (targetLevel φ ε).1 :=
            (Fin.le_def.mpr (hmo hj)).trans_lt hlt
          exact Fin.ext (by omega)
        have hE_meas : MeasurableSet[Filtration.piLE T] (E T) := by
          rw [show E T = ⋂ j ∈ Finset.range (T + 1),
              (fun ω : ℕ → Population X N ↦ ω j) ⁻¹' {P | level φ ε P = k₀} by ext ω; simp [E]]
          exact MeasurableSet.biInter (Finset.range (T + 1)).countable_toSet fun j hj ↦
            Filtration.piLE.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _
              (Filtration.adapted_piLE j MeasurableSet.of_discrete)
        have hE_succ_ae : E (T + 1) =ᵐ[μ]
            E T ∩ (fun ω : ℕ → Population X N ↦ ω (T + 1)) ⁻¹' OmegaTrans φ ε N := by
          filter_upwards [hae_init, hae_mono] with ω h0 hmo
          simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
            mem_OmegaTrans_iff_level_lt]
          refine ⟨fun hall ↦ ⟨fun j hj ↦ hall j (hj.trans (Nat.le_succ T)),
            (hall (T + 1) le_rfl).symm ▸ hkt⟩, fun ⟨hall, hlt⟩ j hj ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le hj with hjlt | rfl
          · exact hall j (Nat.le_of_lt_succ hjlt)
          · have h1 : k₀.1 ≤ (level φ ε (ω (T + 1))).1 := by
              rw [hk0_nat, ← h0]; exact hmo (Nat.zero_le (T + 1))
            have h2 : (level φ ε (ω (T + 1))).1 < (targetLevel φ ε).1 := hlt
            exact Fin.ext (by omega)
        have hstep_meas : μ (E T ∩ (fun ω : ℕ → Population X N ↦ ω (T + 1)) ⁻¹'
            OmegaTrans φ ε N) = ENNReal.ofReal (1 - batchEscapeProb qm M) * μ (E T) := by
          rw [show μ = windowPathLaw hm (Measure.dirac P₀) (Gfam m) M sel from rfl,
            windowPathLaw_def, adaptivePathLaw_inter_succ (Measure.dirac P₀) F sel T hE_meas
              (OmegaTrans φ ε N)]
          have hcongr : ∫⁻ ω in E T, (stepPMF M sel (F T fun i ↦ ω i.1) (ω T)).toMeasure
              (OmegaTrans φ ε N) ∂adaptivePathLaw (Measure.dirac P₀) F M sel =
              ∫⁻ _ in E T, ENNReal.ofReal (1 - batchEscapeProb qm M)
                ∂adaptivePathLaw (Measure.dirac P₀) F M sel :=
            setLIntegral_congr_fun (Filtration.piLE.le T _ hE_meas) fun ω hω ↦ by
              let hpref : Fin (T + 1) → Population X N := fun i ↦ ω i.1
              have hlast : lastPool hm (paddedWindow m hpref) = ω T := by
                simpa [hpref, Fin.last] using lastPool_paddedWindow hm hpref
              have hP : level φ ε (ω T) = k₀ := hω T le_rfl
              have hval := hqm (paddedWindow m hpref) (hlast.symm ▸ hP)
              rw [hlast] at hval
              exact hstep_trans (ω T) (F T hpref (ω T)) hP hval
          rw [hcongr, setLIntegral_const]
        have hreal_step : μ.real (E (T + 1)) = (1 - batchEscapeProb qm M) * μ.real (E T) := by
          rw [Measure.real, measure_congr hE_succ_ae, hstep_meas,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp_le1)]; rfl
        have hEq1 : μ.real
            {ω | ((T + 1 : ℕ) : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} =
            μ.real (E (T + 1)) := congrArg ENNReal.toReal (measure_congr (hE_ae (T + 1)))
        have hEq0 : μ.real {ω | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω} =
            μ.real (E T) := congrArg ENNReal.toReal (measure_congr (hE_ae T))
        rw [hEq1, hreal_step, ← hEq0, ih, pow_succ']
    obtain ⟨_, _, _, hae_fin, _, _⟩ :=
      window_conv hm φ hε hM (Measure.dirac P₀) (Gfam m) sel hsel hpos
    have hsum : Summable (fun T : ℕ ↦
        μ.real {ω | (T : WithTop ℕ) < hittingTime φ ε (fun t ω ↦ ω t) ω}) := by
      simp_rw [htail_eq]
      exact summable_geometric_of_lt_one (sub_nonneg.mpr hp_le1) (by linarith)
    rw [expectation_hittingTime_eq_tsum_tail μ φ ε hae_fin hsum]
    simp_rw [htail_eq]
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hp_le1) (by linarith), windowBatchEscapeProb_def,
      hq_eq, one_div]; ring_nf
  rw [hexact_one m₂ (hm₁.trans h12) hpos₂, hexact_one m₁ hm₁ hpos₁]
  exact one_div_le_one_div_of_le
    (windowBatchEscapeProb_pos hm₁ φ hε hM (Gfam m₁) hpos₁
      (show level φ ε P₀ < targetLevel φ ε by change levelNat φ ε P₀ < (targetLevel φ ε).1; omega)
      ⟨P₀, rfl⟩)
    (windowBatchEscapeProb_mono ε hmono hm₁ h12 M _)

end ExactExpectationAndCounterexample

/-! ### 6. Monotone chain, memory hierarchy, $m \to \infty$ limit bridge, and difficulty -/

section HierarchyAndLimit

variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

/-- Saturated limiting single-proposal escape probability $q_k^\infty = \sup_{m \ge 1} q_k^m$. -/
noncomputable def limitSingleEscapeProb (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) : ℝ :=
  ⨆ m : {m : ℕ // 1 ≤ m}, windowSingleEscapeProb m.2 φ ε (Gfam m.1) k
lemma limitSingleEscapeProb_def (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) :
    limitSingleEscapeProb φ ε Gfam k =
      ⨆ m : {m : ℕ // 1 ≤ m}, windowSingleEscapeProb m.2 φ ε (Gfam m.1) k := (rfl)

/-- Saturated limiting batch escape probability $p_k^\infty = 1 - (1 - q_k^\infty)^M$. -/
noncomputable def limitBatchEscapeProb (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (k : Fin (numLevels φ)) : ℝ :=
  batchEscapeProb (limitSingleEscapeProb φ ε Gfam k) M
lemma limitBatchEscapeProb_def (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (M : ℕ)
    (k : Fin (numLevels φ)) :
    limitBatchEscapeProb φ ε Gfam M k = batchEscapeProb (limitSingleEscapeProb φ ε Gfam k) M :=
  (rfl)

private lemma bddAbove_windowSingleEscapeProb (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) :
    BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ windowSingleEscapeProb m.2 φ ε (Gfam m.1) k) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact windowSingleEscapeProb_le_one m.2 φ ε (Gfam m.1) k⟩

lemma windowSingleEscapeProb_le_limitSingleEscapeProb (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) {m : ℕ} (hm : 1 ≤ m)
    (k : Fin (numLevels φ)) :
    windowSingleEscapeProb hm φ ε (Gfam m) k ≤ limitSingleEscapeProb φ ε Gfam k :=
  le_ciSup (bddAbove_windowSingleEscapeProb φ ε Gfam k) ⟨m, hm⟩

lemma limitSingleEscapeProb_le_one (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) (k : Fin (numLevels φ)) :
    limitSingleEscapeProb φ ε Gfam k ≤ 1 :=
  ciSup_le fun m ↦ windowSingleEscapeProb_le_one m.2 φ ε (Gfam m.1) k

lemma windowBatchEscapeProb_le_limitBatchEscapeProb (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N) {m : ℕ} (hm : 1 ≤ m)
    (M : ℕ) (k : Fin (numLevels φ)) :
    windowBatchEscapeProb hm φ ε (Gfam m) M k ≤ limitBatchEscapeProb φ ε Gfam M k :=
  batchEscapeProb_mono (windowSingleEscapeProb_le_limitSingleEscapeProb φ ε Gfam hm k)
    (limitSingleEscapeProb_le_one φ ε Gfam k) M

/-- Corollary: under uniform positivity $\alpha$ and monotone learning,
at any inhabited level $k$, the single-proposal escape probabilities satisfy
$\alpha |A_k^+| \le q_k^1$, are monotone in $m \ge 1$, and converge monotonically to
$q_k^\infty$. -/
theorem monotone_chain_windowEscapeProb {φ : X → ℝ} (ε : ℝ) {α : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hpos₁ : HasWindowUniformPositivity le_rfl α (Gfam 1)) (hmono : IsMonotoneLearner φ Gfam)
    {k : Fin (numLevels φ)} (hk : ∃ P : Population X N, level φ ε P = k) :
    α * (Set.ncard (escapeSet φ k) : ℝ) ≤ windowSingleEscapeProb le_rfl φ ε (Gfam 1) k ∧
      Monotone (fun m : ℕ ↦ windowSingleEscapeProb (Nat.succ_pos m) φ ε (Gfam (m + 1)) k) ∧
      Tendsto (fun m : ℕ ↦ windowSingleEscapeProb (Nat.succ_pos m) φ ε (Gfam (m + 1)) k)
        atTop (𝓝 (limitSingleEscapeProb φ ε Gfam k)) := by
  have hmon : Monotone (fun m : ℕ ↦
      windowSingleEscapeProb (Nat.succ_pos m) φ ε (Gfam (m + 1)) k) := fun a b hab ↦
    windowSingleEscapeProb_mono ε hmono (Nat.succ_pos a) (Nat.add_le_add_right hab 1) k
  have hbdd : BddAbove (Set.range fun m : ℕ ↦
      windowSingleEscapeProb (Nat.succ_pos m) φ ε (Gfam (m + 1)) k) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact windowSingleEscapeProb_le_one (Nat.succ_pos m) φ ε (Gfam _) k⟩
  have hsup_eq : (⨆ m : ℕ, windowSingleEscapeProb (Nat.succ_pos m) φ ε (Gfam (m + 1)) k) =
      limitSingleEscapeProb φ ε Gfam k := by
    refine le_antisymm (ciSup_le fun m ↦ le_ciSup (bddAbove_windowSingleEscapeProb φ ε Gfam k)
      ⟨m + 1, Nat.succ_pos m⟩) (ciSup_le fun ⟨d, hd⟩ ↦ ?_)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    exact le_ciSup hbdd n
  exact ⟨mul_ncard_le_windowSingleEscapeProb le_rfl φ ε (Gfam 1) hpos₁ hk, hmon,
    hsup_eq ▸ tendsto_atTop_ciSup hmon hbdd⟩

/-- Theorem: memory hierarchy ordering the layered hitting-time bounds
from the $m \to \infty$ limit through depth $m + 1$, depth $m$, depth $1$, and the no-memory
uniform-exploration baseline $q_k^0 = \alpha |A_k^+|$. -/
theorem memory_hierarchy_layeredBound {φ : X → ℝ} {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M)
    (P₀ : Population X N) {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hpos : ∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm α (Gfam m))
    (hmono : IsMonotoneLearner φ Gfam) {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / limitBatchEscapeProb φ ε Gfam M k) ≤
      (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) M k) ∧
    (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) M k) ≤
      (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb hm φ ε (Gfam m) M k) ∧
    (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb hm φ ε (Gfam m) M k) ≤
      (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb le_rfl φ ε (Gfam 1) M k) ∧
    (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb le_rfl φ ε (Gfam 1) M k) ≤
      (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / batchEscapeProb (α * (Set.ncard (escapeSet φ k) : ℝ)) M) := by
  refine ⟨?_, windowLayeredBound_anti hε hM P₀ hmono hm (Nat.le_succ m) (hpos m hm),
    windowLayeredBound_anti hε hM P₀ hmono le_rfl hm (hpos 1 le_rfl), ?_⟩
  · refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
    exact one_div_le_one_div_of_le
      (windowBatchEscapeProb_pos (Nat.le_succ_of_le hm) φ hε hM (Gfam (m + 1))
        (hpos (m + 1) (Nat.le_succ_of_le hm)) hk.2
        (exists_population_at_level_of_le φ ε hk.1 hk.2.le))
      (windowBatchEscapeProb_le_limitBatchEscapeProb φ ε Gfam (Nat.le_succ_of_le hm) M k)
  · refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
    obtain ⟨x, hx⟩ := targetSet_nonempty φ hε; rw [mem_targetSet_iff] at hx
    have hncard_pos : 0 < Set.ncard (escapeSet φ k) := (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨x, by rw [mem_escapeSet_iff]; exact ((lt_targetLevel_iff φ hε).mp hk.2).trans_le hx⟩
    have hq0_le_q1 := mul_ncard_le_windowSingleEscapeProb le_rfl φ ε (Gfam 1) (hpos 1 le_rfl)
      (exists_population_at_level_of_le φ ε hk.1 hk.2.le)
    have hq1_le1 := windowSingleEscapeProb_le_one le_rfl φ ε (Gfam 1) k
    have hp0_pos := batchEscapeProb_pos
      (mul_pos (hpos 1 le_rfl (fun _ ↦ P₀)).pos (Nat.cast_pos.mpr hncard_pos))
      (hq0_le_q1.trans hq1_le1) hM
    exact one_div_le_one_div_of_le hp0_pos (batchEscapeProb_mono hq0_le_q1 hq1_le1 M)

/-- Theorem (`\label{thm:limit}`, window bridge): as $m \to \infty$, the $m$-step layered
hitting-time bound converges to the limiting layered bound $\sum_{k=k_0}^{K(\varepsilon)-1}
1 / p_k^\infty$. -/
theorem tendsto_windowLayeredBound {φ : X → ℝ} {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M)
    (P₀ : Population X N) {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hpos₁ : HasWindowUniformPositivity le_rfl α (Gfam 1)) (hmono : IsMonotoneLearner φ Gfam) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowBatchEscapeProb (Nat.succ_pos m) φ ε (Gfam (m + 1)) M k)
      atTop (𝓝 (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / limitBatchEscapeProb φ ε Gfam M k)) := by
  have hlim := tendsto_sum_inv_one_sub_pow (Finset.Ico (level φ ε P₀) (targetLevel φ ε)) hM
    (q := fun k m ↦ windowSingleEscapeProb (Nat.succ_pos m) φ ε (Gfam (m + 1)) k)
    (qInf := fun k ↦ limitSingleEscapeProb φ ε Gfam k)
    (fun k hk ↦ let ⟨h0, h1⟩ := Finset.mem_Ico.mp hk
      ⟨(windowSingleEscapeProb_pos le_rfl φ hε (Gfam 1) hpos₁ h1
        (exists_population_at_level_of_le φ ε h0 h1.le)).trans_le
        (windowSingleEscapeProb_le_limitSingleEscapeProb φ ε Gfam le_rfl k),
        limitSingleEscapeProb_le_one φ ε Gfam k⟩)
    (fun k hk ↦ let ⟨h0, h1⟩ := Finset.mem_Ico.mp hk
      (monotone_chain_windowEscapeProb ε hpos₁ hmono
        (exists_population_at_level_of_le φ ε h0 h1.le)).2.2)
  simpa only [windowBatchEscapeProb_def, limitBatchEscapeProb_def, batchEscapeProb_def] using hlim

/-- Memory-adjusted landscape difficulty $D^m = \sum_{k=\ell(P_0)}^{K(\varepsilon)-1} 1 / q_k^m$
(`\S 4.4`, lines 1403–1406). -/
noncomputable def memoryAdjustedDifficulty {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N) : ℝ :=
  ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 1 / windowSingleEscapeProb hm φ ε G k
lemma memoryAdjustedDifficulty_def {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) (ε : ℝ)
    (P₀ : Population X N) (G : (Fin m → Population X N) → GenKernelSpace X N) :
    memoryAdjustedDifficulty hm φ ε P₀ G =
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowSingleEscapeProb hm φ ε G k := (rfl)

/-- Memory-adjusted landscape difficulty is antitone in memory depth: $D^{m_2} \le D^{m_1}$ for
$1 \le m_1 \le m_2$ under monotone learning and uniform positivity (`\S 4.4`, ll. 1404–1406). -/
theorem memoryAdjustedDifficulty_anti {φ : X → ℝ} {ε α : ℝ} (hε : 0 ≤ ε) (P₀ : Population X N)
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hmono : IsMonotoneLearner φ Gfam) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂)
    (hpos₁ : HasWindowUniformPositivity hm₁ α (Gfam m₁)) :
    memoryAdjustedDifficulty (hm₁.trans h12) φ ε P₀ (Gfam m₂) ≤
      memoryAdjustedDifficulty hm₁ φ ε P₀ (Gfam m₁) := by
  refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
  exact one_div_le_one_div_of_le (windowSingleEscapeProb_pos hm₁ φ hε (Gfam m₁) hpos₁ hk.2
    (exists_population_at_level_of_le φ ε hk.1 hk.2.le))
    (windowSingleEscapeProb_mono ε hmono hm₁ h12 k)
end HierarchyAndLimit
end Papers.arxiv_2607_22211
