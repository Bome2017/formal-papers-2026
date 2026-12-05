module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Sofronov, Joanna Rymaszewska,
   Krzysztof J. Szajowski, "Holistic Decision-Making in Stopping Problems: Emphasizing
   Psychological Aspects", arXiv:2604.25696, https://arxiv.org/abs/2604.25696v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Finite-Horizon Homogeneous Markov Chain Optimal Stopping

Formalizes Section 2.1 of Georgy Sofronov, Joanna Rymaszewska, and Krzysztof J. Szajowski,
*Holistic Decision-Making in Stopping Problems: Emphasizing Psychological Aspects*
(`arXiv:2604.25696v1`).

## Main declarations

- `Papers.arxiv_2604_25696.IsFiniteHorizonStoppingTime`,
  `Papers.arxiv_2604_25696.admissibleStoppingTimes`: Markov moments bounded by the horizon `N`
  with respect to the canonical path-space filtration `MeasureTheory.Filtration.piLE`.
- `Papers.arxiv_2604_25696.meanOperator`, `Papers.arxiv_2604_25696.maxOperator`: the one-step
  conditional expectation operator `T` and Bellman maximum operator `Q`.
- `Papers.arxiv_2604_25696.bellmanValue`, `Papers.arxiv_2604_25696.optimalStoppingValue`:
  the backward dynamic programming value function and the supremum expected stopped reward over
  admissible stopping times.
- `Papers.arxiv_2604_25696.stoppingRegion`,
  `Papers.arxiv_2604_25696.shiftedOptimalStoppingTime`: the optimal stopping regions `A_n` and
  the first-hitting stopping time `τ⋆`.
- `Papers.arxiv_2604_25696.bellman_optimal_stopping`: the finite-horizon Bellman dynamic
  programming theorem and optimality of the first-hitting stopping time.
- `Papers.arxiv_2604_25696.sum_vs_sup_value_counterexample`: counterexample showing why the
  value function uses `sSup` rather than a sum over stopping times.

## Source correspondence

- `\label{MEKSzST}` (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 199–205):
  `IsFiniteHorizonStoppingTime`, `admissibleStoppingTimes`, `optimalStoppingValue`.
- `\eqref{MEKSzOperT}`, `\eqref{MEKSzOperQ}` (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 208–211):
  `meanOperator`, `maxOperator`.
- Unnamed Theorem (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 212–219):
  `bellman_optimal_stopping`, `stoppingRegion`, `shiftedOptimalStoppingTime`.

## Formalization Notes

- Equation (1) (`\label{MEKSzOSV}`, `KSzGSJR_Matrix28iv2026arxiv.tex:202`) prints a summation
  $\sum_{\tau \in \mathcal{S}_n^N}$ instead of a supremum $\sup_{\tau \in \mathcal{S}_n^N}$ in the
  definition of the optimal stopping value function. We formalize the supremum value function and
  provide `sum_vs_sup_value_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2604_25696

section Definitions

variable {α : Type*} [MeasurableSpace α]

/-- A stopping time `τ : (ℕ → α) → WithTop ℕ` with respect to the natural path filtration
`Filtration.piLE` that stops almost surely (here everywhere) on or before horizon `N`. -/
def IsFiniteHorizonStoppingTime (N : ℕ) (τ : (ℕ → α) → WithTop ℕ) : Prop :=
  IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) τ ∧ ∀ ω, τ ω ≤ (N : WithTop ℕ)

/-- The set `𝒮_n^N` of finite-horizon stopping times bounded below by `n` and above by `N`. -/
def admissibleStoppingTimes (n N : ℕ) : Set ((ℕ → α) → WithTop ℕ) :=
  {τ | IsFiniteHorizonStoppingTime N τ ∧ ∀ ω, (n : WithTop ℕ) ≤ τ ω}

/-- Reward collected when stopping a path `ω` at the finite stopping time `τ` (defaulting to `N`
if `τ ω = ⊤`). -/
def stoppedReward (f : ℕ → α → ℝ) (N : ℕ) (τ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α) : ℝ :=
  f ((τ ω).untopD N) (ω ((τ ω).untopD N))

/-- Reward collected from initial time `n` after waiting `σ` additional steps. -/
def shiftedStoppedReward (f : ℕ → α → ℝ) (n M : ℕ) (σ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α) : ℝ :=
  f (n + (σ ω).untopD M) (ω ((σ ω).untopD M))

/-- The one-step transition mean operator `(T g)(n, x) = ∫ y, g (n + 1) y ∂(κ x)`. -/
def meanOperator (κ : Kernel α α) (g : ℕ → α → ℝ) (n : ℕ) (x : α) : ℝ :=
  ∫ y, g (n + 1) y ∂(κ x)

/-- The Bellman maximum operator `(Q g)(n, x) = max (f n x) ((T g)(n, x))`. -/
def maxOperator (κ : Kernel α α) (f g : ℕ → α → ℝ) (n : ℕ) (x : α) : ℝ :=
  max (f n x) (meanOperator κ g n x)

/-- Auxiliary backward recursion computing the Bellman value `k` steps before the horizon. -/
def bellmanAux (κ : Kernel α α) (f : ℕ → α → ℝ) : ℕ → ℕ → α → ℝ
  | 0, n, x => f n x
  | k + 1, n, x => max (f n x) (meanOperator κ (fun m y => bellmanAux κ f k m y) n x)

/-- The backward dynamic programming value function `v(n, x)` with horizon `N`. -/
def bellmanValue (κ : Kernel α α) (f : ℕ → α → ℝ) (N n : ℕ) (x : α) : ℝ :=
  bellmanAux κ f (N - n) n x

/-- The optimal stopping region `A_n = {x | (T v)(n, x) ≤ f(n, x)}` at time `n`. -/
def stoppingRegion (κ : Kernel α α) (f : ℕ → α → ℝ) (N n : ℕ) : Set α :=
  {x | meanOperator κ (bellmanValue κ f N) n x ≤ f n x}

/-- Auxiliary first-hitting time in `stoppingRegion` over `k` remaining steps from time `n`. -/
def shiftedOptStopAux (κ : Kernel α α) (f : ℕ → α → ℝ) (N : ℕ) :
    ℕ → ℕ → (ℕ → α) → WithTop ℕ
  | 0, _, _ => (0 : WithTop ℕ)
  | k + 1, n, ω =>
    @ite _ (ω 0 ∈ stoppingRegion κ f N n) (Classical.propDecidable _)
      (0 : WithTop ℕ) (1 + shiftedOptStopAux κ f N k (n + 1) (shift α ω))

/-- The first-hitting stopping time `τ⋆` starting at time `n` with horizon `N` (shifted to start
at `0` when the chain is started at `X_n = x`). -/
def shiftedOptimalStoppingTime (κ : Kernel α α) (f : ℕ → α → ℝ) (N n : ℕ) (ω : ℕ → α) :
    WithTop ℕ :=
  shiftedOptStopAux κ f N (N - n) n ω

/-- The optimal stopping value function `v(n, x) = sup_{σ ∈ 𝒮_0^{N-n}} 𝔼_x[f(n + σ, X_σ)]`. -/
def optimalStoppingValue (κ : Kernel α α) [IsMarkovKernel κ]
    (f : ℕ → α → ℝ) (N n : ℕ) (x : α) : ℝ :=
  sSup ((fun σ => ∫ ω, shiftedStoppedReward f n (N - n) σ ω
      ∂(markovChainLaw (Measure.dirac x) κ)) ''
    admissibleStoppingTimes 0 (N - n))

end Definitions

section BellmanProperties

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
/-- At the horizon `N`, `bellmanValue` equals the terminal reward `f N`. -/
@[simp]
lemma bellmanValue_self (κ : Kernel α α) (f : ℕ → α → ℝ) (N : ℕ) (x : α) :
    bellmanValue κ f N N x = f N x := by
  simp [bellmanValue, bellmanAux]

omit [MeasurableSingletonClass α] in
/-- For `n < N`, `bellmanValue` satisfies the dynamic programming equation
`v(n, x) = max (f n x) ((T v)(n, x))`. -/
lemma bellmanValue_eq_maxOperator (κ : Kernel α α) (f : ℕ → α → ℝ) {N n : ℕ} (hn : n < N)
    (x : α) :
    bellmanValue κ f N n x = maxOperator κ f (bellmanValue κ f N) n x := by
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  simp only [bellmanValue, hsub, bellmanAux, maxOperator, meanOperator]

omit [MeasurableSingletonClass α] in
private lemma measurable_meanOperator_of_measurable (κ : Kernel α α) [IsMarkovKernel κ]
    (g : ℕ → α → ℝ) (hg : ∀ m, Measurable (g m)) (n : ℕ) :
    Measurable (meanOperator κ g n) := by
  have h2 : StronglyMeasurable (Function.uncurry fun (_ : α) (y : α) => g (n + 1) y) :=
    ((hg (n + 1)).comp (measurable_snd : Measurable fun p : α × α => p.2)).stronglyMeasurable
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ) h2).measurable

omit [MeasurableSingletonClass α] in
private lemma measurable_bellmanAux (κ : Kernel α α) [IsMarkovKernel κ] (f : ℕ → α → ℝ)
    (hf : ∀ m, Measurable (f m)) :
    ∀ k n, Measurable (bellmanAux κ f k n)
  | 0, n => hf n
  | k + 1, n =>
    (hf n).max (measurable_meanOperator_of_measurable κ (fun m y => bellmanAux κ f k m y)
      (measurable_bellmanAux κ f hf k) n)

omit [MeasurableSingletonClass α] in
private lemma norm_bellmanAux_le (κ : Kernel α α) [IsMarkovKernel κ] (f : ℕ → α → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ m x, ‖f m x‖ ≤ C) :
    ∀ k n x, ‖bellmanAux κ f k n x‖ ≤ C
  | 0, n, x => hfC n x
  | k + 1, n, x => by
    have hmean : ‖meanOperator κ (fun m y => bellmanAux κ f k m y) n x‖ ≤ C := by
      calc ‖∫ y, bellmanAux κ f k (n + 1) y ∂(κ x)‖
          ≤ ∫ y, ‖bellmanAux κ f k (n + 1) y‖ ∂(κ x) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, C ∂(κ x) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const C) (ae_of_all _ fun y => norm_bellmanAux_le κ f hC hfC k (n + 1) y)
        _ = C := by simp
    rw [bellmanAux, Real.norm_eq_abs, abs_le]
    have h1 := abs_le.mp (hfC n x)
    have h2 := abs_le.mp hmean
    exact ⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩

omit [MeasurableSingletonClass α] in
/-- Measurability of `bellmanValue κ f N n` in the state variable. -/
lemma measurable_bellmanValue (κ : Kernel α α) [IsMarkovKernel κ] (f : ℕ → α → ℝ)
    (hf : ∀ m, Measurable (f m)) (N n : ℕ) :
    Measurable (bellmanValue κ f N n) :=
  measurable_bellmanAux κ f hf (N - n) n

omit [MeasurableSingletonClass α] in
/-- Uniform norm bound on `bellmanValue κ f N n` when `f` is bounded by `C ≥ 0`. -/
lemma norm_bellmanValue_le (κ : Kernel α α) [IsMarkovKernel κ] (f : ℕ → α → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ m x, ‖f m x‖ ≤ C) (N n : ℕ) (x : α) :
    ‖bellmanValue κ f N n x‖ ≤ C :=
  norm_bellmanAux_le κ f hC hfC (N - n) n x

private def prependPath (x : α) (ω : ℕ → α) : ℕ → α
  | 0 => x
  | m + 1 => ω m

omit [MeasurableSingletonClass α] in
private lemma measurable_prependPath (x : α) (m : ℕ) :
    @Measurable (ℕ → α) (ℕ → α)
      ((Filtration.piLE (X := fun _ : ℕ => α)) m)
      ((Filtration.piLE (X := fun _ : ℕ => α)) (m + 1))
      (prependPath x) := by
  have h1 : (Filtration.piLE (X := fun _ : ℕ => α)) m =
      MeasurableSpace.comap (fun ω (i : Fin (m + 1)) => ω i.1) MeasurableSpace.pi :=
    Filtration.piLE_eq_comap_prefix (α := α) m
  have h2 : (Filtration.piLE (X := fun _ : ℕ => α)) (m + 1) =
      MeasurableSpace.comap (fun ω (i : Fin (m + 2)) => ω i.1) MeasurableSpace.pi :=
    Filtration.piLE_eq_comap_prefix (α := α) (m + 1)
  rw [h1, h2]
  intro s hs
  rw [MeasurableSpace.measurableSet_comap] at hs ⊢
  rcases hs with ⟨A, hA, rfl⟩
  have hcomp : (fun ω (i : Fin (m + 2)) => prependPath x ω i.1) =
      (fun (w : Fin (m + 1) → α) (i : Fin (m + 2)) =>
        Fin.cases (motive := fun _ => α) x (fun j => w j) i) ∘
        (fun ω (i : Fin (m + 1)) => ω i.1) := by
    ext ω i
    refine Fin.cases ?_ ?_ i <;> simp [prependPath]
  refine ⟨(fun (w : Fin (m + 1) → α) (i : Fin (m + 2)) =>
      Fin.cases (motive := fun _ => α) x (fun j => w j) i) ⁻¹' A,
    ?_, ?_⟩
  · refine hA.preimage (measurable_pi_iff.mpr fun i => ?_)
    refine Fin.cases ?_ ?_ i
    · exact measurable_const
    · intro j; exact measurable_pi_apply j
  · ext ω
    simp only [Set.mem_preimage]
    exact iff_of_eq (congrArg (· ∈ A) (congrFun hcomp ω).symm)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma shift_prependPath (x : α) (ω : ℕ → α) :
    shift α (prependPath x ω) = ω := by
  ext m
  simp [prependPath, shift_apply]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma prependPath_shift_of_zero {x : α} {ω : ℕ → α} (h0 : ω 0 = x) :
    prependPath x (shift α ω) = ω := by
  ext m
  cases m with
  | zero => exact h0.symm
  | succ m => simp [prependPath, shift_apply]

omit [MeasurableSingletonClass α] in
private lemma shiftedOptStopAux_le (κ : Kernel α α) (f : ℕ → α → ℝ) (N : ℕ) :
    ∀ k n ω, shiftedOptStopAux κ f N k n ω ≤ (k : WithTop ℕ)
  | 0, _, _ => le_rfl
  | k + 1, n, ω => by
    simp only [shiftedOptStopAux]
    split_ifs
    · exact bot_le
    · have ih := shiftedOptStopAux_le κ f N k (n + 1) (shift α ω)
      have h1 : (1 : WithTop ℕ) + shiftedOptStopAux κ f N k (n + 1) (shift α ω) ≤
          (1 : WithTop ℕ) + (k : WithTop ℕ) := add_le_add_right ih 1
      simpa [add_comm] using h1

omit [MeasurableSingletonClass α] in
private lemma isStoppingTime_shiftedOptStopAux (κ : Kernel α α) [IsMarkovKernel κ]
    (f : ℕ → α → ℝ) (hf : ∀ m, Measurable (f m)) (N : ℕ) :
    ∀ k n, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α))
      (shiftedOptStopAux κ f N k n)
  | 0, _ => isStoppingTime_const _ 0
  | k + 1, n => by
    intro m
    have hreg : MeasurableSet (stoppingRegion κ f N n) :=
      measurableSet_le
        (measurable_meanOperator_of_measurable κ (bellmanValue κ f N)
          (measurable_bellmanValue κ f hf N) n)
        (hf n)
    have heval0 : Measurable[(Filtration.piLE (X := fun _ : ℕ => α)) 0]
        (fun ω : ℕ → α => ω 0) :=
      fun _ hs => Filtration.adapted_piLE (X := fun _ : ℕ => α) 0 hs
    have h0 : MeasurableSet[(Filtration.piLE (X := fun _ : ℕ => α)) m]
        {ω : ℕ → α | ω 0 ∈ stoppingRegion κ f N n} :=
      (Filtration.piLE (X := fun _ : ℕ => α)).mono (Nat.zero_le m) _ (hreg.preimage heval0)
    cases m with
    | zero =>
      have heq : {ω : ℕ → α | shiftedOptStopAux κ f N (k + 1) n ω ≤ (0 : ℕ)} =
          {ω : ℕ → α | ω 0 ∈ stoppingRegion κ f N n} := by
        ext ω
        change shiftedOptStopAux κ f N (k + 1) n ω ≤ (0 : WithTop ℕ) ↔
          ω 0 ∈ stoppingRegion κ f N n
        simp only [shiftedOptStopAux]
        split_ifs with h
        · simp [h]
        · simp only [h, iff_false, not_le]
          cases shiftedOptStopAux κ f N k (n + 1) (shift α ω) with
          | top => simp
          | coe t =>
            change ((0 : ℕ) : WithTop ℕ) < ((1 + t : ℕ) : WithTop ℕ)
            exact Nat.cast_lt.mpr (by omega)
      exact heq ▸ h0
    | succ m =>
      have ih := isStoppingTime_shiftedOptStopAux κ f hf N k (n + 1) m
      have hshift : MeasurableSet[(Filtration.piLE (X := fun _ : ℕ => α)) (m + 1)]
          (shift α ⁻¹' {ω : ℕ → α | shiftedOptStopAux κ f N k (n + 1) ω ≤ (m : ℕ)}) := by
        refine (Filtration.piLE_eq_comap_prefix (α := α) (m + 1)).symm ▸ ?_
        rw [Filtration.piLE_eq_comap_prefix (α := α) m] at ih
        rcases ih with ⟨A, hA, hAeq⟩
        have hcomp : (fun ω (i : Fin (m + 1)) => shift α ω i.1) =
            (fun (w : Fin (m + 2) → α) (i : Fin (m + 1)) => w i.succ) ∘
              (fun ω (i : Fin (m + 2)) => ω i.1) := by
          ext ω i
          simp [shift_apply]
        refine ⟨(fun (w : Fin (m + 2) → α) (i : Fin (m + 1)) => w i.succ) ⁻¹' A,
          hA.preimage (measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ), ?_⟩
        ext ω
        have hmem : shift α ω ∈ {ω' | shiftedOptStopAux κ f N k (n + 1) ω' ≤ (m : ℕ)} ↔
            (fun i : Fin (m + 1) => shift α ω i.1) ∈ A :=
          Set.ext_iff.mp hAeq.symm (shift α ω)
        simp only [Set.mem_preimage, hmem]
        exact iff_of_eq (congrArg (· ∈ A) (congrFun hcomp ω))
      have heq : {ω : ℕ → α | shiftedOptStopAux κ f N (k + 1) n ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} =
          {ω : ℕ → α | ω 0 ∈ stoppingRegion κ f N n} ∪
            (shift α ⁻¹' {ω : ℕ → α | shiftedOptStopAux κ f N k (n + 1) ω ≤ (m : ℕ)}) := by
        ext ω
        change shiftedOptStopAux κ f N (k + 1) n ω ≤ ((m + 1 : ℕ) : WithTop ℕ) ↔
          ω 0 ∈ stoppingRegion κ f N n ∨
            shiftedOptStopAux κ f N k (n + 1) (shift α ω) ≤ (m : ℕ)
        simp only [shiftedOptStopAux]
        split_ifs with h
        · simp [h]
        · simp only [h, false_or]
          cases shiftedOptStopAux κ f N k (n + 1) (shift α ω) with
          | top => simp
          | coe t =>
            change ((1 + t : ℕ) : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ) ↔
              (t : WithTop ℕ) ≤ (m : WithTop ℕ)
            simp only [Nat.cast_le]
            omega
      exact heq ▸ (h0.union hshift)

omit [MeasurableSingletonClass α] in
/-- The first-hitting stopping time `shiftedOptimalStoppingTime κ f N n` is admissible in
`𝒮_0^{N - n}`. -/
lemma shiftedOptimalStoppingTime_mem_admissible (κ : Kernel α α) [IsMarkovKernel κ]
    (f : ℕ → α → ℝ) (hf : ∀ m, Measurable (f m)) (N n : ℕ) :
    shiftedOptimalStoppingTime κ f N n ∈ admissibleStoppingTimes 0 (N - n) :=
  ⟨⟨isStoppingTime_shiftedOptStopAux κ f hf N (N - n) n,
    shiftedOptStopAux_le κ f N (N - n) n⟩, fun _ => bot_le⟩

omit [MeasurableSingletonClass α] in
private lemma measurable_shiftedStoppedReward
    (f : ℕ → α → ℝ) (hf : ∀ m, Measurable (f m))
    (n M : ℕ) {σ : (ℕ → α) → WithTop ℕ} (hσ : σ ∈ admissibleStoppingTimes 0 M) :
    Measurable (shiftedStoppedReward f n M σ) := by
  intro (B : Set ℝ) (hB : MeasurableSet B)
  have huntop : Measurable fun ω => (σ ω).untopD M :=
    (measurable_of_countable (fun x : WithTop ℕ => x.untopD M)).comp hσ.1.1.measurable'
  have hunion : shiftedStoppedReward f n M σ ⁻¹' B =
      ⋃ t ∈ Finset.range (M + 1),
        ({ω : ℕ → α | (σ ω).untopD M = t} ∩ {ω : ℕ → α | f (n + t) (ω t) ∈ B}) := by
    ext ω
    simp only [Set.mem_preimage, shiftedStoppedReward, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hmem
      have hle : (σ ω).untopD M ≤ M := by
        have htop := hσ.1.2 ω
        cases h : σ ω with
        | top => simp [h] at htop
        | coe t =>
          rw [h] at htop
          exact Nat.cast_le.mp htop
      exact ⟨(σ ω).untopD M, Nat.lt_succ_of_le hle, rfl, hmem⟩
    · rintro ⟨t, _, ht, hmem⟩
      simpa [ht] using hmem
  rw [hunion]
  refine Finset.measurableSet_biUnion _ fun t _ => ?_
  exact (huntop (measurableSet_singleton t)).inter
    (((hf (n + t)).comp (measurable_pi_apply t)) hB)

omit [MeasurableSingletonClass α] in
private lemma integrable_shiftedStoppedReward
    (f : ℕ → α → ℝ) (hf : ∀ m, Measurable (f m)) {C : ℝ}
    (hfC : ∀ m x, ‖f m x‖ ≤ C) (μ : Measure (ℕ → α)) [IsFiniteMeasure μ]
    (n M : ℕ) {σ : (ℕ → α) → WithTop ℕ} (hσ : σ ∈ admissibleStoppingTimes 0 M) :
    Integrable (shiftedStoppedReward f n M σ) μ :=
  Integrable.of_bound (measurable_shiftedStoppedReward f hf n M hσ).aestronglyMeasurable C
    (ae_of_all _ fun _ => hfC _ _)

omit [MeasurableSingletonClass α] in
private lemma integral_markovChainLaw_eq_lintegral_comp (κ : Kernel α α) [IsMarkovKernel κ]
    (ν : Measure α) [IsFiniteMeasure ν] {g : (ℕ → α) → ℝ}
    (hg : Integrable g (markovChainLaw ν κ)) :
    ∫ ω', g ω' ∂(markovChainLaw ν κ) =
      ∫ y, ∫ ω', g ω' ∂(markovChainLaw (Measure.dirac y) κ) ∂ν := by
  have haes : AEStronglyMeasurable g (ν ⊗ₘ κ.markovChainKernel).snd := by
    simpa [Measure.snd_compProd, Measure.markovChainLaw_eq_comp] using hg.1
  have hprod : Integrable (fun p : α × (ℕ → α) => g p.2) (ν ⊗ₘ κ.markovChainKernel) := by
    rw [Measure.integrable_compProd_snd_iff (by simpa [Measure.markovChainLaw_eq_comp] using hg.1)]
    simpa [Measure.markovChainLaw_eq_comp] using hg
  rw [Measure.markovChainLaw_eq_comp, ← Measure.snd_compProd,
    Measure.snd, integral_map measurable_snd.aemeasurable haes,
    Measure.integral_compProd hprod]
  refine integral_congr_ae (ae_of_all ν fun y => ?_)
  dsimp only
  rw [Kernel.markovChainKernel_apply]

private lemma expected_shiftedStoppedReward_le_aux (κ : Kernel α α) [IsMarkovKernel κ]
    (f : ℕ → α → ℝ) (hf : ∀ m, Measurable (f m)) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ m x, ‖f m x‖ ≤ C) :
    ∀ (k n : ℕ) (x : α) {σ : (ℕ → α) → WithTop ℕ},
      σ ∈ admissibleStoppingTimes 0 k →
      ∫ ω, shiftedStoppedReward f n k σ ω ∂(markovChainLaw (Measure.dirac x) κ) ≤
        bellmanAux κ f k n x
  | 0, n, x, σ, hσ => by
    have hzero : ∀ ω, σ ω = (0 : WithTop ℕ) := fun ω =>
      le_antisymm (hσ.1.2 ω) (hσ.2 ω)
    have hae : (fun ω : ℕ → α => shiftedStoppedReward f n 0 σ ω)
        =ᵐ[markovChainLaw (Measure.dirac x) κ] fun _ => f n x := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
      simp [shiftedStoppedReward, hzero ω, hω]
    rw [integral_congr_ae hae, integral_const]
    simp [bellmanAux]
  | k + 1, n, x, σ, hσ => by
    by_cases h0 : σ (fun _ => x) = (0 : WithTop ℕ)
    · have hae : (fun ω : ℕ → α => shiftedStoppedReward f n (k + 1) σ ω)
          =ᵐ[markovChainLaw (Measure.dirac x) κ] fun _ => f n x := by
        have hmeas0 : MeasurableSet[(Filtration.piLE (X := fun _ : ℕ => α)) 0]
            {ω : ℕ → α | σ ω ≤ (0 : ℕ)} := hσ.1.1 0
        rw [Filtration.piLE_eq_comap_prefix 0] at hmeas0
        rcases hmeas0 with ⟨A, _, hAeq⟩
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
        have hpre_eq : (fun i : Fin 1 => ω i.1) = (fun _ : Fin 1 => x) := by
          ext i; simp [hω]
        have hmem : ω ∈ {ω' | σ ω' ≤ (0 : ℕ)} := by
          rw [← hAeq, Set.mem_preimage, hpre_eq]
          have hmemx : (fun _ : ℕ => x) ∈ {ω' | σ ω' ≤ (0 : ℕ)} := by simp [h0]
          rw [← hAeq] at hmemx
          exact hmemx
        have hσω : σ ω = (0 : WithTop ℕ) := le_antisymm hmem (hσ.2 ω)
        simp [shiftedStoppedReward, hσω, hω]
      rw [integral_congr_ae hae, integral_const]
      simp only [probReal_univ, one_smul, bellmanAux]
      exact le_max_left _ _
    · let σ' : (ℕ → α) → WithTop ℕ := fun ω' =>
        (((σ (prependPath x ω')).untopD (k + 1) - 1 : ℕ) : WithTop ℕ)
      have hpos : ∀ ω', (1 : WithTop ℕ) ≤ σ (prependPath x ω') := by
        intro ω'
        have hmeas0 : MeasurableSet[(Filtration.piLE (X := fun _ : ℕ => α)) 0]
            {ω : ℕ → α | σ ω ≤ (0 : ℕ)} := hσ.1.1 0
        rw [Filtration.piLE_eq_comap_prefix 0] at hmeas0
        rcases hmeas0 with ⟨A, _, hAeq⟩
        have hnotmem : prependPath x ω' ∉ {ω | σ ω ≤ (0 : ℕ)} := by
          intro hmem
          rw [← hAeq, Set.mem_preimage] at hmem
          have hpre_eq : (fun i : Fin 1 => prependPath x ω' i.1) = (fun _ : Fin 1 => x) := by
            ext i; simp [prependPath]
          rw [hpre_eq] at hmem
          have hmemx : (fun _ : ℕ => x) ∈ {ω | σ ω ≤ (0 : ℕ)} := by
            rw [← hAeq]; exact hmem
          exact h0 (le_antisymm hmemx (hσ.2 _))
        simp only [Nat.cast_zero, Set.mem_ofPred_eq, not_le] at hnotmem
        cases h : σ (prependPath x ω') with
        | top => simp
        | coe t =>
          rw [h] at hnotmem
          have ht1 : 1 ≤ t := by
            have : 0 < t := WithTop.coe_lt_coe.mp hnotmem
            omega
          exact WithTop.coe_le_coe.mpr ht1
      have hσ'_mem : σ' ∈ admissibleStoppingTimes 0 k := by
        refine ⟨⟨fun m => ?_, fun ω' => ?_⟩, fun _ => bot_le⟩
        · have heq : {ω' : ℕ → α | σ' ω' ≤ (m : WithTop ℕ)} =
              (prependPath x) ⁻¹' {ω : ℕ → α | σ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} := by
            ext ω'
            simp only [σ', Set.mem_ofPred_eq, Set.mem_preimage]
            have hle := hσ.1.2 (prependPath x ω')
            have hge := hpos ω'
            cases h : σ (prependPath x ω') with
            | top => simp [h] at hle
            | coe t =>
              rw [h] at hle hge
              have hle' : t ≤ k + 1 := Nat.cast_le.mp hle
              have hge' : 1 ≤ t := Nat.cast_le.mp hge
              change ((t - 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) ↔
                (t : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ)
              simp only [Nat.cast_le]
              omega
          exact heq ▸ (measurable_prependPath x m) (hσ.1.1 (m + 1))
        · simp only [σ']
          have hle := hσ.1.2 (prependPath x ω')
          cases h : σ (prependPath x ω') with
          | top => simp [h] at hle
          | coe t =>
            rw [h] at hle
            have hle' : t ≤ k + 1 := Nat.cast_le.mp hle
            change ((t - 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)
            exact Nat.cast_le.mpr (by omega)
      have hae : (fun ω : ℕ → α => shiftedStoppedReward f n (k + 1) σ ω)
          =ᵐ[markovChainLaw (Measure.dirac x) κ]
          fun ω => shiftedStoppedReward f (n + 1) k σ' (shift α ω) := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
        have hprep : prependPath x (shift α ω) = ω := prependPath_shift_of_zero hω
        have hge := hpos (shift α ω)
        rw [hprep] at hge
        have hle := hσ.1.2 ω
        cases h : σ ω with
        | top => simp [h] at hle
        | coe t =>
          rw [h] at hge hle
          have hge' : 1 ≤ t := Nat.cast_le.mp hge
          have hσ'val : (σ' (shift α ω)).untopD k = t - 1 := by
            simp only [σ', hprep, h]
            rfl
          have hidx1 : n + t = (n + 1) + (t - 1) := by omega
          have hidx2 : ω t = shift α ω (t - 1) := by
            simp only [shift_apply]
            congr 1
            omega
          simp only [shiftedStoppedReward, h]
          change f (n + t) (ω t) = f (n + 1 + (σ' (shift α ω)).untopD k)
            (shift α ω ((σ' (shift α ω)).untopD k))
          rw [hσ'val, hidx1, hidx2]
      have hint_shift :
          ∫ ω, shiftedStoppedReward f (n + 1) k σ' (shift α ω)
            ∂(markovChainLaw (Measure.dirac x) κ) =
          ∫ y, ∫ ω', shiftedStoppedReward f (n + 1) k σ' ω'
            ∂(markovChainLaw (Measure.dirac y) κ) ∂(κ x) := by
        have hmap := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1
        simp only [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable _)] at hmap
        have hmeas_int := integrable_shiftedStoppedReward f hf hfC
          (markovChainLaw (κ x) κ) (n + 1) k hσ'_mem
        have hshift_meas : Measurable (shift α) := by
          simpa [Function.iterate_one] using measurable_shift_iterate (α := α) 1
        rw [← integral_map hshift_meas.aemeasurable (hmap ▸ hmeas_int.1), hmap]
        exact integral_markovChainLaw_eq_lintegral_comp κ (κ x) hmeas_int
      rw [integral_congr_ae hae, hint_shift]
      calc ∫ y, ∫ ω', shiftedStoppedReward f (n + 1) k σ' ω'
            ∂(markovChainLaw (Measure.dirac y) κ) ∂(κ x)
          ≤ ∫ y, bellmanAux κ f k (n + 1) y ∂(κ x) := by
            have hmeas_lhs : Measurable fun y =>
                ∫ ω', shiftedStoppedReward f (n + 1) k σ' ω'
                  ∂(markovChainLaw (Measure.dirac y) κ) := by
              have h_eq : (fun y => ∫ ω', shiftedStoppedReward f (n + 1) k σ' ω'
                    ∂(markovChainLaw (Measure.dirac y) κ)) =
                  fun y => ∫ ω', shiftedStoppedReward f (n + 1) k σ' ω'
                    ∂(κ.markovChainKernel y) := by
                ext y
                rw [Kernel.markovChainKernel_apply]
              rw [h_eq]
              have h2 : StronglyMeasurable
                  (Function.uncurry fun (_ : α) (ω' : ℕ → α) =>
                    shiftedStoppedReward f (n + 1) k σ' ω') :=
                ((measurable_shiftedStoppedReward f hf (n + 1) k (σ := σ') hσ'_mem).comp
                  measurable_snd).stronglyMeasurable
              exact (StronglyMeasurable.integral_kernel_prod_right
                (κ := κ.markovChainKernel) h2).measurable
            refine integral_mono_ae
              (Integrable.of_bound hmeas_lhs.aestronglyMeasurable C (ae_of_all (κ x) fun y => ?_))
              (Integrable.of_bound
                (measurable_bellmanAux κ f hf k (n + 1)).aestronglyMeasurable C
                (ae_of_all (κ x) fun y => norm_bellmanAux_le κ f hC hfC k (n + 1) y))
              (ae_of_all (κ x) fun y =>
                expected_shiftedStoppedReward_le_aux κ f hf hC hfC k (n + 1) y hσ'_mem)
            calc ‖∫ ω', shiftedStoppedReward f (n + 1) k σ' ω'
                  ∂(markovChainLaw (Measure.dirac y) κ)‖
                ≤ ∫ ω', ‖shiftedStoppedReward f (n + 1) k σ' ω'‖
                    ∂(markovChainLaw (Measure.dirac y) κ) :=
                  norm_integral_le_integral_norm (μ := markovChainLaw (Measure.dirac y) κ) _
              _ ≤ ∫ _, C ∂(markovChainLaw (Measure.dirac y) κ) := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                    (integrable_const C) (ae_of_all _ fun ω' => hfC _ _)
              _ = C := by simp
        _ ≤ bellmanAux κ f (k + 1) n x := by
            simp only [bellmanAux, meanOperator]
            exact le_max_right _ _

private lemma expected_shiftedOptStopAux_eq (κ : Kernel α α) [IsMarkovKernel κ]
    (f : ℕ → α → ℝ) (hf : ∀ m, Measurable (f m)) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ m x, ‖f m x‖ ≤ C) (N : ℕ) :
    ∀ (k n : ℕ) (x : α), n + k = N →
      ∫ ω, shiftedStoppedReward f n k (shiftedOptStopAux κ f N k n) ω
        ∂(markovChainLaw (Measure.dirac x) κ) = bellmanAux κ f k n x
  | 0, n, x, _ => by
    have hae : (fun ω : ℕ → α => shiftedStoppedReward f n 0 (shiftedOptStopAux κ f N 0 n) ω)
        =ᵐ[markovChainLaw (Measure.dirac x) κ] fun _ => f n x := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
      simp [shiftedStoppedReward, shiftedOptStopAux, hω]
    rw [integral_congr_ae hae, integral_const]
    simp [bellmanAux]
  | k + 1, n, x, hnk => by
    by_cases hx : x ∈ stoppingRegion κ f N n
    · have hae : (fun ω : ℕ → α => shiftedStoppedReward f n (k + 1)
          (shiftedOptStopAux κ f N (k + 1) n) ω)
          =ᵐ[markovChainLaw (Measure.dirac x) κ] fun _ => f n x := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
        simp [shiftedStoppedReward, shiftedOptStopAux, hω, hx]
      rw [integral_congr_ae hae, integral_const]
      simp only [probReal_univ, one_smul, bellmanAux]
      have hsub : N - (n + 1) = k := by omega
      have hx' : meanOperator κ (fun m y => bellmanAux κ f k m y) n x ≤ f n x := by
        have hx0 : meanOperator κ (bellmanValue κ f N) n x ≤ f n x := hx
        unfold meanOperator at hx0 ⊢
        simp_rw [bellmanValue, hsub] at hx0
        exact hx0
      exact (max_eq_left hx').symm
    · have hae : (fun ω : ℕ → α => shiftedStoppedReward f n (k + 1)
          (shiftedOptStopAux κ f N (k + 1) n) ω)
          =ᵐ[markovChainLaw (Measure.dirac x) κ]
          fun ω => shiftedStoppedReward f (n + 1) k (shiftedOptStopAux κ f N k (n + 1))
            (shift α ω) := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
        have hle := shiftedOptStopAux_le κ f N k (n + 1) (shift α ω)
        simp only [shiftedStoppedReward, shiftedOptStopAux, hω, hx, ↓reduceIte]
        cases h : shiftedOptStopAux κ f N k (n + 1) (shift α ω) with
        | top => simp [h] at hle
        | coe t =>
          change f (n + (1 + t)) (ω (1 + t)) = f (n + 1 + t) (shift α ω t)
          simp only [shift_apply]
          congr 1
          · omega
          · congr 1
            omega
      have hsub : N - (n + 1) = k := by omega
      have hmem : shiftedOptStopAux κ f N k (n + 1) ∈ admissibleStoppingTimes 0 k :=
        ⟨⟨isStoppingTime_shiftedOptStopAux κ f hf N k (n + 1),
          shiftedOptStopAux_le κ f N k (n + 1)⟩, fun _ => bot_le⟩
      have hint_shift :
          ∫ ω, shiftedStoppedReward f (n + 1) k (shiftedOptStopAux κ f N k (n + 1)) (shift α ω)
            ∂(markovChainLaw (Measure.dirac x) κ) =
          ∫ y, ∫ ω', shiftedStoppedReward f (n + 1) k (shiftedOptStopAux κ f N k (n + 1)) ω'
            ∂(markovChainLaw (Measure.dirac y) κ) ∂(κ x) := by
        have hmap := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1
        simp only [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable _)] at hmap
        have hmeas_int := integrable_shiftedStoppedReward f hf hfC
          (markovChainLaw (κ x) κ) (n + 1) k hmem
        have hshift_meas : Measurable (shift α) := by
          simpa [Function.iterate_one] using measurable_shift_iterate (α := α) 1
        rw [← integral_map hshift_meas.aemeasurable (hmap ▸ hmeas_int.1), hmap]
        exact integral_markovChainLaw_eq_lintegral_comp κ (κ x) hmeas_int
      rw [integral_congr_ae hae, hint_shift]
      simp_rw [expected_shiftedOptStopAux_eq κ f hf hC hfC N k (n + 1) _ (by omega)]
      simp only [bellmanAux, meanOperator]
      have hx' : f n x < meanOperator κ (fun m y => bellmanAux κ f k m y) n x := by
        have hnot : ¬ (meanOperator κ (bellmanValue κ f N) n x ≤ f n x) := hx
        rw [not_le] at hnot
        unfold meanOperator at hnot ⊢
        simp_rw [bellmanValue, hsub] at hnot
        exact hnot
      exact (max_eq_right hx'.le).symm

/-- **Bellman Dynamic Programming Theorem** (`KSzGSJR_Matrix28iv2026arxiv.tex`, Section 2.1):
For a homogeneous Markov chain with transition kernel `κ` and bounded measurable rewards `f`:
1. The optimal stopping value function `v(n, x)` equals the backward dynamic programming solution
   `bellmanValue κ f N n x` for every `n ≤ N` and `x : α`.
2. It satisfies the Bellman recursion `v(N, x) = f(N, x)` and
   `v(n, x) = max (f n x) ((T v)(n, x))` for `n < N`.
3. The first-hitting stopping time `shiftedOptimalStoppingTime κ f N n` into the stopping regions
   `A_m = {y | (T v)(m, y) ≤ f(m, y)}` achieves the supremum `v(n, x)`. -/
theorem bellman_optimal_stopping (κ : Kernel α α) [IsMarkovKernel κ]
    (f : ℕ → α → ℝ) (hf : ∀ m, Measurable (f m)) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ m x, ‖f m x‖ ≤ C) (N : ℕ) :
    (∀ n ≤ N, ∀ x : α, optimalStoppingValue κ f N n x = bellmanValue κ f N n x) ∧
    (∀ x : α, optimalStoppingValue κ f N N x = f N x) ∧
    (∀ n < N, ∀ x : α, optimalStoppingValue κ f N n x =
      maxOperator κ f (optimalStoppingValue κ f N) n x) ∧
    (∀ n ≤ N, ∀ x : α,
      shiftedOptimalStoppingTime κ f N n ∈ admissibleStoppingTimes 0 (N - n) ∧
      ∫ ω, shiftedStoppedReward f n (N - n) (shiftedOptimalStoppingTime κ f N n) ω
        ∂(markovChainLaw (Measure.dirac x) κ) = optimalStoppingValue κ f N n x) := by
  have hval : ∀ n ≤ N, ∀ x : α, optimalStoppingValue κ f N n x = bellmanValue κ f N n x := by
    intro n hn x
    apply le_antisymm
    · refine csSup_le ?_ ?_
      · exact ⟨_, ⟨shiftedOptimalStoppingTime κ f N n,
          shiftedOptimalStoppingTime_mem_admissible κ f hf N n, rfl⟩⟩
      · rintro _ ⟨σ, hσ, rfl⟩
        exact expected_shiftedStoppedReward_le_aux κ f hf hC hfC (N - n) n x hσ
    · refine le_csSup ?_ ?_
      · refine ⟨bellmanValue κ f N n x, ?_⟩
        rintro _ ⟨σ, hσ, rfl⟩
        exact expected_shiftedStoppedReward_le_aux κ f hf hC hfC (N - n) n x hσ
      · refine ⟨shiftedOptimalStoppingTime κ f N n,
          shiftedOptimalStoppingTime_mem_admissible κ f hf N n, ?_⟩
        exact expected_shiftedOptStopAux_eq κ f hf hC hfC N (N - n) n x (by omega)
  refine ⟨hval, ?_, ?_, ?_⟩
  · intro x
    rw [hval N le_rfl x, bellmanValue_self]
  · intro n hn x
    have hint_eq : meanOperator κ (bellmanValue κ f N) n x =
        meanOperator κ (optimalStoppingValue κ f N) n x :=
      integral_congr_ae (ae_of_all (κ x) fun y => (hval (n + 1) hn y).symm)
    rw [hval n hn.le x, bellmanValue_eq_maxOperator κ f hn x, maxOperator, maxOperator, hint_eq]
  · intro n hn x
    refine ⟨shiftedOptimalStoppingTime_mem_admissible κ f hf N n, ?_⟩
    rw [hval n hn x]
    exact expected_shiftedOptStopAux_eq κ f hf hC hfC N (N - n) n x (by omega)

end BellmanProperties

section ErrataCounterexample

/-- **Counterexample to the summation formula in Eq. (1)** (`\label{MEKSzOSV}`,
`KSzGSJR_Matrix28iv2026arxiv.tex:202`):
On a one-point state space `Unit` with constant unit reward `f ≡ 1` and horizon `N = 1`, the two
deterministic stopping times `τ₀ ≡ 0` and `τ₁ ≡ 1` belong to `𝒮_0^1`. Each has expected reward `1`,
so summing over stopping times yields `2 > 1 = optimalStoppingValue`. -/
theorem sum_vs_sup_value_counterexample :
    let τ₀ : (ℕ → Unit) → WithTop ℕ := fun _ => (0 : WithTop ℕ)
    let τ₁ : (ℕ → Unit) → WithTop ℕ := fun _ => (1 : WithTop ℕ)
    let f : ℕ → Unit → ℝ := fun _ _ => 1
    let κ : Kernel Unit Unit := Kernel.id
    τ₀ ∈ admissibleStoppingTimes 0 1 ∧
    τ₁ ∈ admissibleStoppingTimes 0 1 ∧
    τ₀ ≠ τ₁ ∧
    (∫ ω, shiftedStoppedReward f 0 1 τ₀ ω
        ∂(markovChainLaw (Measure.dirac (() : Unit)) κ)) +
      (∫ ω, shiftedStoppedReward f 0 1 τ₁ ω
        ∂(markovChainLaw (Measure.dirac (() : Unit)) κ)) = 2 ∧
    optimalStoppingValue κ f 1 0 (() : Unit) = 1 := by
  intro τ₀ τ₁ f κ
  have hτ₀ : τ₀ ∈ admissibleStoppingTimes 0 1 :=
    ⟨⟨isStoppingTime_const _ 0, fun _ => by norm_cast⟩, fun _ => le_rfl⟩
  have hτ₁ : τ₁ ∈ admissibleStoppingTimes 0 1 :=
    ⟨⟨isStoppingTime_const _ 1, fun _ => le_rfl⟩, fun _ => by norm_cast⟩
  have hne : τ₀ ≠ τ₁ := by
    intro heq
    have h01 : (0 : WithTop ℕ) = (1 : WithTop ℕ) := congrFun heq (fun _ => ())
    norm_cast at h01
  have hint₀ : ∫ ω, shiftedStoppedReward f 0 1 τ₀ ω
      ∂(markovChainLaw (Measure.dirac (() : Unit)) κ) = 1 := by
    simp [shiftedStoppedReward, f, τ₀]
  have hint₁ : ∫ ω, shiftedStoppedReward f 0 1 τ₁ ω
      ∂(markovChainLaw (Measure.dirac (() : Unit)) κ) = 1 := by
    simp [shiftedStoppedReward, f, τ₁]
  have hval := (bellman_optimal_stopping κ f (fun _ => measurable_const) zero_le_one
    (fun _ _ => by simp [f]) 1).1 0 (Nat.zero_le 1) (() : Unit)
  refine ⟨hτ₀, hτ₁, hne, ?_, ?_⟩
  · linarith
  · rw [hval]
    simp [bellmanValue, bellmanAux, meanOperator, f]

end ErrataCounterexample

end Papers.arxiv_2604_25696
