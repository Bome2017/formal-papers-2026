module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Sharayu Moharir, Neeraja
   Sahasrabudhe, "Opinion Dynamics with Memory Loss and Communication Delays", arXiv:2608.10491,
   https://arxiv.org/abs/2608.10491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10491.Defs
public import Papers.arxiv_2608_10491.CompanionSpectral
public import Papers.arxiv_2608_10491.StochasticProcess
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Concatenated Finite-Order Markov Chain, Ergodicity, and Ergodic Sums

Finite-state concatenated Markov chain analysis, primitivity, irreducibility, aperiodicity,
unique stationary distribution, marginal recovery of the non-homogeneous fixed point, and Cesàro
convergence of ergodic sum expectations for the opinion dynamics model (`arXiv:2608.10491`),
proved under standard Lean axioms.

## Main declarations

* `WindowState`, `windowOf`, `shiftWindow`, `IsShiftCompatible`.
* `windowStepWeight`, `windowStepProb`, `concatTransitionMatrix`,
  `concatTransitionMatrix_mem_rowStochastic`.
* `windowDist`, `stepProb_eq_windowStepProb`, `windowDist_succ`, `windowDist_add`,
  `opinionBelief_eq_sum_windowDist`.
* `concatTransitionMatrix_pow_pos`, `concatTransitionMatrix_isPrimitive`,
  `concatTransitionMatrix_isIrreducible`, `concatTransitionMatrix_matrixPeriod_eq_one`,
  `concatTransitionMatrix_isAperiodic`, `existsUnique_stationary_concatTransitionMatrix`,
  `tendsto_windowDist_stationary`, `stationary_marginal_eq_nonHomoFixedPt`,
  `tendsto_opinionBelief_eq_stationary_marginal`.
* `ergodicSum`, `integral_forcedErgodicSum_eq`, `integral_ergodicSum_eq`,
  `tendsto_forcedBelief`, `tendsto_opinionBelief`, `tendsto_integral_forcedErgodicSum`,
  `tendsto_integral_ergodicSum`.

## Source correspondence

Corresponds to `main.tex`.

## Formalization Notes

See `README.md#formalization-notes` regarding the `(L + 1)`-window dimension matching the
lag-$(L + 1)$ shift, strict interior feasibility for positive transition weights, and the
single-slot marginal identity for the stationary distribution.
-/

public section

open Filter MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Matrix BigOperators Topology

namespace Papers.arxiv_2608_10491

/-! ### 1. Window states, transition weights, and the concatenated Markov matrix -/

/-- State space of `d`-step binary opinion windows, indexed from slot `0` back to lag `d - 1`. -/
abbrev WindowState (N d : ℕ) := Fin d → (Fin N → Bool)

/-- Extract the `d`-step opinion window `(ω t, ω (t - 1), …, ω (t - (d - 1)))` at time `t`. -/
def windowOf {N : ℕ} (d : ℕ) (ω : ℕ → (Fin N → Bool)) (t : ℕ) : WindowState N d :=
  fun l ↦ ω (t - l.1)

theorem windowOf_def {N : ℕ} (d : ℕ) (ω : ℕ → (Fin N → Bool)) (t : ℕ) :
    windowOf d ω t = fun l ↦ ω (t - l.1) := by rfl

@[simp, grind =]
theorem windowOf_apply {N : ℕ} (d : ℕ) (ω : ℕ → (Fin N → Bool)) (t : ℕ) (l : Fin d) :
    windowOf d ω t l = ω (t - l.1) := by rfl

/-- Shift a window `w` by one step and insert a new opinion profile `v` at slot `0`. -/
def shiftWindow {N L : ℕ} (w : WindowState N (L + 1)) (v : Fin N → Bool) :
    WindowState N (L + 1) :=
  Fin.cases v (fun l ↦ w l.castSucc)

theorem shiftWindow_def {N L : ℕ} (w : WindowState N (L + 1)) (v : Fin N → Bool) :
    shiftWindow w v = Fin.cases v (fun l ↦ w l.castSucc) := by rfl

@[simp, grind =]
theorem shiftWindow_zero {N L : ℕ} (w : WindowState N (L + 1)) (v : Fin N → Bool) :
    shiftWindow w v 0 = v := by rfl

@[simp, grind =]
theorem shiftWindow_succ {N L : ℕ} (w : WindowState N (L + 1)) (v : Fin N → Bool) (l : Fin L) :
    shiftWindow w v l.succ = w l.castSucc := by rfl

/-- One-step shift compatibility between consecutive `(L + 1)`-step windows. -/
def IsShiftCompatible {N L : ℕ} (w w' : WindowState N (L + 1)) : Prop :=
  ∀ l : Fin L, w' l.succ = w l.castSucc

theorem isShiftCompatible_def {N L : ℕ} (w w' : WindowState N (L + 1)) :
    IsShiftCompatible w w' ↔ ∀ l : Fin L, w' l.succ = w l.castSucc := Iff.rfl

@[simp, grind =]
theorem isShiftCompatible_iff {N L : ℕ} (w w' : WindowState N (L + 1)) :
    IsShiftCompatible w w' ↔ ∀ l : Fin L, w' l.succ = w l.castSucc := Iff.rfl

/-- Shift compatibility holds if and only if `w'` equals `shiftWindow w (w' 0)`. -/
theorem isShiftCompatible_iff_eq_shiftWindow {N L : ℕ} (w w' : WindowState N (L + 1)) :
    IsShiftCompatible w w' ↔ w' = shiftWindow w (w' 0) :=
  ⟨fun h ↦ funext fun l ↦ Fin.cases rfl (fun m ↦ h m) l, fun h l ↦ by rw [h, shiftWindow_succ]⟩

/-- Consecutive trajectory windows at times `t` and `t + 1` are always shift-compatible. -/
theorem isShiftCompatible_windowOf_succ {N L : ℕ} (ω : ℕ → (Fin N → Bool)) (t : ℕ) :
    IsShiftCompatible (windowOf (L + 1) ω t) (windowOf (L + 1) ω (t + 1)) := fun l ↦ by
  ext i; simp [windowOf_apply, Nat.succ_sub_succ]

/-- Algebraic Bernoulli factor `(2 a - 1) p + (1 - a)` for binary outcome `a` and bias `p`. -/
def windowStepWeight (p : ℝ) (a : Bool) : ℝ :=
  (2 * (if a then (1 : ℝ) else 0) - 1) * p + (1 - (if a then (1 : ℝ) else 0))

theorem windowStepWeight_def (p : ℝ) (a : Bool) :
    windowStepWeight p a =
      (2 * (if a then (1 : ℝ) else 0) - 1) * p + (1 - (if a then (1 : ℝ) else 0)) := by rfl

@[simp, grind =]
theorem windowStepWeight_true (p : ℝ) : windowStepWeight p true = p := by
  rw [windowStepWeight_def]; norm_num

@[simp, grind =]
theorem windowStepWeight_false (p : ℝ) : windowStepWeight p false = 1 - p := by
  rw [windowStepWeight_def]; simp; ring

/-- Equivalence between `windowStepWeight p a` and `if a then p else 1 - p`. -/
theorem windowStepWeight_eq_ite (p : ℝ) (a : Bool) :
    windowStepWeight p a = if a then p else 1 - p := by cases a <;> simp

/-- Nonnegativity of `windowStepWeight p a` for `p ∈ [0, 1]`. -/
theorem windowStepWeight_nonneg {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (a : Bool) :
    0 ≤ windowStepWeight p a := by
  cases a
  · rw [windowStepWeight_false]; linarith
  · rw [windowStepWeight_true]; exact hp.1

/-- Strict positivity of `windowStepWeight p a` for `p ∈ (0, 1)`. -/
theorem windowStepWeight_pos {p : ℝ} (hp : 0 < p ∧ p < 1) (a : Bool) :
    0 < windowStepWeight p a := by
  cases a
  · rw [windowStepWeight_false]; linarith
  · rw [windowStepWeight_true]; exact hp.1

/-- Post-activation conditional probability that agent `i` expresses opinion `true` at the next
step given `(L + 1)`-step window `w`. -/
def windowStepProb {N : ℕ} (S : MemorySchedule N) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (c₁ c₂ : Fin N → ℝ) (w : WindowState N (memoryDepth S + 1)) (i : Fin N) : ℝ :=
  ∑ j : Fin N, S_mat i j *
    (c₁ i + c₂ i * ∑ m : Fin (memoryDepth S),
      indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0))

theorem windowStepProb_def {N : ℕ} (S : MemorySchedule N) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (c₁ c₂ : Fin N → ℝ) (w : WindowState N (memoryDepth S + 1)) (i : Fin N) :
    windowStepProb S S_mat c₁ c₂ w i =
      ∑ j : Fin N, S_mat i j *
        (c₁ i + c₂ i * ∑ m : Fin (memoryDepth S),
          indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0)) := by rfl

private lemma sum_indicator_window_eq_card {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (w : WindowState N (memoryDepth S + 1)) (i j : Fin N) :
    ∃ K : ℕ, K ≤ S.memorySize ∧
      ∑ m : Fin (memoryDepth S),
        indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0) = (K : ℝ) := by
  let s := Finset.univ.filter fun m : Fin (memoryDepth S) ↦
    m.1 + 1 ∈ delayOffsets S j i ∧ w m.succ j = true
  have hsum : ∑ m : Fin (memoryDepth S),
      indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0) = (s.card : ℝ) := by
    have hterm : ∀ m : Fin (memoryDepth S),
        indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0) =
          if m.1 + 1 ∈ delayOffsets S j i ∧ w m.succ j = true then (1 : ℝ) else 0 := fun m ↦ by
      rw [indicatorMatrix_apply]
      by_cases hm : m.1 + 1 ∈ delayOffsets S j i <;> cases hw : w m.succ j <;> simp [hm]
    simp_rw [hterm]; simp [s, Finset.sum_boole]
  have hle_real : (s.card : ℝ) ≤ (S.memorySize : ℝ) := by
    rw [← hsum, ← hS.sum_indicatorMatrix_fin i j]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    cases hw : w m.succ j
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; exact indicatorMatrix_nonneg _ _ _ _
    · simp
  exact ⟨s.card, Nat.cast_le.mp hle_real, hsum⟩

/-- Under non-homogeneous feasibility and row-stochastic `S_mat`, `windowStepProb` lies in
`[0, 1]`. -/
theorem windowStepProb_mem_Icc {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)
    (w : WindowState N (memoryDepth S + 1)) (i : Fin N) :
    0 ≤ windowStepProb S S_mat c₁ c₂ w i ∧ windowStepProb S S_mat c₁ c₂ w i ≤ 1 := by
  rw [windowStepProb_def]
  have hnn := (Matrix.mem_rowStochastic_iff_sum.mp hsto).1
  have hrow := (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i
  have hterm : ∀ j : Fin N,
      0 ≤ c₁ i + c₂ i * ∑ m : Fin (memoryDepth S),
            indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0) ∧
        c₁ i + c₂ i * ∑ m : Fin (memoryDepth S),
            indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0) ≤ 1 := fun j ↦ by
    obtain ⟨K, hK, hsum⟩ := sum_indicator_window_eq_card hS w i j
    rw [hsum]; exact (hnh i).affine_mem_Icc hK
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (hterm j).1, ?_⟩
  calc ∑ j : Fin N, S_mat i j * _ ≤ ∑ j : Fin N, S_mat i j * 1 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j).2 (hnn i j)
    _ = 1 := by simp [hrow]

/-- Under strict interior feasibility and row-stochastic `S_mat`, `windowStepProb` lies strictly
in `(0, 1)`. -/
theorem windowStepProb_mem_Ioo {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} (hsi : IsStrictInterior S.memorySize c₁ c₂)
    (w : WindowState N (memoryDepth S + 1)) (i : Fin N) :
    0 < windowStepProb S S_mat c₁ c₂ w i ∧ windowStepProb S S_mat c₁ c₂ w i < 1 := by
  rw [windowStepProb_def]
  have hnn := (Matrix.mem_rowStochastic_iff_sum.mp hsto).1
  have hrow := (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i
  have hpos_j : ∃ j₀ : Fin N, 0 < S_mat i j₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ le_antisymm (hall j) (hnn i j)]
  obtain ⟨j₀, hj₀⟩ := hpos_j
  have hterm : ∀ j : Fin N,
      0 < c₁ i + c₂ i * ∑ m : Fin (memoryDepth S),
            indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0) ∧
        c₁ i + c₂ i * ∑ m : Fin (memoryDepth S),
            indicatorMatrix S (m.1 + 1) i j * (if w m.succ j then (1 : ℝ) else 0) < 1 := fun j ↦ by
    obtain ⟨K, hK, hsum⟩ := sum_indicator_window_eq_card hS w i j
    rw [hsum]; exact hsi.1 i K hK
  refine ⟨Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnn i j) (hterm j).1.le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hterm j₀).1⟩, ?_⟩
  calc ∑ j : Fin N, S_mat i j * _ < ∑ j : Fin N, S_mat i j * 1 :=
        Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j).2.le (hnn i j))
          ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hterm j₀).2 hj₀⟩
    _ = 1 := by simp [hrow]

/-- Transition matrix of the concatenated `(L + 1)`-window Markov chain. -/
def concatTransitionMatrix {N : ℕ} (S : MemorySchedule N) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (c₁ c₂ : Fin N → ℝ) :
    Matrix (WindowState N (memoryDepth S + 1)) (WindowState N (memoryDepth S + 1)) ℝ :=
  Matrix.of fun w w' ↦
    if ∀ l : Fin (memoryDepth S), w' l.succ = w l.castSucc then
      ∏ i : Fin N, windowStepWeight (windowStepProb S S_mat c₁ c₂ w i) (w' 0 i)
    else 0

theorem concatTransitionMatrix_def {N : ℕ} (S : MemorySchedule N)
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ : Fin N → ℝ) :
    concatTransitionMatrix S S_mat c₁ c₂ = Matrix.of fun w w' ↦
      if ∀ l : Fin (memoryDepth S), w' l.succ = w l.castSucc then
        ∏ i : Fin N, windowStepWeight (windowStepProb S S_mat c₁ c₂ w i) (w' 0 i)
      else 0 := by rfl

@[simp, grind =]
theorem concatTransitionMatrix_apply {N : ℕ} (S : MemorySchedule N)
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ : Fin N → ℝ)
    (w w' : WindowState N (memoryDepth S + 1)) :
    concatTransitionMatrix S S_mat c₁ c₂ w w' =
      if ∀ l : Fin (memoryDepth S), w' l.succ = w l.castSucc then
        ∏ i : Fin N, windowStepWeight (windowStepProb S S_mat c₁ c₂ w i) (w' 0 i)
      else 0 := by rfl

/-- Entry of `concatTransitionMatrix` on a shift-compatible pair `(w, w')`. -/
theorem concatTransitionMatrix_apply_of_isShiftCompatible {N : ℕ} (S : MemorySchedule N)
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ : Fin N → ℝ)
    {w w' : WindowState N (memoryDepth S + 1)} (h : IsShiftCompatible w w') :
    concatTransitionMatrix S S_mat c₁ c₂ w w' =
      ∏ i : Fin N, windowStepWeight (windowStepProb S S_mat c₁ c₂ w i) (w' 0 i) := by
  rw [isShiftCompatible_iff] at h
  rw [concatTransitionMatrix_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Entry of `concatTransitionMatrix` vanishes on shift-incompatible pairs `(w, w')`. -/
theorem concatTransitionMatrix_apply_of_not_isShiftCompatible {N : ℕ} (S : MemorySchedule N)
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ : Fin N → ℝ)
    {w w' : WindowState N (memoryDepth S + 1)} (h : ¬ IsShiftCompatible w w') :
    concatTransitionMatrix S S_mat c₁ c₂ w w' = 0 := by
  rw [isShiftCompatible_iff] at h
  rw [concatTransitionMatrix_apply, ite_eq_right_iff.mpr fun hcompat ↦ absurd hcompat h]

private lemma sum_shiftCompatible {N L : ℕ} (w : WindowState N (L + 1)) (g : (Fin N → Bool) → ℝ) :
    ∑ w' : WindowState N (L + 1),
        (if ∀ l : Fin L, w' l.succ = w l.castSucc then g (w' 0) else 0) =
      ∑ v : Fin N → Bool, g v := by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun v _ ↦ shiftWindow w v)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩)
    (fun _ _ _ _ heq ↦ by simpa [shiftWindow_zero] using congrFun heq 0)
    (fun w' hw' ↦ ⟨w' 0, Finset.mem_univ _,
      ((isShiftCompatible_iff_eq_shiftWindow w w').mp (Finset.mem_filter.mp hw').2).symm⟩)
    (fun _ _ ↦ rfl)

private lemma sum_prod_windowStepWeight {N : ℕ} (p : Fin N → ℝ) :
    ∑ v : Fin N → Bool, ∏ i : Fin N, windowStepWeight (p i) (v i) = 1 := by
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ windowStepWeight (p i) b)]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

private lemma sum_indicator_mul_prod_windowStepWeight {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    ∑ v : Fin N → Bool,
        (if v i then (1 : ℝ) else 0) * ∏ k : Fin N, windowStepWeight (p k) (v k) = p i := by
  let g : Fin N → Bool → ℝ := fun k b ↦
    if k = i then (if b then p i else 0) else windowStepWeight (p k) b
  have hterm : ∀ v : Fin N → Bool,
      (if v i then (1 : ℝ) else 0) * ∏ k : Fin N, windowStepWeight (p k) (v k) =
        ∏ k : Fin N, g k (v k) := fun v ↦ by
    cases hvi : v i
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact (Finset.prod_eq_zero (f := fun k ↦ g k (v k)) (Finset.mem_univ i)
        (by simp [g, hvi])).symm
    · simp only [↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun k _ ↦ by by_cases hki : k = i <;> simp [g, hki, hvi]
  simp_rw [hterm]; rw [← Fintype.prod_sum g]
  calc ∏ k : Fin N, ∑ b : Bool, g k b = ∏ k : Fin N, if k = i then p i else 1 :=
        Finset.prod_congr rfl fun k _ ↦ by by_cases hki : k = i <;> simp [g, hki]
    _ = p i := by simp

/-- Every row of `concatTransitionMatrix` sums to `1`. -/
theorem sum_row_concatTransitionMatrix {N : ℕ} (S : MemorySchedule N)
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ : Fin N → ℝ)
    (w : WindowState N (memoryDepth S + 1)) :
    ∑ w' : WindowState N (memoryDepth S + 1), concatTransitionMatrix S S_mat c₁ c₂ w w' = 1 := by
  simp_rw [concatTransitionMatrix_apply]
  rw [sum_shiftCompatible w (fun v ↦ ∏ i : Fin N,
    windowStepWeight (windowStepProb S S_mat c₁ c₂ w i) (v i))]
  exact sum_prod_windowStepWeight _

/-- Entrywise nonnegativity of `concatTransitionMatrix` under non-homogeneous feasibility. -/
theorem concatTransitionMatrix_nonneg {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)
    (w w' : WindowState N (memoryDepth S + 1)) :
    0 ≤ concatTransitionMatrix S S_mat c₁ c₂ w w' := by
  rw [concatTransitionMatrix_apply]
  split_ifs
  · exact Finset.prod_nonneg fun i _ ↦
      windowStepWeight_nonneg (windowStepProb_mem_Icc hS hsto hnh w i) (w' 0 i)
  · exact le_rfl

/-- Strict positivity of `concatTransitionMatrix` on every shift-compatible pair under strict
interior feasibility. -/
theorem concatTransitionMatrix_pos_of_isShiftCompatible {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ}
    (hsi : IsStrictInterior S.memorySize c₁ c₂)
    {w w' : WindowState N (memoryDepth S + 1)} (h : IsShiftCompatible w w') :
    0 < concatTransitionMatrix S S_mat c₁ c₂ w w' := by
  rw [concatTransitionMatrix_apply_of_isShiftCompatible S S_mat c₁ c₂ h]
  exact Finset.prod_pos fun i _ ↦
    windowStepWeight_pos (windowStepProb_mem_Ioo hS hsto hsi w i) (w' 0 i)

/-- The concatenated transition matrix is row-stochastic. -/
theorem concatTransitionMatrix_mem_rowStochastic {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ}
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    concatTransitionMatrix S S_mat c₁ c₂ ∈
      Matrix.rowStochastic ℝ (WindowState N (memoryDepth S + 1)) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨concatTransitionMatrix_nonneg hS hsto hnh, sum_row_concatTransitionMatrix S S_mat c₁ c₂⟩

/-! ### 2. Exact bridge to the Ionescu–Tulcea trajectory measure -/

/-- Exact post-activation identification of `stepProb` with `windowStepProb` on the current
`(L + 1)`-step window. -/
theorem stepProb_eq_windowStepProb {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ : Fin N → ℝ) (X₀ : ℝ)
    {t : ℕ} (ht : S.activationTime < t) (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    stepProb S S_mat 0 c₁ c₂ X₀ t ω i =
      windowStepProb S S_mat c₁ c₂ (windowOf (memoryDepth S + 1) ω t) i := by
  have ht_ne : t ≠ 0 := (lt_trans hS.activationTime_pos ht).ne'
  rw [stepProb_def, Pi.zero_apply, add_zero, windowStepProb_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [relBias_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht_ne]
  congr 2
  rw [hS.sum_sets_eq_sum_delayOffsets j i ht (fun m ↦ if ω m j then (1 : ℝ) else 0)]
  have hsub : delayOffsets S j i ⊆ Finset.Icc 1 (memoryDepth S) := fun d hd ↦
    Finset.mem_Icc.mpr ⟨(hS.mem_delayOffsets_bounds hd).1, le_memoryDepth_of_mem_delayOffsets hd⟩
  have hbij :
      ∑ m : Fin (memoryDepth S), indicatorMatrix S (m.1 + 1) i j *
          (if windowOf (memoryDepth S + 1) ω t m.succ j then (1 : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 (memoryDepth S),
          if d ∈ delayOffsets S j i then (if ω (t - d) j then (1 : ℝ) else 0) else 0 :=
    Finset.sum_bij (fun m _ ↦ m.1 + 1)
      (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, m.2⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun d hd ↦ ⟨⟨d - 1, by have := Finset.mem_Icc.mp hd; omega⟩, Finset.mem_univ _,
        by dsimp; have := Finset.mem_Icc.mp hd; omega⟩)
      (fun m _ ↦ by
        rw [indicatorMatrix_apply, windowOf_apply, Fin.val_succ]
        by_cases hmem : m.1 + 1 ∈ delayOffsets S j i <;> simp [hmem])
  have hfilt :
      ∑ d ∈ Finset.Icc 1 (memoryDepth S),
          (if d ∈ delayOffsets S j i then (if ω (t - d) j then (1 : ℝ) else 0) else 0) =
        ∑ d ∈ delayOffsets S j i, if ω (t - d) j then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [hbij, hfilt]

private lemma measurableSet_windowOf_eq {N : ℕ} (d t : ℕ) (w : WindowState N d) :
    MeasurableSet {ω : ℕ → (Fin N → Bool) | windowOf d ω t = w} :=
  (measurableSet_singleton w).preimage (Measurable.of_eval fun l ↦ measurable_pi_apply (t - l.1))

private lemma windowOf_extendPrefix_frestrictLe {N : ℕ} (d t : ℕ) (ω : ℕ → (Fin N → Bool)) :
    windowOf d (extendPrefix t (frestrictLe t ω)) t = windowOf d ω t := by
  ext l i; rw [windowOf_apply, windowOf_apply, extendPrefix_apply_le t _ (Nat.sub_le t l.1)]; rfl

section WindowBridge

variable {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
  {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
  {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
  (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
  (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)

/-- Marginal law of the `(L + 1)`-step window at time `t` under `opinionMeasure`. -/
noncomputable def windowDist (t : ℕ) (w : WindowState N (memoryDepth S + 1)) : ℝ :=
  (opinionMeasure hS hsto hX₀ hpre hnh).real {ω | windowOf (memoryDepth S + 1) ω t = w}

theorem windowDist_def (t : ℕ) (w : WindowState N (memoryDepth S + 1)) :
    windowDist hS hsto hX₀ hpre hnh t w =
      (opinionMeasure hS hsto hX₀ hpre hnh).real {ω | windowOf (memoryDepth S + 1) ω t = w} := by
  rfl

/-- Window marginal probabilities are nonnegative. -/
theorem windowDist_nonneg (t : ℕ) (w : WindowState N (memoryDepth S + 1)) :
    0 ≤ windowDist hS hsto hX₀ hpre hnh t w := measureReal_nonneg

/-- Window marginal probabilities sum to `1` at every time `t`. -/
theorem sum_windowDist (t : ℕ) :
    ∑ w : WindowState N (memoryDepth S + 1), windowDist hS hsto hX₀ hpre hnh t w = 1 := by
  have hunion : (Set.univ : Set (ℕ → Fin N → Bool)) =
      ⋃ w ∈ (Finset.univ : Finset (WindowState N (memoryDepth S + 1))),
        {ω | windowOf (memoryDepth S + 1) ω t = w} := by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (WindowState N (memoryDepth S + 1)))
      (fun w ↦ {ω : ℕ → Fin N → Bool | windowOf (memoryDepth S + 1) ω t = w}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsum := measureReal_biUnion_finset (μ := opinionMeasure hS hsto hX₀ hpre hnh) hdisj
    (fun w _ ↦ measurableSet_windowOf_eq (memoryDepth S + 1) t w)
  rw [← hunion, probReal_univ] at hsum; exact hsum.symm

private lemma opinionMeasure_window_inter_next {t : ℕ} (ht : S.activationTime < t)
    (w : WindowState N (memoryDepth S + 1)) (v : Fin N → Bool) :
    (opinionMeasure hS hsto hX₀ hpre hnh).real
        {ω | windowOf (memoryDepth S + 1) ω t = w ∧ ω (t + 1) = v} =
      windowDist hS hsto hX₀ hpre hnh t w *
        ∏ i : Fin N, windowStepWeight (windowStepProb S S_mat c₁ c₂ w i) (v i) := by
  let hS_nn := (Matrix.mem_rowStochastic_iff_sum.mp hsto).1
  let hb_nn : ∀ i : Fin N, 0 ≤ (0 : Fin N → ℝ) i := fun _ ↦ le_rfl
  let hrow : ∀ i : Fin N, ∑ j, S_mat i j + (0 : Fin N → ℝ) i ≤ 1 := fun i ↦ by
    rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i]
  let A : Set ((m : Finset.Iic t) → Fin N → Bool) :=
    {u | windowOf (memoryDepth S + 1) (extendPrefix t u) t = w}
  have hA : MeasurableSet A := .of_discrete
  have hpre_eq : (frestrictLe t) ⁻¹' A =
      {ω : ℕ → Fin N → Bool | windowOf (memoryDepth S + 1) ω t = w} := by
    ext ω; simp [A, windowOf_extendPrefix_frestrictLe]
  have hset : {ω : ℕ → Fin N → Bool | windowOf (memoryDepth S + 1) ω t = w ∧ ω (t + 1) = v} =
      {ω : ℕ → Fin N → Bool | frestrictLe t ω ∈ A ∧ ω (t + 1) = v} := by
    ext ω; simp [A, windowOf_extendPrefix_frestrictLe]
  let c : ℝ≥0∞ := ∏ i : Fin N,
    ENNReal.ofReal (windowStepWeight (windowStepProb S S_mat c₁ c₂ w i) (v i))
  have hc_real : c.toReal =
      ∏ i : Fin N, windowStepWeight (windowStepProb S S_mat c₁ c₂ w i) (v i) := by
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal ?_
    exact windowStepWeight_nonneg (windowStepProb_mem_Icc hS hsto hnh w i) (v i)
  have hconst : ∫⁻ u in A, opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh t u {v}
        ∂((forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh).map (frestrictLe t)) =
      ∫⁻ _ in A, c
        ∂((forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh).map (frestrictLe t)) := by
    refine setLIntegral_congr_fun hA fun u hu ↦ ?_
    rw [opinionStepKernel_apply_singleton]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hwu : windowOf (memoryDepth S + 1) (extendPrefix t u) t = w := hu
    rw [stepProb_eq_windowStepProb hS S_mat c₁ c₂ X₀ ht, hwu, windowStepWeight_eq_ite]
  have hmeas_eq : opinionMeasure hS hsto hX₀ hpre hnh
      {ω | windowOf (memoryDepth S + 1) ω t = w ∧ ω (t + 1) = v} =
      c * opinionMeasure hS hsto hX₀ hpre hnh {ω | windowOf (memoryDepth S + 1) ω t = w} := by
    rw [hset, opinionMeasure_def, forcedOpinion_measure_preimage_frestrictLe_inter_succ hS
      hS_nn hb_nn hrow hX₀ hpre hnh t hA v, hconst, setLIntegral_const,
      Measure.map_apply (measurable_frestrictLe t) hA, hpre_eq]
  rw [measureReal_def, hmeas_eq, ENNReal.toReal_mul, hc_real, ← measureReal_def,
    ← windowDist_def, mul_comm]

/-- **One-step Chapman–Kolmogorov recursion** for `windowDist` after activation (`T < t`). -/
theorem windowDist_succ {t : ℕ} (ht : S.activationTime < t) :
    windowDist hS hsto hX₀ hpre hnh (t + 1) =
      windowDist hS hsto hX₀ hpre hnh t ᵥ* concatTransitionMatrix S S_mat c₁ c₂ := by
  ext w'; rw [Matrix.vecMul, dotProduct, windowDist_def]
  have hunion : {ω : ℕ → Fin N → Bool | windowOf (memoryDepth S + 1) ω (t + 1) = w'} =
      ⋃ w ∈ (Finset.univ : Finset (WindowState N (memoryDepth S + 1))),
        {ω | windowOf (memoryDepth S + 1) ω t = w ∧ windowOf (memoryDepth S + 1) ω (t + 1) = w'} :=
    by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (WindowState N (memoryDepth S + 1)))
      (fun w ↦ {ω : ℕ → Fin N → Bool |
        windowOf (memoryDepth S + 1) ω t = w ∧ windowOf (memoryDepth S + 1) ω (t + 1) = w'}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hmeas : ∀ w ∈ (Finset.univ : Finset (WindowState N (memoryDepth S + 1))),
      MeasurableSet {ω : ℕ → Fin N → Bool |
        windowOf (memoryDepth S + 1) ω t = w ∧ windowOf (memoryDepth S + 1) ω (t + 1) = w'} :=
    fun w _ ↦ (measurableSet_windowOf_eq _ t w).inter (measurableSet_windowOf_eq _ (t + 1) w')
  rw [hunion, measureReal_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hcompat : IsShiftCompatible w w'
  · have heq : {ω : ℕ → Fin N → Bool |
        windowOf (memoryDepth S + 1) ω t = w ∧ windowOf (memoryDepth S + 1) ω (t + 1) = w'} =
        {ω : ℕ → Fin N → Bool | windowOf (memoryDepth S + 1) ω t = w ∧ ω (t + 1) = w' 0} := by
      ext ω
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [windowOf_apply] using congrFun h2 0⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      have hsucc := isShiftCompatible_windowOf_succ (L := memoryDepth S) ω t
      rw [h1] at hsucc
      rw [(isShiftCompatible_iff_eq_shiftWindow w _).mp hsucc,
        (isShiftCompatible_iff_eq_shiftWindow w w').mp hcompat]
      exact congrArg (shiftWindow w) (by simpa [windowOf_apply] using h2)
    rw [heq, opinionMeasure_window_inter_next hS hsto hX₀ hpre hnh ht w (w' 0),
      concatTransitionMatrix_apply_of_isShiftCompatible S S_mat c₁ c₂ hcompat]
  · have hempty : {ω : ℕ → Fin N → Bool |
        windowOf (memoryDepth S + 1) ω t = w ∧
          windowOf (memoryDepth S + 1) ω (t + 1) = w'} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩; exact hcompat (isShiftCompatible_windowOf_succ ω t)
    rw [hempty, measureReal_empty,
      concatTransitionMatrix_apply_of_not_isShiftCompatible S S_mat c₁ c₂ hcompat, mul_zero]

/-- Multi-step Chapman–Kolmogorov law `windowDist (t + k) = windowDist t ᵥ* P ^ k` for `t > T`. -/
theorem windowDist_add {t : ℕ} (ht : S.activationTime < t) (k : ℕ) :
    windowDist hS hsto hX₀ hpre hnh (t + k) =
      windowDist hS hsto hX₀ hpre hnh t ᵥ* (concatTransitionMatrix S S_mat c₁ c₂ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, windowDist_succ hS hsto hX₀ hpre hnh (by omega), ih,
      Matrix.vecMul_vecMul, pow_succ]

/-- Recovery of any lagged agent belief `P_i(t - l)` as a marginal sum of `windowDist t`. -/
theorem opinionBelief_eq_sum_windowDist (t : ℕ) (l : Fin (memoryDepth S + 1)) (i : Fin N) :
    opinionBelief hS hsto hX₀ hpre hnh (t - l.1) i =
      ∑ w : WindowState N (memoryDepth S + 1),
        if w l i = true then windowDist hS hsto hX₀ hpre hnh t w else 0 := by
  let s := Finset.univ.filter fun w : WindowState N (memoryDepth S + 1) ↦ w l i = true
  have hunion : {ω : ℕ → Fin N → Bool | ω (t - l.1) i = true} =
      ⋃ w ∈ s, {ω | windowOf (memoryDepth S + 1) ω t = w} := by ext ω; simp [s, windowOf_apply]
  have hdisj : Set.PairwiseDisjoint (s : Set (WindowState N (memoryDepth S + 1)))
      (fun w ↦ {ω : ℕ → Fin N → Bool | windowOf (memoryDepth S + 1) ω t = w}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [opinionBelief_def, hunion,
    measureReal_biUnion_finset hdisj (fun w _ ↦ measurableSet_windowOf_eq (memoryDepth S + 1) t w)]
  simp only [s, Finset.sum_filter, windowDist_def]

end WindowBridge

/-! ### 3. Primitivity, irreducibility, aperiodicity, and unique stationary distribution -/

private def pathWindow {N L : ℕ} (w w' : WindowState N (L + 1)) (k : ℕ) :
    WindowState N (L + 1) :=
  fun l ↦ if h : l.1 < k then w' ⟨L + 1 - k + l.1, by omega⟩ else w ⟨l.1 - k, by omega⟩

private lemma pathWindow_zero {N L : ℕ} (w w' : WindowState N (L + 1)) :
    pathWindow w w' 0 = w := by ext l i; simp [pathWindow]

private lemma pathWindow_full {N L : ℕ} (w w' : WindowState N (L + 1)) :
    pathWindow w w' (L + 1) = w' := by
  ext l i; have hl : l.1 < L + 1 := l.2; simp [pathWindow, hl]

private lemma isShiftCompatible_pathWindow {N L : ℕ} (w w' : WindowState N (L + 1))
    {k : ℕ} (hk : k < L + 1) :
    IsShiftCompatible (pathWindow w w' k) (pathWindow w w' (k + 1)) := fun l ↦ by
  ext i; simp only [pathWindow, Fin.val_succ, Fin.val_castSucc]
  by_cases hl : l.1 < k
  · have hl' : l.1 + 1 < k + 1 := Nat.succ_lt_succ hl
    rw [dite_eq_left hl', dite_eq_left hl]; congr 1; exact Fin.ext (by dsimp; omega)
  · have hl' : ¬ l.1 + 1 < k + 1 := by omega
    rw [dite_eq_right hl', dite_eq_right hl]; congr 1; exact Fin.ext (by dsimp; omega)

section Primitivity

variable {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
  {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
  {c₁ c₂ : Fin N → ℝ} (hsi : IsStrictInterior S.memorySize c₁ c₂)
include hS hsto hsi

/-- Under strict interior feasibility, every entry of `concatTransitionMatrix ^ (L + 1)` is
strictly positive. -/
theorem concatTransitionMatrix_pow_pos (w w' : WindowState N (memoryDepth S + 1)) :
    0 < (concatTransitionMatrix S S_mat c₁ c₂ ^ (memoryDepth S + 1)) w w' := by
  have hPnn : ∀ u v, 0 ≤ concatTransitionMatrix S S_mat c₁ c₂ u v :=
    concatTransitionMatrix_nonneg hS hsto hsi.isNonHomoFeasible
  have hpow_nn : ∀ k u v, 0 ≤ (concatTransitionMatrix S S_mat c₁ c₂ ^ k) u v := fun k ↦ by
    induction k with
    | zero => intro u v; by_cases huv : u = v <;> simp [huv]
    | succ k ih =>
      intro u v; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih u z) (hPnn z v)
  have hpath : ∀ k, k ≤ memoryDepth S + 1 →
      0 < (concatTransitionMatrix S S_mat c₁ c₂ ^ k) w (pathWindow w w' k) := fun k hk ↦ by
    induction k with
    | zero => rw [pow_zero, pathWindow_zero]; simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      have hstep := concatTransitionMatrix_pos_of_isShiftCompatible hS hsto hsi
        (isShiftCompatible_pathWindow w w' (k := k) (by omega))
      exact Finset.sum_pos'
        (fun z _ ↦ mul_nonneg (hpow_nn k w z) (hPnn z (pathWindow w w' (k + 1))))
        ⟨pathWindow w w' k, Finset.mem_univ _, mul_pos (ih (by omega)) hstep⟩
  simpa only [pathWindow_full] using hpath (memoryDepth S + 1) le_rfl

/-- Primitivity of `concatTransitionMatrix` under strict interior feasibility. -/
theorem concatTransitionMatrix_isPrimitive :
    (concatTransitionMatrix S S_mat c₁ c₂).IsPrimitive :=
  ⟨concatTransitionMatrix_nonneg hS hsto hsi.isNonHomoFeasible, memoryDepth S + 1,
    Nat.succ_pos _, concatTransitionMatrix_pow_pos hS hsto hsi⟩

/-- Irreducibility of `concatTransitionMatrix` under strict interior feasibility. -/
theorem concatTransitionMatrix_isIrreducible :
    (concatTransitionMatrix S S_mat c₁ c₂).IsIrreducible :=
  (concatTransitionMatrix_isPrimitive hS hsto hsi).isIrreducible

/-- Unit period (`matrixPeriod = 1`) of `concatTransitionMatrix`. -/
theorem concatTransitionMatrix_matrixPeriod_eq_one :
    Matrix.matrixPeriod (concatTransitionMatrix S S_mat c₁ c₂) = 1 :=
  (Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp
    (concatTransitionMatrix_isPrimitive hS hsto hsi)).2

/-- Aperiodicity of `concatTransitionMatrix` under strict interior feasibility. -/
theorem concatTransitionMatrix_isAperiodic :
    (concatTransitionMatrix S S_mat c₁ c₂).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (concatTransitionMatrix_isPrimitive hS hsto hsi)).2

/-- Existence and uniqueness of a strictly positive stationary probability distribution for
`concatTransitionMatrix` under strict interior feasibility. -/
theorem existsUnique_stationary_concatTransitionMatrix :
    ∃! π : WindowState N (memoryDepth S + 1) → ℝ,
      (∀ w, 0 < π w) ∧ (∑ w, π w = 1) ∧ π ᵥ* concatTransitionMatrix S S_mat c₁ c₂ = π :=
  Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (concatTransitionMatrix_mem_rowStochastic hS hsto hsi.isNonHomoFeasible)
    (concatTransitionMatrix_isIrreducible hS hsto hsi)

end Primitivity

/-- Convergence of the window distribution `windowDist t` to the unique stationary vector `π`. -/
theorem tendsto_windowDist_stationary {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hsi : IsStrictInterior S.memorySize c₁ c₂)
    {π : WindowState N (memoryDepth S + 1) → ℝ} (hπ_pos : ∀ w, 0 < π w) (hπ_sum : ∑ w, π w = 1)
    (hπP : π ᵥ* concatTransitionMatrix S S_mat c₁ c₂ = π) :
    Tendsto (fun t ↦ windowDist hS hsto hX₀ hpre hsi.isNonHomoFeasible t) atTop (𝓝 π) := by
  let t₀ := S.activationTime + 1
  have hpow := Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
    (concatTransitionMatrix_mem_rowStochastic hS hsto hsi.isNonHomoFeasible)
    (concatTransitionMatrix_isIrreducible hS hsto hsi)
    (concatTransitionMatrix_matrixPeriod_eq_one hS hsto hsi) hπ_pos hπ_sum hπP
  rw [← tendsto_add_atTop_iff_nat t₀]
  refine tendsto_pi_nhds.mpr fun w' ↦ ?_
  have hcoord : ∀ k, windowDist hS hsto hX₀ hpre hsi.isNonHomoFeasible (k + t₀) w' =
      ∑ w : WindowState N (memoryDepth S + 1),
        windowDist hS hsto hX₀ hpre hsi.isNonHomoFeasible t₀ w *
          (concatTransitionMatrix S S_mat c₁ c₂ ^ k) w w' := fun k ↦ by
    rw [add_comm k t₀, windowDist_add hS hsto hX₀ hpre hsi.isNonHomoFeasible
      (Nat.lt_succ_self _) k, Matrix.vecMul, dotProduct]
  simp_rw [hcoord]
  have hlim : Tendsto (fun k ↦ ∑ w : WindowState N (memoryDepth S + 1),
        windowDist hS hsto hX₀ hpre hsi.isNonHomoFeasible t₀ w *
          (concatTransitionMatrix S S_mat c₁ c₂ ^ k) w w')
      atTop (𝓝 (∑ w : WindowState N (memoryDepth S + 1),
        windowDist hS hsto hX₀ hpre hsi.isNonHomoFeasible t₀ w * π w')) :=
    tendsto_finsetSum _ fun w _ ↦ (by simpa [Matrix.vecMulVec_apply] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpow w) w') :
        Tendsto (fun k ↦ (concatTransitionMatrix S S_mat c₁ c₂ ^ k) w w')
          atTop (𝓝 (π w'))).const_mul _
  rwa [← Finset.sum_mul, sum_windowDist hS hsto hX₀ hpre hsi.isNonHomoFeasible t₀,
    one_mul] at hlim

private lemma sum_mul_of_vecMul_eq {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπP : π ᵥ* P = π) (f : ι → ℝ) :
    ∑ w', π w' * f w' = ∑ w, π w * ∑ w', P w w' * f w' := by
  calc ∑ w', π w' * f w'
      = ∑ w', (∑ w, π w * P w w') * f w' :=
        Finset.sum_congr rfl fun w' _ ↦ by rw [← congrFun hπP w', Matrix.vecMul, dotProduct]
    _ = ∑ w', ∑ w, π w * (P w w' * f w') := Finset.sum_congr rfl fun w' _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ = ∑ w, π w * ∑ w', P w w' * f w' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Stationary marginal recovery**: for any stationary vector `π` summing to `1`, every window
slot `l` has agent-`i` marginal probability equal to `nonHomoFixedPt`. -/
theorem stationary_marginal_eq_nonHomoFixedPt {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ}
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)
    {π : WindowState N (memoryDepth S + 1) → ℝ} (hπ_sum : ∑ w, π w = 1)
    (hπP : π ᵥ* concatTransitionMatrix S S_mat c₁ c₂ = π)
    (l : Fin (memoryDepth S + 1)) (i : Fin N) :
    (∑ w : WindowState N (memoryDepth S + 1), if w l i = true then π w else 0) =
      nonHomoFixedPt S_mat S.memorySize c₁ c₂ i := by
  let q : Fin (memoryDepth S + 1) → Fin N → ℝ := fun r j ↦
    ∑ w : WindowState N (memoryDepth S + 1), if w r j = true then π w else 0
  have hq_mul : ∀ r j, q r j =
      ∑ w : WindowState N (memoryDepth S + 1), π w * (if w r j then (1 : ℝ) else 0) :=
    fun r j ↦ Finset.sum_congr rfl fun w _ ↦ by by_cases h : w r j = true <;> simp [h]
  have hshift : ∀ (m : Fin (memoryDepth S)) (j : Fin N),
      q m.succ j = q m.castSucc j := fun m j ↦ by
    rw [hq_mul m.succ j, hq_mul m.castSucc j, sum_mul_of_vecMul_eq hπP]
    refine Finset.sum_congr rfl fun w _ ↦ congrArg (π w * ·) ?_
    have hinner : ∑ w', concatTransitionMatrix S S_mat c₁ c₂ w w' *
          (if w' m.succ j then (1 : ℝ) else 0) =
        (∑ w', concatTransitionMatrix S S_mat c₁ c₂ w w') *
          (if w m.castSucc j then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      by_cases hc : IsShiftCompatible w w'
      · rw [hc m]
      · rw [concatTransitionMatrix_apply_of_not_isShiftCompatible S S_mat c₁ c₂ hc,
          zero_mul, zero_mul]
    rw [hinner, sum_row_concatTransitionMatrix S S_mat c₁ c₂ w, one_mul]
  have hconst : ∀ (r : Fin (memoryDepth S + 1)) (j : Fin N), q r j = q 0 j := fun ⟨n, hn⟩ j ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa [Fin.succ, Fin.castSucc] using (hshift ⟨n, by omega⟩ j).trans (ih (by omega))
  have hq0_step : ∀ j : Fin N, q 0 j = ∑ w, π w * windowStepProb S S_mat c₁ c₂ w j := fun j ↦ by
    rw [hq_mul 0 j, sum_mul_of_vecMul_eq hπP]
    refine Finset.sum_congr rfl fun w _ ↦ congrArg (π w * ·) ?_
    have hite : ∀ w' : WindowState N (memoryDepth S + 1),
        concatTransitionMatrix S S_mat c₁ c₂ w w' * (if w' 0 j then (1 : ℝ) else 0) =
          if ∀ m : Fin (memoryDepth S), w' m.succ = w m.castSucc then
            (if w' 0 j then (1 : ℝ) else 0) *
              ∏ k : Fin N, windowStepWeight (windowStepProb S S_mat c₁ c₂ w k) (w' 0 k)
          else 0 := fun w' ↦ by rw [concatTransitionMatrix_apply]; split_ifs <;> ring
    simp_rw [hite]
    rw [sum_shiftCompatible w (fun v ↦ (if v j then (1 : ℝ) else 0) *
      ∏ k : Fin N, windowStepWeight (windowStepProb S S_mat c₁ c₂ w k) (v k))]
    exact sum_indicator_mul_prod_windowStepWeight _ j
  have hfixed : ((1 : Matrix (Fin N) (Fin N) ℝ) -
      (S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ q 0 = c₁ := by
    ext j; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    have hswap : ∑ w : WindowState N (memoryDepth S + 1),
          π w * windowStepProb S S_mat c₁ c₂ w j =
        ∑ k : Fin N, ∑ w : WindowState N (memoryDepth S + 1),
          π w * (S_mat j k * (c₁ j + c₂ j * ∑ m : Fin (memoryDepth S),
            indicatorMatrix S (m.1 + 1) j k * (if w m.succ k then (1 : ℝ) else 0))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [windowStepProb_def, Finset.mul_sum]
    have hinner : ∀ k : Fin N,
        ∑ w : WindowState N (memoryDepth S + 1),
            π w * (S_mat j k * (c₁ j + c₂ j * ∑ m : Fin (memoryDepth S),
              indicatorMatrix S (m.1 + 1) j k * (if w m.succ k then (1 : ℝ) else 0))) =
          S_mat j k * c₁ j + ((S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat) j k * q 0 k :=
      fun k ↦ by
        have hsplit : ∀ w : WindowState N (memoryDepth S + 1),
            π w * (S_mat j k * (c₁ j + c₂ j * ∑ m : Fin (memoryDepth S),
              indicatorMatrix S (m.1 + 1) j k * (if w m.succ k then (1 : ℝ) else 0))) =
            π w * (S_mat j k * c₁ j) + (S_mat j k * c₂ j) * ∑ m : Fin (memoryDepth S),
              indicatorMatrix S (m.1 + 1) j k * (π w * (if w m.succ k then (1 : ℝ) else 0)) :=
          fun w ↦ by
            calc _ = π w * (S_mat j k * c₁ j) + (S_mat j k * c₂ j) *
                  (π w * ∑ m : Fin (memoryDepth S),
                    indicatorMatrix S (m.1 + 1) j k * (if w m.succ k then (1 : ℝ) else 0)) := by
                  ring
              _ = _ := by
                  rw [Finset.mul_sum]
                  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring))
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ_sum, one_mul, ← Finset.mul_sum,
          Finset.sum_comm]
        have hm : ∀ m : Fin (memoryDepth S),
            ∑ w : WindowState N (memoryDepth S + 1),
                indicatorMatrix S (m.1 + 1) j k * (π w * (if w m.succ k then (1 : ℝ) else 0)) =
              indicatorMatrix S (m.1 + 1) j k * q 0 k := fun m ↦ by
          rw [← Finset.mul_sum, ← hq_mul m.succ k, hconst m.succ k]
        simp_rw [hm, ← Finset.sum_mul, hS.sum_indicatorMatrix_fin j k]
        rw [Matrix.smul_apply, smul_eq_mul, nonHomoCoeffMatrix_apply]; ring
    have htot : ∑ k : Fin N, (S_mat j k * c₁ j +
          ((S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat) j k * q 0 k) =
        c₁ j + (((S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ q 0) j := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul,
        (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 j, one_mul]; rfl
    have hsum_j : q 0 j = c₁ j + (((S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ q 0) j :=
      (hq0_step j).trans (hswap.trans ((Finset.sum_congr rfl fun k _ ↦ hinner k).trans htot))
    linarith
  have hsub : S_mat.IsRowSubstochastic :=
    ⟨(Matrix.mem_rowStochastic_iff_sum.mp hsto).1,
      fun r ↦ ((Matrix.mem_rowStochastic_iff_sum.mp hsto).2 r).le⟩
  have hunit : IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) -
      (S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one
      (perronRoot_nonHomoCoeffMatrix_mul_memorySize_lt_one hS hsub fun r ↦ (hnh r).2.2)
  have hq0_eq : q 0 = nonHomoFixedPt S_mat S.memorySize c₁ c₂ := by
    rw [nonHomoFixedPt_def, ← hfixed, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  exact (hconst l i).trans (congrFun hq0_eq i)

/-- Under strict interior feasibility, agent beliefs `opinionBelief t i` converge to the
stationary marginal of the concatenated Markov chain (equaling `nonHomoFixedPt`). -/
theorem tendsto_opinionBelief_eq_stationary_marginal {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hsi : IsStrictInterior S.memorySize c₁ c₂)
    {π : WindowState N (memoryDepth S + 1) → ℝ} (hπ_pos : ∀ w, 0 < π w) (hπ_sum : ∑ w, π w = 1)
    (hπP : π ᵥ* concatTransitionMatrix S S_mat c₁ c₂ = π)
    (l : Fin (memoryDepth S + 1)) (i : Fin N) :
    Tendsto (fun t ↦ opinionBelief hS hsto hX₀ hpre hsi.isNonHomoFeasible t i) atTop
      (𝓝 (∑ w : WindowState N (memoryDepth S + 1), if w l i = true then π w else 0)) := by
  have hdist := tendsto_windowDist_stationary hS hsto hX₀ hpre hsi hπ_pos hπ_sum hπP
  have hlim0 : Tendsto (fun t ↦ opinionBelief hS hsto hX₀ hpre hsi.isNonHomoFeasible t i) atTop
      (𝓝 (∑ w : WindowState N (memoryDepth S + 1), if w 0 i = true then π w else 0)) := by
    have heq : ∀ t, opinionBelief hS hsto hX₀ hpre hsi.isNonHomoFeasible t i =
        ∑ w : WindowState N (memoryDepth S + 1),
          if w 0 i = true then windowDist hS hsto hX₀ hpre hsi.isNonHomoFeasible t w else 0 :=
      fun t ↦ by simpa only [Fin.val_zero, Nat.sub_zero] using
        opinionBelief_eq_sum_windowDist hS hsto hX₀ hpre hsi.isNonHomoFeasible t 0 i
    simp_rw [heq]
    refine tendsto_finsetSum _ fun w _ ↦ ?_
    by_cases hw : w 0 i = true
    · simpa [hw] using tendsto_pi_nhds.mp hdist w
    · simp [hw]
  have hmarg : (∑ w : WindowState N (memoryDepth S + 1), if w 0 i = true then π w else 0) =
      ∑ w : WindowState N (memoryDepth S + 1), if w l i = true then π w else 0 := by
    rw [stationary_marginal_eq_nonHomoFixedPt hS hsto hsi.isNonHomoFeasible hπ_sum hπP 0 i,
      stationary_marginal_eq_nonHomoFixedPt hS hsto hsi.isNonHomoFeasible hπ_sum hπP l i]
  rwa [hmarg] at hlim0

/-! ### 4. Ergodic sum expectations and Cesàro convergence -/

/-- Time-averaged ergodic sum `I_t(i) = t⁻¹ ∑_{n=1}^{t} Z_{i, n}` of agent `i`'s opinions. -/
noncomputable def ergodicSum {N : ℕ} (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i : Fin N) : ℝ :=
  (t : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 t, if ω n i then (1 : ℝ) else 0

theorem ergodicSum_def {N : ℕ} (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    ergodicSum t ω i = (t : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 t, if ω n i then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem ergodicSum_apply {N : ℕ} (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    ergodicSum t ω i = (t : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 t, if ω n i then (1 : ℝ) else 0 := by rfl

private lemma tendsto_cesaro_Icc {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 t, u n) atTop (𝓝 L) := by
  have hces := ((tendsto_add_atTop_iff_nat 1).mpr hu).cesaro
  have heq : ∀ t : ℕ, (t : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 t, u n =
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.range t, u (k + 1) := fun t ↦ congrArg _ <| by
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
        by have := Finset.mem_Icc.mp hn; omega⟩)
      (fun _ _ ↦ rfl)
  simpa only [heq] using hces

section ForcedErgodic

variable {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
  {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
  {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
  {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
  (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
  (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)

/-- Expectation of the ergodic sum under `forcedOpinionMeasure` equals the Cesàro average of
`forcedBelief` over `1, …, t`. -/
theorem integral_forcedErgodicSum_eq (t : ℕ) (i : Fin N) :
    ∫ ω, ergodicSum t ω i ∂(forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh) =
      (t : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 t, forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh n i := by
  let μ := forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh
  have hint : ∀ n, Integrable (fun ω : ℕ → Fin N → Bool ↦ if ω n i then (1 : ℝ) else 0) μ :=
    fun n ↦ Integrable.of_bound
      ((Measurable.of_discrete (f := fun v : Fin N → Bool ↦ if v i then (1 : ℝ) else 0)).comp
        (measurable_pi_apply n)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by by_cases h : ω n i = true <;> simp [h])
  simp_rw [ergodicSum_apply]
  rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ hint n]
  exact congrArg _ <| Finset.sum_congr rfl fun n _ ↦
    (forcedBelief_eq_integral hS hS_nn hb_nn hrow hX₀ hpre hnh n i).symm

/-- Global asymptotic convergence of `forcedBelief` to the forced equilibrium vector. -/
theorem tendsto_forcedBelief (i : Fin N) :
    Tendsto (fun t ↦ forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh t i) atTop
      (𝓝 ((((1 : Matrix (Fin N) (Fin N) ℝ) -
        (S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat)⁻¹ *ᵥ
          effectiveDrift S_mat b c₁) i)) := by
  have hsub : S_mat.IsRowSubstochastic := ⟨hS_nn, fun r ↦ by linarith [hrow r, hb_nn r]⟩
  have hblk := tendsto_blockCompanion_affine_from
    (shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S))
    (sum_abs_shiftedBlockCoeffs_lt_one hS hsub fun r ↦ (hnh r).2.2)
    (t₀ := S.activationTime + 1) (x := beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh)
    (b := effectiveDrift S_mat b c₁)
    (fun t ht ↦ by
      simpa only [repairedCompanion_def] using
        beliefBlockVec_recurrence hS hS_nn hb_nn hrow hX₀ hpre hnh ht)
  simpa only [beliefBlockVec_apply, Fin.val_zero, Nat.sub_zero, blockConstantVec_apply,
    sum_shiftedBlockCoeffs_eq hS] using tendsto_pi_nhds.mp hblk (0, i)

/-- **Ergodic sum expectation convergence (bot-forced process)**: `E[I_t^{(B)}(i)]` converges to
the `i`-th entry of the forced equilibrium belief vector. -/
theorem tendsto_integral_forcedErgodicSum (i : Fin N) :
    Tendsto
      (fun t ↦ ∫ ω, ergodicSum t ω i ∂(forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh))
      atTop (𝓝 ((((1 : Matrix (Fin N) (Fin N) ℝ) -
        (S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat)⁻¹ *ᵥ
          effectiveDrift S_mat b c₁) i)) := by
  simp_rw [integral_forcedErgodicSum_eq]
  exact tendsto_cesaro_Icc (tendsto_forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh i)

end ForcedErgodic

section BotFreeErgodic

variable {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
  {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
  {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
  (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
  (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)

/-- Expectation of the ergodic sum under `opinionMeasure` equals the Cesàro average of
`opinionBelief` over `1, …, t`. -/
theorem integral_ergodicSum_eq (t : ℕ) (i : Fin N) :
    ∫ ω, ergodicSum t ω i ∂(opinionMeasure hS hsto hX₀ hpre hnh) =
      (t : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 t, opinionBelief hS hsto hX₀ hpre hnh n i := by
  rw [opinionMeasure_def, integral_forcedErgodicSum_eq]
  exact congrArg _ <| Finset.sum_congr rfl fun n _ ↦
    (opinionBelief_eq_forcedBelief hS hsto hX₀ hpre hnh n i).symm

/-- Global asymptotic convergence of bot-free agent beliefs `opinionBelief` to
`nonHomoFixedPt`. -/
theorem tendsto_opinionBelief (i : Fin N) :
    Tendsto (fun t ↦ opinionBelief hS hsto hX₀ hpre hnh t i) atTop
      (𝓝 (nonHomoFixedPt S_mat S.memorySize c₁ c₂ i)) := by
  have hlim := tendsto_forcedBelief hS (S_mat := S_mat) (b := 0)
    (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 (fun _ ↦ le_rfl)
    (fun r ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 r])
    hX₀ hpre hnh i
  simpa only [opinionBelief_eq_forcedBelief, effectiveDrift_rowStochastic_zero hsto,
    ← nonHomoFixedPt_def] using hlim

/-- **Ergodic sum expectation convergence (bot-free process)**: `E[I_t(i)]` converges to
`nonHomoFixedPt S_mat S.memorySize c₁ c₂ i`. -/
theorem tendsto_integral_ergodicSum (i : Fin N) :
    Tendsto (fun t ↦ ∫ ω, ergodicSum t ω i ∂(opinionMeasure hS hsto hX₀ hpre hnh)) atTop
      (𝓝 (nonHomoFixedPt S_mat S.memorySize c₁ c₂ i)) := by
  simp_rw [integral_ergodicSum_eq]
  exact tendsto_cesaro_Icc (tendsto_opinionBelief hS hsto hX₀ hpre hnh i)

end BotFreeErgodic

end Papers.arxiv_2608_10491
