module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah BenAbdallah, Mohsen Dlala,
   "Gradient Discrete Schrodinger Bridge Matching for Peptide Generation", arXiv:2610.31361,
   https://arxiv.org/abs/2610.31361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Continuous-Time Jump-Process Path Space and Probability Path Law

This module constructs the canonical finite-jump càdlàg trajectory space `JumpPath X`, ordered
jump-time simplices `orderedJumpTimesOn`, right-continuous state evaluation `pathStateAt` and
left-limit state evaluation `pathLeftStateAt`, piecewise inter-jump integral decomposition,
dominating path-space measure `jumpBaseMeasure`, path likelihood `pathLikelihood`, and the path
law `jumpPathLaw` for non-homogeneous finite-state jump processes in `arXiv:2610.31361`. Using
Duhamel–Picard fiber recursion over the `n`-jump simplices, `jumpPathLaw` is proved to be a
genuine probability measure (`IsProbabilityMeasure`) under standard Lean axioms.

## Main declarations

* `JumpPath`, `orderedJumpTimesOn`, `pathStateAt`, `pathLeftStateAt`, `integral_pathStateAt_eq_sum`:
  finite-jump trajectory carrier, right-continuous and left-limit evaluation, and inter-jump
  piecewise integral formula.
* `jumpBaseMeasureFrom`, `jumpBaseMeasure`, `IsBoundedJumpRate`, `totalOutRate`,
  `pathLikelihoodFrom`, `pathLikelihood`, `jumpPathLawFrom`, `jumpPathLaw`:
  dominating path-space measure, path likelihood, and Markov jump path law.
* `isProbabilityMeasure_jumpPathLawFrom`, `isProbabilityMeasure_jumpPathLaw`:
  total probability mass `1` for arbitrary bounded measurable non-homogeneous jump rate kernels.
* `integral_jumpPathLawFrom_eq_tsum`: exact series representation of terminal expectations over
  the `n`-jump simplices.

## Source correspondence

* `\label{sec:background}`, `\label{eq:path-lik}`: `JumpPath`,
  `jumpBaseMeasure`, `pathLikelihood`, `jumpPathLaw`, `isProbabilityMeasure_jumpPathLaw`.
-/

public section

noncomputable section

open MeasureTheory Real InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_31361

/-! ### Finite-jump trajectory carrier and piecewise evaluation -/

/-- Finite-jump trajectory representation on a state space `X`, storing jump count `n`, jump times
`τ : Fin n → ℝ`, and visited states `xs : Fin (n + 1) → X`. -/
abbrev JumpPath (X : Type*) :=
  Σ n : ℕ, (Fin n → ℝ) × (Fin (n + 1) → X)

/-- Injection of the `n`-jump fiber into `JumpPath X`. -/
@[expose] def jumpPathMk (X : Type*) (n : ℕ) (p : (Fin n → ℝ) × (Fin (n + 1) → X)) : JumpPath X :=
  ⟨n, p⟩

@[simp]
theorem jumpPathMk_eq (X : Type*) (n : ℕ) (p : (Fin n → ℝ) × (Fin (n + 1) → X)) :
    jumpPathMk X n p = ⟨n, p⟩ := by rfl

/-- Strictly increasing `n`-tuples of jump times in the open interval `(t₀, T)`. -/
def orderedJumpTimesOn (n : ℕ) (t₀ T : ℝ) : Set (Fin n → ℝ) :=
  {τ | (∀ k : Fin n, t₀ < τ k ∧ τ k < T) ∧ StrictMono τ}

/-- Strictly increasing `n`-tuples of jump times in `(0, T)`. -/
abbrev orderedJumpTimes (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) := orderedJumpTimesOn n 0 T

@[simp, grind =]
theorem mem_orderedJumpTimesOn {n : ℕ} {t₀ T : ℝ} {τ : Fin n → ℝ} :
    τ ∈ orderedJumpTimesOn n t₀ T ↔ (∀ k : Fin n, t₀ < τ k ∧ τ k < T) ∧ StrictMono τ := by rfl

@[simp]
theorem orderedJumpTimesOn_zero (t₀ T : ℝ) : orderedJumpTimesOn 0 t₀ T = Set.univ := by
  ext τ; simp [orderedJumpTimesOn, StrictMono]

theorem orderedJumpTimesOn_succ_eq_empty_of_le {n : ℕ} {t₀ T : ℝ} (hT : T ≤ t₀) :
    orderedJumpTimesOn (n + 1) t₀ T = ∅ := by
  ext τ; simp only [mem_orderedJumpTimesOn, mem_empty_iff_false, iff_false]
  exact fun ⟨hb, _⟩ ↦ by linarith [hb 0]

theorem isOpen_orderedJumpTimesOn (n : ℕ) (t₀ T : ℝ) : IsOpen (orderedJumpTimesOn n t₀ T) := by
  have h1 : IsOpen {τ : Fin n → ℝ | ∀ k : Fin n, t₀ < τ k ∧ τ k < T} := by
    rw [Set.ofPred_forall]; refine isOpen_iInter_of_finite fun k ↦ ?_
    change IsOpen ({τ : Fin n → ℝ | t₀ < τ k} ∩ {τ : Fin n → ℝ | τ k < T})
    exact (isOpen_lt continuous_const (continuous_apply k)).inter
      (isOpen_lt (continuous_apply k) continuous_const)
  have h2 : IsOpen {τ : Fin n → ℝ | StrictMono τ} := by
    have heq : {τ : Fin n → ℝ | StrictMono τ} =
        ⋂ i : Fin n, ⋂ j : {j : Fin n // i < j}, {τ : Fin n → ℝ | τ i < τ j.1} := by
      ext τ; simp only [mem_ofPred_eq, StrictMono, mem_iInter, Subtype.forall]
    rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (continuous_apply i) (continuous_apply j.1)
  exact h1.inter h2

theorem measurableSet_orderedJumpTimesOn (n : ℕ) (t₀ T : ℝ) :
    MeasurableSet (orderedJumpTimesOn n t₀ T) := (isOpen_orderedJumpTimesOn n t₀ T).measurableSet

/-- Count of jump times in `τ` that have occurred at or before time `s`. -/
def jumpCountAt {n : ℕ} (τ : Fin n → ℝ) (s : ℝ) : ℕ := ∑ k : Fin n, (Set.Ici (τ k)).indicator 1 s

/-- Count of jump times in `τ` that have occurred strictly before time `s`. -/
def jumpStrictCountAt {n : ℕ} (τ : Fin n → ℝ) (s : ℝ) : ℕ :=
  ∑ k : Fin n, (Set.Ioi (τ k)).indicator 1 s

theorem jumpCountAt_lt_succ {n : ℕ} (τ : Fin n → ℝ) (s : ℝ) : jumpCountAt τ s < n + 1 := by
  have hle : jumpCountAt τ s ≤ ∑ _k : Fin n, 1 := Finset.sum_le_sum fun k _ ↦ by
    by_cases hk : s ∈ Set.Ici (τ k) <;> simp [hk]
  simpa using Nat.lt_succ_of_le hle

theorem jumpStrictCountAt_lt_succ {n : ℕ} (τ : Fin n → ℝ) (s : ℝ) :
    jumpStrictCountAt τ s < n + 1 := by
  have hle : jumpStrictCountAt τ s ≤ ∑ _k : Fin n, 1 := Finset.sum_le_sum fun k _ ↦ by
    by_cases hk : s ∈ Set.Ioi (τ k) <;> simp [hk]
  simpa using Nat.lt_succ_of_le hle

/-- Right-continuous piecewise-constant state `X_s` of a jump trajectory `γ` at time `s`. -/
def pathStateAt {X : Type*} (γ : JumpPath X) (s : ℝ) : X :=
  γ.2.2 ⟨jumpCountAt γ.2.1 s, jumpCountAt_lt_succ γ.2.1 s⟩

/-- Left-limit state `X_{s-}` of a jump trajectory `γ` at time `s`. -/
def pathLeftStateAt {X : Type*} (γ : JumpPath X) (s : ℝ) : X :=
  γ.2.2 ⟨jumpStrictCountAt γ.2.1 s, jumpStrictCountAt_lt_succ γ.2.1 s⟩

theorem pathStateAt_def {X : Type*} (γ : JumpPath X) (s : ℝ) :
    pathStateAt γ s = γ.2.2 ⟨jumpCountAt γ.2.1 s, jumpCountAt_lt_succ γ.2.1 s⟩ := by rfl

theorem pathLeftStateAt_def {X : Type*} (γ : JumpPath X) (s : ℝ) :
    pathLeftStateAt γ s =
      γ.2.2 ⟨jumpStrictCountAt γ.2.1 s, jumpStrictCountAt_lt_succ γ.2.1 s⟩ := by rfl

@[simp] theorem jumpCountAt_zero_jumps (τ : Fin 0 → ℝ) (s : ℝ) : jumpCountAt τ s = 0 := by
  simp [jumpCountAt]
@[simp] theorem pathStateAt_zero_jumps {X : Type*} (τ : Fin 0 → ℝ) (xs : Fin 1 → X) (s : ℝ) :
    pathStateAt ⟨0, (τ, xs)⟩ s = xs 0 := by simp [pathStateAt]

theorem jumpCountAt_eq_zero_of_forall_gt {n : ℕ} {τ : Fin n → ℝ} {s : ℝ}
    (h : ∀ k : Fin n, s < τ k) : jumpCountAt τ s = 0 :=
  Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (by simpa using h k) _

theorem jumpCountAt_eq_of_forall_le {n : ℕ} {τ : Fin n → ℝ} {s : ℝ}
    (h : ∀ k : Fin n, τ k ≤ s) : jumpCountAt τ s = n := by
  have heq : ∀ k : Fin n, (Set.Ici (τ k)).indicator (1 : ℝ → ℕ) s = 1 :=
    fun k ↦ Set.indicator_of_mem (show s ∈ Set.Ici (τ k) from h k) _
  simp [jumpCountAt, heq]

theorem pathStateAt_of_le_start {X : Type*} {n : ℕ} {t₀ T s : ℝ} {τ : Fin n → ℝ}
    (xs : Fin (n + 1) → X) (hτ : τ ∈ orderedJumpTimesOn n t₀ T) (hs : s ≤ t₀) :
    pathStateAt ⟨n, (τ, xs)⟩ s = xs 0 := by
  simp [pathStateAt, jumpCountAt_eq_zero_of_forall_gt fun k ↦ lt_of_le_of_lt hs (hτ.1 k).1]

theorem pathStateAt_start {X : Type*} {n : ℕ} {t₀ T : ℝ} {τ : Fin n → ℝ}
    (xs : Fin (n + 1) → X) (hτ : τ ∈ orderedJumpTimesOn n t₀ T) :
    pathStateAt ⟨n, (τ, xs)⟩ t₀ = xs 0 := pathStateAt_of_le_start xs hτ le_rfl

theorem pathStateAt_of_end_le {X : Type*} {n : ℕ} {t₀ T s : ℝ} {τ : Fin n → ℝ}
    (xs : Fin (n + 1) → X) (hτ : τ ∈ orderedJumpTimesOn n t₀ T) (hs : T ≤ s) :
    pathStateAt ⟨n, (τ, xs)⟩ s = xs (Fin.last n) := by
  simp [pathStateAt, jumpCountAt_eq_of_forall_le fun k ↦ (hτ.1 k).2.le.trans hs, Fin.last]

theorem pathStateAt_end {X : Type*} {n : ℕ} {t₀ T : ℝ} {τ : Fin n → ℝ}
    (xs : Fin (n + 1) → X) (hτ : τ ∈ orderedJumpTimesOn n t₀ T) :
    pathStateAt ⟨n, (τ, xs)⟩ T = xs (Fin.last n) := pathStateAt_of_end_le xs hτ le_rfl

private theorem sum_indicator_lt_fin {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    (∑ j : Fin n, if j.1 < m then (1 : ℕ) else 0) = m := by
  rw [Finset.sum_boole, Nat.cast_id]
  have hmap : (Finset.univ.filter fun j : Fin n ↦ j.1 < m).image Fin.val = Finset.range m := by
    ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨j, hj, hr⟩ ↦ hr ▸ hj, fun hr ↦ ⟨⟨r, lt_of_lt_of_le hr hm⟩, hr, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap, Finset.card_range]

theorem pathStateAt_jumpTime {X : Type*} {n : ℕ} {τ : Fin n → ℝ} (xs : Fin (n + 1) → X)
    (hmono : StrictMono τ) (k : Fin n) : pathStateAt ⟨n, (τ, xs)⟩ (τ k) = xs k.succ := by
  have hcongr : jumpCountAt τ (τ k) = ∑ j : Fin n, if j.1 < k.1 + 1 then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hjk : j ≤ k
      · simp [show τ k ∈ Set.Ici (τ j) from hmono.monotone hjk, Nat.lt_succ_of_le hjk]
      · simp [show τ k ∉ Set.Ici (τ j) from not_le.2 (hmono (lt_of_not_ge hjk)),
          show ¬ j.1 < k.1 + 1 from fun hlt ↦ hjk (Nat.le_of_lt_succ hlt)]
  have hcard : jumpCountAt τ (τ k) = k.1 + 1 := by rw [hcongr, sum_indicator_lt_fin (k.1 + 1) k.2]
  simp [pathStateAt, hcard, Fin.succ]

theorem pathLeftStateAt_jumpTime {X : Type*} {n : ℕ} {τ : Fin n → ℝ} (xs : Fin (n + 1) → X)
    (hmono : StrictMono τ) (k : Fin n) : pathLeftStateAt ⟨n, (τ, xs)⟩ (τ k) = xs k.castSucc := by
  have hcongr : jumpStrictCountAt τ (τ k) = ∑ j : Fin n, if j.1 < k.1 then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hjk : j < k
      · simp [show τ k ∈ Set.Ioi (τ j) from hmono hjk, show j.1 < k.1 from hjk]
      · simp [show τ k ∉ Set.Ioi (τ j) from not_lt.2 (hmono.monotone (le_of_not_gt hjk)),
          show ¬ j.1 < k.1 from hjk]
  have hcard : jumpStrictCountAt τ (τ k) = k.1 := by rw [hcongr, sum_indicator_lt_fin k.1 k.2.le]
  have hfin : (⟨jumpStrictCountAt τ (τ k), jumpStrictCountAt_lt_succ τ (τ k)⟩ : Fin (n + 1)) =
      k.castSucc := Fin.ext (by simp [hcard])
  simpa [pathLeftStateAt] using congrArg xs hfin

/-- Partition endpoints `t₀ = τ_0 < τ_1 < ... < τ_n < τ_{n+1} = T` on `[t₀, T]`. -/
def jumpEndpoint (t₀ T : ℝ) {n : ℕ} (τ : Fin n → ℝ) (j : Fin (n + 2)) : ℝ :=
  if j.1 = 0 then t₀ else if h : j.1 - 1 < n then τ ⟨j.1 - 1, h⟩ else T

@[simp] theorem jumpEndpoint_zero (t₀ T : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    jumpEndpoint t₀ T τ 0 = t₀ := by simp [jumpEndpoint]

@[simp] theorem jumpEndpoint_last (t₀ T : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    jumpEndpoint t₀ T τ (Fin.last (n + 1)) = T := by simp [jumpEndpoint]

@[simp] theorem jumpEndpoint_castSucc_succ (t₀ T : ℝ) {n : ℕ} (τ : Fin n → ℝ) (k : Fin n) :
    jumpEndpoint t₀ T τ k.castSucc.succ = τ k := by simp [jumpEndpoint, k.2]

theorem jumpEndpoint_le_succ {n : ℕ} {t₀ T : ℝ} {τ : Fin n → ℝ} (ht₀T : t₀ ≤ T)
    (hτ : τ ∈ orderedJumpTimesOn n t₀ T) (j : Fin (n + 1)) :
    jumpEndpoint t₀ T τ j.castSucc ≤ jumpEndpoint t₀ T τ j.succ := by
  rcases eq_or_ne j.1 0 with hj0 | hj0
  · have hj : j = 0 := Fin.ext hj0; subst hj
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [jumpEndpoint] using ht₀T
    · simpa [jumpEndpoint, hn] using (hτ.1 ⟨0, hn⟩).1.le
  · have hlt1 : j.1 - 1 < n := by omega
    by_cases hlt2 : j.1 < n
    · have hstep : (⟨j.1 - 1, hlt1⟩ : Fin n) < ⟨j.1, hlt2⟩ := Fin.lt_def.2 (by dsimp; omega)
      simp only [jumpEndpoint, Fin.val_castSucc, hj0, ↓reduceIte, hlt1, ↓reduceDIte, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, hlt2]
      exact (hτ.2 hstep).le
    · simp only [jumpEndpoint, Fin.val_castSucc, hj0, ↓reduceIte, hlt1, ↓reduceDIte, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, hlt2]
      exact (hτ.1 ⟨j.1 - 1, hlt1⟩).2.le

theorem monotone_jumpEndpoint {n : ℕ} {t₀ T : ℝ} {τ : Fin n → ℝ} (ht₀T : t₀ ≤ T)
    (hτ : τ ∈ orderedJumpTimesOn n t₀ T) : Monotone (jumpEndpoint t₀ T τ) :=
  Fin.monotone_iff_le_succ.2 fun j ↦ jumpEndpoint_le_succ ht₀T hτ j

theorem pathStateAt_eq_on_interJump {X : Type*} {n : ℕ} {t₀ T : ℝ} {τ : Fin n → ℝ}
    (xs : Fin (n + 1) → X) (hτ : τ ∈ orderedJumpTimesOn n t₀ T) (j : Fin (n + 1))
    {s : ℝ} (hs : s ∈ Set.Ico (jumpEndpoint t₀ T τ j.castSucc) (jumpEndpoint t₀ T τ j.succ)) :
    pathStateAt ⟨n, (τ, xs)⟩ s = xs j := by
  have hcongr : jumpCountAt τ s = ∑ k : Fin n, if k.1 < j.1 then 1 else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      by_cases hkj : k.1 < j.1
      · have hj0 : j.1 ≠ 0 := by omega
        have hlt1 : j.1 - 1 < n := by omega
        have hle1 : τ k ≤ τ ⟨j.1 - 1, hlt1⟩ :=
          hτ.2.monotone (Fin.le_iff_val_le_val.2 (by dsimp; omega))
        have hj_eq : jumpEndpoint t₀ T τ j.castSucc = τ ⟨j.1 - 1, hlt1⟩ := by
          simp [jumpEndpoint, hj0, hlt1]
        simp [show s ∈ Set.Ici (τ k) from hle1.trans (hj_eq ▸ hs.1), hkj]
      · have hjk : j.1 ≤ k.1 := Nat.le_of_not_lt hkj
        have hlt_s : s < τ k := by
          by_cases hjn : j.1 < n
          · have hj_eq : jumpEndpoint t₀ T τ j.succ = τ ⟨j.1, hjn⟩ := by simp [jumpEndpoint, hjn]
            exact lt_of_lt_of_le (hj_eq ▸ hs.2) (hτ.2.monotone (Fin.le_iff_val_le_val.2 hjk))
          · omega
        simp [show s ∉ Set.Ici (τ k) from not_le.2 hlt_s, hkj]
  have hcard : jumpCountAt τ s = j.1 := by
    rw [hcongr, sum_indicator_lt_fin j.1 (Nat.le_of_lt_succ j.2)]
  simp [pathStateAt, hcard]

/-- Piecewise decomposition of the integral of `s ↦ g s (pathStateAt γ s)` across the `n + 1`
inter-jump intervals of an ordered jump trajectory. -/
theorem integral_pathStateAt_eq_sum {X : Type*} {n : ℕ} {t₀ T : ℝ} {τ : Fin n → ℝ}
    (xs : Fin (n + 1) → X) (ht₀T : t₀ ≤ T) (hτ : τ ∈ orderedJumpTimesOn n t₀ T)
    {g : ℝ → X → ℝ} (hg : ∀ x, IntervalIntegrable (fun s ↦ g s x) volume t₀ T) :
    ∫ s in t₀..T, g s (pathStateAt ⟨n, (τ, xs)⟩ s) =
      ∑ j : Fin (n + 1),
        ∫ s in jumpEndpoint t₀ T τ j.castSucc..jumpEndpoint t₀ T τ j.succ, g s (xs j) := by
  have hmono := monotone_jumpEndpoint ht₀T hτ
  have hend (j : Fin (n + 2)) : jumpEndpoint t₀ T τ j ∈ Set.uIcc t₀ T := by
    rw [Set.uIcc_of_le ht₀T]
    exact ⟨by simpa using hmono (Fin.zero_le j), by simpa using hmono (Fin.le_last j)⟩
  have hae (j : Fin (n + 1)) :
      (fun s ↦ g s (pathStateAt ⟨n, (τ, xs)⟩ s)) =ᵐ[volume.restrict
          (Set.uIoc (jumpEndpoint t₀ T τ j.castSucc) (jumpEndpoint t₀ T τ j.succ))]
        (fun s ↦ g s (xs j)) := by
    rw [Set.uIoc_of_le (jumpEndpoint_le_succ ht₀T hτ j)]
    refine Filter.eventuallyEq_of_mem (s := Set.Ioo (jumpEndpoint t₀ T τ j.castSucc)
        (jumpEndpoint t₀ T τ j.succ)) ?_ fun s hs ↦
          congrArg (g s) (pathStateAt_eq_on_interJump xs hτ j ⟨hs.1.le, hs.2⟩)
    rw [mem_ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    refine measure_mono_null (t := {jumpEndpoint t₀ T τ j.succ}) (fun s ⟨hsc, hsI⟩ ↦ ?_)
      Real.volume_singleton
    simp only [mem_compl_iff, mem_Ioo, not_and, not_lt] at hsc
    exact mem_singleton_iff.2 (le_antisymm hsI.2 (hsc hsI.1))
  let a : ℕ → ℝ := fun k ↦ if hk : k < n + 2 then jumpEndpoint t₀ T τ ⟨k, hk⟩ else T
  have ha_step (j : Fin (n + 1)) :
      IntervalIntegrable (fun s ↦ g s (pathStateAt ⟨n, (τ, xs)⟩ s)) volume
        (jumpEndpoint t₀ T τ j.castSucc) (jumpEndpoint t₀ T τ j.succ) :=
    ((hg (xs j)).mono_set (Set.uIcc_subset_uIcc (hend j.castSucc) (hend j.succ))).congr_ae
      (hae j).symm
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun s ↦ g s (pathStateAt ⟨n, (τ, xs)⟩ s)) (μ := volume) (a := a) (n := n + 1)
    fun k hk ↦ by
      have hk1 : k < n + 2 := Nat.lt_succ_of_lt hk
      have hk2 : k + 1 < n + 2 := Nat.succ_lt_succ hk
      simp only [a, hk1, hk2, ↓reduceDIte]; exact ha_step ⟨k, hk⟩
  have ha0 : a 0 = t₀ := by simp [a]
  have han : a (n + 1) = T := by
    have hlt : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
    simp only [a, hlt, ↓reduceDIte, show (⟨n + 1, hlt⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
      jumpEndpoint_last]
  conv_lhs => rw [← ha0, ← han, ← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj1 : j.1 < n + 2 := lt_trans j.2 (Nat.lt_succ_self _)
  have hj2 : j.1 + 1 < n + 2 := Nat.succ_lt_succ j.2
  simp only [a, hj1, hj2, ↓reduceDIte]
  exact intervalIntegral.integral_congr_ae_restrict (hae j)

/-! ### Measurability of trajectory evaluation and time integrals -/

theorem measurable_sigma_mk_jumpPath {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (jumpPathMk X n) := by
  intro s hs; rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf] at hs; exact hs n

private theorem measurable_jumpPath_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : JumpPath X → Y} :
    Measurable f ↔ ∀ n, Measurable (fun p : (Fin n → ℝ) × (Fin (n + 1) → X) ↦ f ⟨n, p⟩) := by
  refine ⟨fun hf n ↦ hf.comp (measurable_sigma_mk_jumpPath n), fun hf s hs ↦ ?_⟩
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]; exact fun n ↦ hf n hs

theorem measurable_fst_jumpPath {X : Type*} [MeasurableSpace X] :
    Measurable (Sigma.fst : JumpPath X → ℕ) :=
  measurable_jumpPath_iff.2 fun _ ↦ measurable_const

private theorem measurable_jumpCountAt_uncurry (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ jumpCountAt p.1 p.2) := by
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ jumpCountAt p.1 p.2) =
      fun p ↦ ∑ k : Fin n, {q : (Fin n → ℝ) × ℝ | q.1 k ≤ q.2}.indicator 1 p := by
    ext p; simp only [jumpCountAt]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : p.1 k ≤ p.2 <;> simp [h]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.indicator
    (isClosed_le ((continuous_apply k).comp continuous_fst) continuous_snd).measurableSet

theorem measurable_pathStateAt_uncurry {X : Type*} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] : Measurable (fun p : JumpPath X × ℝ ↦ pathStateAt p.1 p.2) := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · have : IsEmpty (JumpPath X × ℝ) := ⟨fun p ↦ hE.false (p.1.2.2 0)⟩
    exact measurable_of_subsingleton_codomain _
  · obtain ⟨x₀⟩ := hNE
    let proj (n : ℕ) (γ : JumpPath X) : (Fin n → ℝ) × (Fin (n + 1) → X) :=
      if h : γ.1 = n then h ▸ γ.2 else (0, fun _ ↦ x₀)
    have hproj (n : ℕ) : Measurable (proj n) := by
      rw [measurable_jumpPath_iff]; intro k
      by_cases hkn : k = n
      · subst hkn
        rw [show (fun p : (Fin k → ℝ) × (Fin (k + 1) → X) ↦ proj k ⟨k, p⟩) = id from
          funext fun p ↦ by simp [proj]]
        exact measurable_id
      · simp only [proj, hkn, ↓reduceDIte]; exact measurable_const
    have hfiber (n : ℕ) :
        Measurable (fun q : ((Fin n → ℝ) × (Fin (n + 1) → X)) × ℝ ↦ pathStateAt ⟨n, q.1⟩ q.2) := by
      let idx : ((Fin n → ℝ) × (Fin (n + 1) → X)) × ℝ → Fin (n + 1) :=
        fun q ↦ ⟨jumpCountAt q.1.1 q.2, jumpCountAt_lt_succ q.1.1 q.2⟩
      have hidx : Measurable idx := by
        have hm : Measurable (fun q : ((Fin n → ℝ) × (Fin (n + 1) → X)) × ℝ ↦
            jumpCountAt q.1.1 q.2) :=
          (measurable_jumpCountAt_uncurry n).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        intro s _
        have hpre : idx ⁻¹' s = (fun q : ((Fin n → ℝ) × (Fin (n + 1) → X)) × ℝ ↦
            jumpCountAt q.1.1 q.2) ⁻¹' (Fin.val '' s) := by
          ext q; simp only [Set.mem_preimage, Set.mem_image, idx]
          refine ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨j, hj, hval⟩ ↦ ?_⟩
          rwa [show (⟨jumpCountAt q.1.1 q.2, jumpCountAt_lt_succ q.1.1 q.2⟩ : Fin (n + 1)) = j from
            Fin.ext hval.symm]
        rw [hpre]; exact hm (DiscreteMeasurableSpace.forall_measurableSet _)
      have heval : Measurable (fun r : (Fin (n + 1) → X) × Fin (n + 1) ↦ r.1 r.2) :=
        fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
      exact heval.comp ((measurable_snd.comp measurable_fst).prodMk hidx)
    intro s hs
    have hpre : (fun p : JumpPath X × ℝ ↦ pathStateAt p.1 p.2) ⁻¹' s =
        ⋃ n : ℕ, {p : JumpPath X × ℝ | p.1.1 = n} ∩
          ((fun p : JumpPath X × ℝ ↦ (proj n p.1, p.2)) ⁻¹'
            {q | pathStateAt ⟨n, q.1⟩ q.2 ∈ s}) := by
      ext ⟨⟨n, a⟩, t⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨n, rfl, by simpa [proj] using h⟩,
        fun ⟨k, hnk, hk⟩ ↦ by subst hnk; simpa [proj] using hk⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      ((measurable_fst_jumpPath.comp measurable_fst) (measurableSet_singleton n)).inter
        (((hproj n).comp measurable_fst |>.prodMk measurable_snd) (hfiber n hs))

theorem measurable_pathStateAt {X : Type*} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (t : ℝ) : Measurable (fun γ : JumpPath X ↦ pathStateAt γ t) :=
  measurable_pathStateAt_uncurry.comp (measurable_id.prodMk measurable_const)

theorem measurable_comp_pathStateAt {X : Type*} [Finite X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {g : ℝ → X → ℝ}
    (hg : ∀ x, Measurable (fun t ↦ g t x)) :
    Measurable (fun p : JumpPath X × ℝ ↦ g p.2 (pathStateAt p.1 p.2)) := by
  classical
  cases nonempty_fintype X
  have heq : (fun p : JumpPath X × ℝ ↦ g p.2 (pathStateAt p.1 p.2)) =
      fun p ↦ ∑ x : X,
        ({q : JumpPath X × ℝ | pathStateAt q.1 q.2 = x}).indicator 1 p * g p.2 x := by
    ext p
    have hterm (x : X) :
        ({q : JumpPath X × ℝ | pathStateAt q.1 q.2 = x}).indicator (1 : JumpPath X × ℝ → ℝ) p *
          g p.2 x = if pathStateAt p.1 p.2 = x then g p.2 x else 0 := by
      by_cases hx : pathStateAt p.1 p.2 = x <;> simp [hx]
    simp [hterm]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    (measurable_const.indicator
      (measurable_pathStateAt_uncurry (measurableSet_singleton x))).mul
      ((hg x).comp measurable_snd)

theorem measurable_intervalIntegral_pathStateAt {X : Type*} [Finite X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {g : ℝ → X → ℝ}
    (hg : ∀ x, Measurable (fun t ↦ g t x)) (t₀ T : ℝ) :
    Measurable (fun γ : JumpPath X ↦ ∫ t in t₀..T, g t (pathStateAt γ t)) := by
  have hsm := (measurable_comp_pathStateAt hg).stronglyMeasurable
  have h1 := (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc t₀ T))).measurable
  have h2 := (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc T t₀))).measurable
  simpa only [intervalIntegral] using h1.fun_sub h2

theorem measurable_edgeProd {X : Type*} [Countable X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {w : ℝ → X → X → ℝ}
    (hm : ∀ x y, Measurable (fun t ↦ w t x y)) :
    Measurable (fun γ : JumpPath X ↦
      ∏ k : Fin γ.1, w (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) := by
  intro t ht
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  intro n
  change MeasurableSet ((fun p : (Fin n → ℝ) × (Fin (n + 1) → X) ↦
    ∏ k : Fin n, w (p.1 k) (p.2 k.castSucc) (p.2 k.succ)) ⁻¹' t)
  refine (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun k _ s hs ↦ ?_) ht
  have hpre : (fun p : (Fin n → ℝ) × (Fin (n + 1) → X) ↦
      w (p.1 k) (p.2 k.castSucc) (p.2 k.succ)) ⁻¹' s =
      ⋃ xs : Fin (n + 1) → X,
        ((fun τ : Fin n → ℝ ↦ w (τ k) (xs k.castSucc) (xs k.succ)) ⁻¹' s) ×ˢ {xs} := by
    ext ⟨τ, xs⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun xs ↦
    (((hm (xs k.castSucc) (xs k.succ)).comp (measurable_pi_apply k)) hs).prod
      (DiscreteMeasurableSpace.forall_measurableSet {xs})

theorem measurable_edgeSum {X : Type*} [Countable X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {w : ℝ → X → X → ℝ}
    (hm : ∀ x y, Measurable (fun t ↦ w t x y)) :
    Measurable (fun γ : JumpPath X ↦
      ∑ k : Fin γ.1, w (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) := by
  intro t ht
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  intro n
  change MeasurableSet ((fun p : (Fin n → ℝ) × (Fin (n + 1) → X) ↦
    ∑ k : Fin n, w (p.1 k) (p.2 k.castSucc) (p.2 k.succ)) ⁻¹' t)
  refine (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun k _ s hs ↦ ?_) ht
  have hpre : (fun p : (Fin n → ℝ) × (Fin (n + 1) → X) ↦
      w (p.1 k) (p.2 k.castSucc) (p.2 k.succ)) ⁻¹' s =
      ⋃ xs : Fin (n + 1) → X,
        ((fun τ : Fin n → ℝ ↦ w (τ k) (xs k.castSucc) (xs k.succ)) ⁻¹' s) ×ˢ {xs} := by
    ext ⟨τ, xs⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun xs ↦
    (((hm (xs k.castSucc) (xs k.succ)).comp (measurable_pi_apply k)) hs).prod
      (DiscreteMeasurableSpace.forall_measurableSet {xs})

/-! ### Dominating base measure, path likelihood, and probability path law -/

/-- Valid jump state sequences of `n` jumps starting at `x₀` with no self-transitions. -/
def validJumpStatesFinset {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (n : ℕ) :
    Finset (Fin (n + 1) → X) :=
  Finset.univ.filter fun xs ↦ xs 0 = x₀ ∧ ∀ k : Fin n, xs k.castSucc ≠ xs k.succ

@[simp, grind =]
theorem mem_validJumpStatesFinset {X : Type*} [Fintype X] [DecidableEq X] {x₀ : X} {n : ℕ}
    {xs : Fin (n + 1) → X} :
    xs ∈ validJumpStatesFinset x₀ n ↔ xs 0 = x₀ ∧ ∀ k : Fin n, xs k.castSucc ≠ xs k.succ := by
  simp [validJumpStatesFinset]

@[simp]
theorem validJumpStatesFinset_zero {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    validJumpStatesFinset x₀ 0 = {fun _ ↦ x₀} := by
  ext xs; simp only [mem_validJumpStatesFinset, IsEmpty.forall_iff, and_true, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ congrFun h 0⟩

/-- Counting measure on valid `n`-jump state chains starting at `x₀`. -/
def jumpStateCountMeasure {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (x₀ : X) (n : ℕ) : Measure (Fin (n + 1) → X) :=
  ∑ xs ∈ validJumpStatesFinset x₀ n, Measure.dirac xs

instance instIsFiniteMeasureJumpStateCountMeasure {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (x₀ : X) (n : ℕ) : IsFiniteMeasure (jumpStateCountMeasure x₀ n) := by
  unfold jumpStateCountMeasure; infer_instance

theorem volume_orderedJumpTimesOn_lt_top (n : ℕ) (t₀ T : ℝ) :
    volume (orderedJumpTimesOn n t₀ T) < ∞ := by
  cases n with
  | zero => rw [orderedJumpTimesOn_zero, volume_pi, Measure.pi_univ]; simp
  | succ m =>
    by_cases hlt : t₀ < T
    · refine lt_of_le_of_lt (measure_mono (t := Set.univ.pi fun _ ↦ Set.Ioo t₀ T)
        fun τ hτ k _ ↦ hτ.1 k) ?_
      rw [volume_pi_pi]; simp [Real.volume_Ioo]
    · rw [orderedJumpTimesOn_succ_eq_empty_of_le (not_lt.1 hlt)]; simp

instance instIsFiniteMeasureRestrictOrderedJumpTimesOn (n : ℕ) (t₀ T : ℝ) :
    IsFiniteMeasure (volume.restrict (orderedJumpTimesOn n t₀ T)) :=
  ⟨by simpa using volume_orderedJumpTimesOn_lt_top n t₀ T⟩

/-- Fiber base measure on `n`-jump trajectories over `(t₀, T)` started at `x₀`. -/
def jumpFiberBaseMeasure {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (x₀ : X) (t₀ T : ℝ) (n : ℕ) : Measure ((Fin n → ℝ) × (Fin (n + 1) → X)) :=
  (volume.restrict (orderedJumpTimesOn n t₀ T)).prod (jumpStateCountMeasure x₀ n)

instance instIsFiniteMeasureJumpFiberBaseMeasure {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (x₀ : X) (t₀ T : ℝ) (n : ℕ) :
    IsFiniteMeasure (jumpFiberBaseMeasure x₀ t₀ T n) := by
  unfold jumpFiberBaseMeasure; infer_instance

/-- Dominating path-space base measure on `[t₀, T]` started at `x₀`. -/
def jumpBaseMeasureFrom {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (x₀ : X) (t₀ T : ℝ) : Measure (JumpPath X) :=
  Measure.sum fun n : ℕ ↦ (jumpFiberBaseMeasure x₀ t₀ T n).map (jumpPathMk X n)

/-- Dominating path-space base measure on `[0, T]` started at `x₀`. -/
abbrev jumpBaseMeasure {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (x₀ : X) (T : ℝ) : Measure (JumpPath X) := jumpBaseMeasureFrom x₀ 0 T

instance instSigmaFiniteJumpBaseMeasureFrom {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (x₀ : X) (t₀ T : ℝ) : SigmaFinite (jumpBaseMeasureFrom x₀ t₀ T) := by
  refine ⟨⟨{
    set := fun N ↦ {γ : JumpPath X | γ.1 ≤ N}
    set_mem := fun _ ↦ trivial
    finite := fun N ↦ by
      have hS : MeasurableSet {n : ℕ | n ≤ N} := DiscreteMeasurableSpace.forall_measurableSet _
      have hmeas : MeasurableSet {γ : JumpPath X | γ.1 ≤ N} := measurable_fst_jumpPath hS
      rw [jumpBaseMeasureFrom, Measure.sum_apply _ hmeas,
        tsum_eq_sum (s := Finset.range (N + 1)) fun n hn ↦ by
          rw [Measure.map_apply (measurable_sigma_mk_jumpPath n) hmeas]
          have hemp : jumpPathMk X n ⁻¹' {γ : JumpPath X | γ.1 ≤ N} = ∅ := by
            ext p; simp only [Finset.mem_range, not_lt] at hn
            simp only [jumpPathMk, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_le]; exact hn
          simp [hemp]]
      refine ENNReal.sum_lt_top.2 fun n _ ↦ ?_
      rw [Measure.map_apply (measurable_sigma_mk_jumpPath n) hmeas]
      exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)
    spanning := Set.iUnion_eq_univ_iff.2 fun γ ↦ ⟨γ.1, show γ.1 ≤ γ.1 from le_rfl⟩
  }⟩⟩

/-- Standing regularity assumptions on a non-homogeneous jump rate kernel `R` on `[0, T]`:
nonnegative horizon, measurable time dependence, nonnegativity, zero diagonal, and uniform bound. -/
structure IsBoundedJumpRate {X : Type*} (R : ℝ → X → X → ℝ) (T : ℝ) : Prop where
  nonneg_horizon : 0 ≤ T
  measurable_rate : ∀ x y, Measurable (fun t ↦ R t x y)
  rate_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x y, 0 ≤ R t x y
  diag_zero : ∀ t ∈ Set.Icc 0 T, ∀ x, R t x x = 0
  bounded : ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x y, R t x y ≤ M

/-- Total outgoing jump rate `Λ_t(x) = ∑ y, R_t(x, y)` at state `x` and time `t`. -/
def totalOutRate {X : Type*} [Fintype X] (R : ℝ → X → X → ℝ) (t : ℝ) (x : X) : ℝ := ∑ y : X, R t x y

theorem totalOutRate_def {X : Type*} [Fintype X] (R : ℝ → X → X → ℝ) (t : ℝ) (x : X) :
    totalOutRate R t x = ∑ y : X, R t x y := by rfl

theorem totalOutRate_eq_sum_erase {X : Type*} [Fintype X] [DecidableEq X]
    {R : ℝ → X → X → ℝ} {T : ℝ} (hR : IsBoundedJumpRate R T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x : X) :
    totalOutRate R t x = ∑ y ∈ Finset.univ.erase x, R t x y := by
  rw [totalOutRate, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hR.diag_zero t ht x, zero_add]

theorem totalOutRate_nonneg {X : Type*} [Fintype X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : X) :
    0 ≤ totalOutRate R t x := Finset.sum_nonneg fun y _ ↦ hR.rate_nonneg t ht x y

theorem measurable_totalOutRate {X : Type*} [Fintype X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) (x : X) : Measurable (fun t ↦ totalOutRate R t x) :=
  Finset.measurable_sum Finset.univ fun y _ ↦ hR.measurable_rate x y

theorem intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} {T B a b : ℝ}
    (hm : Measurable g) (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (hB : ∀ t ∈ Set.Icc 0 T, |g t| ≤ B) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (integrableOn_const (C := B) measure_Ioc_lt_top.ne)
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  exact hB t (Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc ht))

theorem intervalIntegrable_rate {X : Type*} {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (x y : X) : IntervalIntegrable (fun t ↦ R t x y) volume a b := by
  obtain ⟨M, _, hM⟩ := hR.bounded
  exact intervalIntegrable_of_measurable_bounded (hR.measurable_rate x y) ha hb fun t ht ↦ by
    rw [abs_of_nonneg (hR.rate_nonneg t ht x y)]; exact hM t ht x y

theorem intervalIntegrable_totalOutRate {X : Type*} [Fintype X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (x : X) : IntervalIntegrable (fun t ↦ totalOutRate R t x) volume a b :=
  (IntervalIntegrable.sum (Finset.univ : Finset X)
    fun y _ ↦ intervalIntegrable_rate hR ha hb x y).congr (fun t _ ↦ by simp [totalOutRate_def])

/-- Path likelihood `𝓛_R` on `[t₀, T]` with respect to `jumpBaseMeasureFrom`, combining the
product of jump intensities at jump times and the exponential survival factor. -/
def pathLikelihoodFrom {X : Type*} [Fintype X] (R : ℝ → X → X → ℝ) (t₀ T : ℝ)
    (γ : JumpPath X) : ℝ :=
  (∏ k : Fin γ.1, R (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) *
    Real.exp (- ∫ t in t₀..T, totalOutRate R t (pathStateAt γ t))

/-- Path likelihood `𝓛_R` on `[0, T]` with respect to `jumpBaseMeasure`. -/
abbrev pathLikelihood {X : Type*} [Fintype X] (R : ℝ → X → X → ℝ) (T : ℝ) (γ : JumpPath X) : ℝ :=
  pathLikelihoodFrom R 0 T γ

theorem pathLikelihoodFrom_def {X : Type*} [Fintype X] (R : ℝ → X → X → ℝ) (t₀ T : ℝ)
    (γ : JumpPath X) :
    pathLikelihoodFrom R t₀ T γ =
      (∏ k : Fin γ.1, R (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) *
        Real.exp (- ∫ t in t₀..T, totalOutRate R t (pathStateAt γ t)) := by rfl

theorem pathLikelihood_def {X : Type*} [Fintype X] (R : ℝ → X → X → ℝ) (T : ℝ)
    (γ : JumpPath X) :
    pathLikelihood R T γ = pathLikelihoodFrom R 0 T γ := by rfl

theorem measurable_pathLikelihoodFrom {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R : ℝ → X → X → ℝ}
    (hm : ∀ x y, Measurable (fun t ↦ R t x y)) (t₀ T' : ℝ) :
    Measurable (pathLikelihoodFrom R t₀ T') :=
  (measurable_edgeProd hm).mul (measurable_intervalIntegral_pathStateAt
    (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦ hm x y) t₀ T').neg.exp

theorem pathLikelihoodFrom_nonneg {X : Type*} [Fintype X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {n : ℕ} {τ : Fin n → ℝ}
    (hτ : τ ∈ orderedJumpTimesOn n t₀ T) (xs : Fin (n + 1) → X) :
    0 ≤ pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩ :=
  mul_nonneg (Finset.prod_nonneg fun k _ ↦
    hR.rate_nonneg (τ k) ⟨ht₀.1.trans (hτ.1 k).1.le, (hτ.1 k).2.le⟩ _ _) (Real.exp_pos _).le

/-- Path law on `[t₀, T]` started from `x₀` at time `t₀` under jump rate kernel `R`. -/
def jumpPathLawFrom {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R : ℝ → X → X → ℝ) (x₀ : X) (t₀ T : ℝ) : Measure (JumpPath X) :=
  (jumpBaseMeasureFrom x₀ t₀ T).withDensity fun γ ↦ ENNReal.ofReal (pathLikelihoodFrom R t₀ T γ)

/-- Path law `ℙ_R` on `[0, T]` started from `x₀` under jump rate kernel `R`. -/
abbrev jumpPathLaw {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R : ℝ → X → X → ℝ) (x₀ : X) (T : ℝ) : Measure (JumpPath X) := jumpPathLawFrom R x₀ 0 T

theorem jumpPathLawFrom_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R : ℝ → X → X → ℝ) (x₀ : X) (t₀ T : ℝ) :
    jumpPathLawFrom R x₀ t₀ T =
      (jumpBaseMeasureFrom x₀ t₀ T).withDensity
        (fun γ ↦ ENNReal.ofReal (pathLikelihoodFrom R t₀ T γ)) := by rfl

theorem jumpPathLaw_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R : ℝ → X → X → ℝ) (x₀ : X) (T : ℝ) :
    jumpPathLaw R x₀ T = jumpPathLawFrom R x₀ 0 T := by rfl

/-! ### Duhamel–Picard fiber recursion, simplex volume, and total probability mass 1 -/

theorem continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun a ↦ ∑ i ∈ I, f i a) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i J hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i J)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem fin_prod_le_pow {n : ℕ} {f : Fin n → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hf0 : ∀ k, 0 ≤ f k) (hfM : ∀ k, f k ≤ M) : (∏ k : Fin n, f k) ≤ M ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hfM 0) (ih (fun k ↦ hf0 k.succ) (fun k ↦ hfM k.succ))
      (Finset.prod_nonneg fun k _ ↦ hf0 k.succ) hM0

theorem pathLikelihoodFrom_le_pow {X : Type*} [Fintype X] {R : ℝ → X → X → ℝ} {T M : ℝ}
    (hR : IsBoundedJumpRate R T) (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Set.Icc 0 T, ∀ x y, R t x y ≤ M) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    {n : ℕ} {τ : Fin n → ℝ} (hτ : τ ∈ orderedJumpTimesOn n t₀ T) (xs : Fin (n + 1) → X) :
    pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩ ≤ M ^ n := by
  have hprod := fin_prod_le_pow hM0
    (fun k ↦ hR.rate_nonneg (τ k) ⟨ht₀.1.trans (hτ.1 k).1.le, (hτ.1 k).2.le⟩ (xs k.castSucc)
      (xs k.succ))
    (fun k ↦ hM (τ k) ⟨ht₀.1.trans (hτ.1 k).1.le, (hτ.1 k).2.le⟩ (xs k.castSucc) (xs k.succ))
  have hint_nonneg : 0 ≤ ∫ t in t₀..T, totalOutRate R t (pathStateAt ⟨n, (τ, xs)⟩ t) := by
    rw [integral_pathStateAt_eq_sum xs ht₀.2 hτ (fun x ↦
      intervalIntegrable_totalOutRate hR ht₀ ⟨hR.nonneg_horizon, le_rfl⟩ x)]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hmono := monotone_jumpEndpoint ht₀.2 hτ
    have h0 : t₀ ≤ jumpEndpoint t₀ T τ j.castSucc := by simpa using hmono (Fin.zero_le j.castSucc)
    have h1 : jumpEndpoint t₀ T τ j.succ ≤ T := by simpa using hmono (Fin.le_last j.succ)
    exact intervalIntegral.integral_nonneg (jumpEndpoint_le_succ ht₀.2 hτ j) fun s hs ↦
      totalOutRate_nonneg hR ⟨ht₀.1.trans (h0.trans hs.1), hs.2.trans h1⟩ _
  have hexp : Real.exp (- ∫ t in t₀..T, totalOutRate R t (pathStateAt ⟨n, (τ, xs)⟩ t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  calc pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩
      ≤ (∏ k : Fin n, R (τ k) (xs k.castSucc) (xs k.succ)) * 1 :=
        mul_le_mul_of_nonneg_left hexp (Finset.prod_nonneg fun k _ ↦
          hR.rate_nonneg (τ k) ⟨ht₀.1.trans (hτ.1 k).1.le, (hτ.1 k).2.le⟩ _ _)
    _ ≤ M ^ n := by linarith

private theorem cons_mem_orderedJumpTimesOn_iff {n : ℕ} {t₀ T t₁ : ℝ} {τ' : Fin n → ℝ} :
    Fin.cons t₁ τ' ∈ orderedJumpTimesOn (n + 1) t₀ T ↔
      t₁ ∈ Set.Ioo t₀ T ∧ τ' ∈ orderedJumpTimesOn n t₁ T := by
  constructor
  · rintro ⟨hb, hm⟩
    exact ⟨hb 0, ⟨fun k ↦ ⟨by simpa using hm (Fin.succ_pos k), (hb k.succ).2⟩,
      fun i j hij ↦ by simpa using hm (Fin.succ_lt_succ_iff.2 hij)⟩⟩
  · rintro ⟨ht₁, hb', hm'⟩
    refine ⟨Fin.cases ht₁ (fun k ↦ ⟨lt_trans ht₁.1 (hb' k).1, (hb' k).2⟩), fun i j hij ↦ ?_⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i hij
    · exact Fin.cases (fun h ↦ False.elim (lt_irrefl _ h)) (fun j' _ ↦ by simpa using (hb' j').1) j
    · exact Fin.cases (fun h ↦ False.elim (not_lt_of_gt (Fin.succ_pos i') h))
        (fun j' h ↦ by simpa using hm' (Fin.succ_lt_succ_iff.1 h)) j

private theorem jumpEndpoint_cons_succ {n : ℕ} (t₀ T t₁ : ℝ) (τ' : Fin n → ℝ) (i : Fin (n + 2)) :
    jumpEndpoint t₀ T (Fin.cons t₁ τ') i.succ = jumpEndpoint t₁ T τ' i := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · have hi : i = 0 := Fin.ext hi0; subst hi; simp [jumpEndpoint]
  · by_cases hlt : i.1 - 1 < n
    · have hlt' : i.1 < n + 1 := by omega
      have hsucc : (⟨i.1, hlt'⟩ : Fin (n + 1)) = (⟨i.1 - 1, hlt⟩ : Fin n).succ :=
        Fin.ext (by dsimp; omega)
      have hcons : (Fin.cons t₁ τ' : Fin (n + 1) → ℝ) ⟨i.1, hlt'⟩ = τ' ⟨i.1 - 1, hlt⟩ := by
        rw [hsucc, Fin.cons_succ]
      simp [jumpEndpoint, hi0, hlt, hlt', hcons]
    · have hnlt' : ¬ i.1 < n + 1 := by omega
      simp [jumpEndpoint, hi0, hlt, hnlt']

private theorem pathLikelihoodFrom_cons {X : Type*} [Fintype X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ∈ Set.Ioo t₀ T)
    {n : ℕ} {τ' : Fin n → ℝ} (hτ' : τ' ∈ orderedJumpTimesOn n t₁ T)
    (x : X) (xs' : Fin (n + 1) → X) :
    pathLikelihoodFrom R t₀ T ⟨n + 1, (Fin.cons t₁ τ', Fin.cons (α := fun _ ↦ X) x xs')⟩ =
      (Real.exp (- ∫ s in t₀..t₁, totalOutRate R s x) * R t₁ x (xs' 0)) *
        pathLikelihoodFrom R t₁ T ⟨n, (τ', xs')⟩ := by
  let xs : Fin (n + 2) → X := Fin.cons x xs'
  have ht₀T : t₀ ≤ T := (ht₁.1.trans ht₁.2).le
  have ht₁Icc : t₁ ∈ Set.Icc 0 T := ⟨ht₀.trans ht₁.1.le, ht₁.2.le⟩
  have hτ : Fin.cons t₁ τ' ∈ orderedJumpTimesOn (n + 1) t₀ T :=
    cons_mem_orderedJumpTimesOn_iff.2 ⟨ht₁, hτ'⟩
  have hint_eq : ∫ s in t₀..T, totalOutRate R s (pathStateAt ⟨n + 1, (Fin.cons t₁ τ', xs)⟩ s) =
      (∫ s in t₀..t₁, totalOutRate R s x) +
        ∫ s in t₁..T, totalOutRate R s (pathStateAt ⟨n, (τ', xs')⟩ s) := by
    rw [integral_pathStateAt_eq_sum xs ht₀T hτ
        (fun y ↦ intervalIntegrable_totalOutRate hR ⟨ht₀, ht₀T⟩ ⟨hR.nonneg_horizon, le_rfl⟩ y),
      integral_pathStateAt_eq_sum xs' ht₁.2.le hτ'
        (fun y ↦ intervalIntegrable_totalOutRate hR ht₁Icc ⟨hR.nonneg_horizon, le_rfl⟩ y),
      Fin.sum_univ_succ, show jumpEndpoint t₀ T (Fin.cons t₁ τ') (0 : Fin (n + 2)).castSucc = t₀ by
        simp [jumpEndpoint], jumpEndpoint_cons_succ, jumpEndpoint_zero, show xs 0 = x from rfl]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.castSucc_succ, jumpEndpoint_cons_succ, jumpEndpoint_cons_succ,
      show xs j.succ = xs' j from Fin.cons_succ (α := fun _ ↦ X) x xs' j]
  have hprod_eq :
      (∏ k : Fin (n + 1), R ((Fin.cons (α := fun _ ↦ ℝ) t₁ τ') k) (xs k.castSucc) (xs k.succ)) =
        R t₁ x (xs' 0) * ∏ j : Fin n, R (τ' j) (xs' j.castSucc) (xs' j.succ) := by
    rw [Fin.prod_univ_succ]; simp [xs, Fin.castSucc_succ]
  change pathLikelihoodFrom R t₀ T ⟨n + 1, (Fin.cons (α := fun _ ↦ ℝ) t₁ τ', xs)⟩ = _
  simp only [pathLikelihoodFrom_def, hint_eq, hprod_eq, neg_add, Real.exp_add]; ring

private theorem sum_validJumpStatesFinset_succ {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (n : ℕ) (F : (Fin (n + 2) → X) → ℝ) :
    ∑ xs ∈ validJumpStatesFinset x (n + 1), F xs =
      ∑ z ∈ Finset.univ.erase x, ∑ xs' ∈ validJumpStatesFinset z n,
        F (Fin.cons (α := fun _ ↦ X) x xs') := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun xs _ ↦ (⟨xs 1, Fin.tail xs⟩ : Σ _ : X, Fin (n + 1) → X)) ?_ ?_ ?_ ?_
  · intro xs hxs; rw [mem_validJumpStatesFinset] at hxs
    simp only [Finset.mem_sigma, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      mem_validJumpStatesFinset, Fin.tail]
    exact ⟨(hxs.1 ▸ hxs.2 0).symm, rfl, fun k ↦ by simpa [Fin.castSucc_succ] using hxs.2 k.succ⟩
  · intro xs₁ hxs₁ xs₂ hxs₂ heq
    have htail : Fin.tail xs₁ = Fin.tail xs₂ := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
    exact funext (Fin.cases
      (by rw [(mem_validJumpStatesFinset.1 hxs₁).1, (mem_validJumpStatesFinset.1 hxs₂).1])
      fun k ↦ congrFun htail k)
  · rintro ⟨z, xs'⟩ hz
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_validJumpStatesFinset] at hz
    refine ⟨Fin.cons (α := fun _ ↦ X) x xs', ?_,
      Sigma.ext (by simp [hz.2.1]) (heq_of_eq (Fin.tail_cons (α := fun _ ↦ X) x xs'))⟩
    rw [mem_validJumpStatesFinset]
    exact ⟨rfl, Fin.cases (by simpa [hz.2.1] using Ne.symm hz.1)
      fun k ↦ by simpa [Fin.castSucc_succ] using hz.2.2 k⟩
  · intro xs hxs
    have hx0 : xs 0 = x := (mem_validJumpStatesFinset.1 hxs).1
    rw [show Fin.cons (α := fun _ ↦ X) x (Fin.tail xs) = xs by rw [← hx0, Fin.cons_self_tail]]

private theorem integral_pow_sub_div_factorial {K s T : ℝ} (hsT : s ≤ T) (N : ℕ) :
    (∫ t₁ in Set.Ioo s T, K * ((K * (T - t₁)) ^ N / (N.factorial : ℝ))) =
      (K * (T - s)) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsT]
  let P : ℝ → ℝ := fun t₁ ↦ - ((K * (T - t₁)) ^ (N + 1) / ((N + 1).factorial : ℝ))
  have hderiv : ∀ t₁ ∈ Set.uIcc s T,
      HasDerivAt P (K * ((K * (T - t₁)) ^ N / (N.factorial : ℝ))) t₁ := by
    intro t₁ _
    have hd1 : HasDerivAt (fun u ↦ K * (T - u)) (-K) t₁ := by
      simpa using ((hasDerivAt_const t₁ T).sub (hasDerivAt_id t₁)).const_mul K
    have hd2 : HasDerivAt (fun u ↦ (K * (T - u)) ^ (N + 1))
        (((N + 1 : ℕ) : ℝ) * (K * (T - t₁)) ^ N * (-K)) t₁ := by simpa using hd1.fun_pow (N + 1)
    refine ((hd2.div_const ((N + 1).factorial : ℝ)).neg).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    have hfnz : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
    field_simp [hne, hfnz]
  have hintP : IntervalIntegrable
      (fun t₁ ↦ K * ((K * (T - t₁)) ^ N / (N.factorial : ℝ))) volume s T :=
    (continuous_const.mul (((continuous_const.mul
      (continuous_const.sub continuous_id)).pow N).div_const _)).intervalIntegrable s T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintP]
  simp [P, sub_self, zero_pow (Nat.succ_ne_zero N)]

theorem volume_real_orderedJumpTimesOn_eq (n : ℕ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T) :
    volume.real (orderedJumpTimesOn n t₀ T) = (T - t₀) ^ n / (n.factorial : ℝ) := by
  induction n generalizing t₀ with
  | zero => simp [Measure.real, volume_pi]
  | succ m ih =>
    let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have he : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have he_apply (p : ℝ × (Fin m → ℝ)) : e p = Fin.cons p.1 p.2 := by
      ext k; refine Fin.cases ?_ (fun j ↦ ?_) k <;>
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have h1_int : Integrable ((orderedJumpTimesOn (m + 1) t₀ T).indicator (fun _ ↦ (1 : ℝ)))
        volume := by
      rw [integrable_indicator_iff (measurableSet_orderedJumpTimesOn _ _ _)]
      exact integrableOn_const (volume_orderedJumpTimesOn_lt_top _ _ _).ne
    have hcomp_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        (orderedJumpTimesOn (m + 1) t₀ T).indicator (fun _ ↦ (1 : ℝ)) (e p))
        (volume.prod volume) :=
      (he.integrable_comp_emb e.measurableEmbedding).2 h1_int
    have hvol_eq : volume.real (orderedJumpTimesOn (m + 1) t₀ T) =
        ∫ τ, (orderedJumpTimesOn (m + 1) t₀ T).indicator (fun _ ↦ (1 : ℝ)) τ := by
      rw [integral_indicator (measurableSet_orderedJumpTimesOn _ _ _), setIntegral_const,
        smul_eq_mul, mul_one]
    rw [hvol_eq, ← he.integral_comp', MeasureTheory.integral_prod _ hcomp_int]
    have hslice : (fun t₁ : ℝ ↦ ∫ τ' : Fin m → ℝ,
        (orderedJumpTimesOn (m + 1) t₀ T).indicator (fun _ ↦ (1 : ℝ)) (e (t₁, τ'))) =
        (Set.Ioo t₀ T).indicator (fun t₁ ↦ (T - t₁) ^ m / (m.factorial : ℝ)) := by
      ext t₁
      by_cases ht₁ : t₁ ∈ Set.Ioo t₀ T
      · rw [Set.indicator_of_mem ht₁, ← ih ht₁.2.le]
        have hcongr : (fun τ' : Fin m → ℝ ↦
            (orderedJumpTimesOn (m + 1) t₀ T).indicator (fun _ ↦ (1 : ℝ)) (e (t₁, τ'))) =
            (orderedJumpTimesOn m t₁ T).indicator (fun _ ↦ (1 : ℝ)) := by
          ext τ'; rw [he_apply]
          by_cases hτ' : τ' ∈ orderedJumpTimesOn m t₁ T
          · simp [cons_mem_orderedJumpTimesOn_iff.2 ⟨ht₁, hτ'⟩, hτ']
          · simp [show Fin.cons t₁ τ' ∉ orderedJumpTimesOn (m + 1) t₀ T from
              fun hm ↦ hτ' (cons_mem_orderedJumpTimesOn_iff.1 hm).2, hτ']
        rw [hcongr, integral_indicator (measurableSet_orderedJumpTimesOn _ _ _), setIntegral_const,
          smul_eq_mul, mul_one]
      · rw [Set.indicator_of_notMem ht₁]
        have h0 : ∀ τ', (orderedJumpTimesOn (m + 1) t₀ T).indicator (fun _ ↦ (1 : ℝ))
            (e (t₁, τ')) = 0 := fun τ' ↦ by
          rw [he_apply]
          exact Set.indicator_of_notMem (fun hm ↦ ht₁ (cons_mem_orderedJumpTimesOn_iff.1 hm).1) _
        simp [h0]
    rw [hslice, integral_indicator measurableSet_Ioo]
    simpa using integral_pow_sub_div_factorial (K := 1) ht₀T m

/-- Weighted `n`-jump fiber integral over `[t₀, T]` started at `(x, t₀)` with terminal weight
`G`. -/
def fiberExpectation {X : Type*} [Fintype X] [DecidableEq X]
    (R : ℝ → X → X → ℝ) (G : X → ℝ) (n : ℕ) (x : X) (t₀ T : ℝ) : ℝ :=
  ∑ xs ∈ validJumpStatesFinset x n,
    ∫ τ in orderedJumpTimesOn n t₀ T, pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩ * G (xs (Fin.last n))

theorem fiberExpectation_succ_eq_zero_of_le {X : Type*} [Fintype X] [DecidableEq X]
    (R : ℝ → X → X → ℝ) (G : X → ℝ) (m : ℕ) (x : X) {t₀ T : ℝ} (hT : T ≤ t₀) :
    fiberExpectation R G (m + 1) x t₀ T = 0 := by
  simp [fiberExpectation, orderedJumpTimesOn_succ_eq_empty_of_le hT]

theorem fiberExpectation_zero {X : Type*} [Fintype X] [DecidableEq X]
    (R : ℝ → X → X → ℝ) (G : X → ℝ) (x : X) (t₀ T : ℝ) :
    fiberExpectation R G 0 x t₀ T = Real.exp (- ∫ s in t₀..T, totalOutRate R s x) * G x := by
  have hvol : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by simp [Measure.real, volume_pi]
  simp [fiberExpectation, pathLikelihoodFrom_def, Measure.restrict_univ, hvol]

theorem fiberExpectation_def {X : Type*} [Fintype X] [DecidableEq X]
    (R : ℝ → X → X → ℝ) (G : X → ℝ) (n : ℕ) (x : X) (t₀ T : ℝ) :
    fiberExpectation R G n x t₀ T =
      ∑ xs ∈ validJumpStatesFinset x n,
        ∫ τ in orderedJumpTimesOn n t₀ T, pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩ *
          G (xs (Fin.last n)) := by rfl

theorem fiberExpectation_succ {X : Type*} [Fintype X] [DecidableEq X]
    {R : ℝ → X → X → ℝ} {T : ℝ} (hR : IsBoundedJumpRate R T) (G : X → ℝ) (n : ℕ)
    (x : X) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    fiberExpectation R G (n + 1) x t₀ T =
      ∫ t₁ in Set.Ioo t₀ T,
        Real.exp (- ∫ s in t₀..t₁, totalOutRate R s x) *
          ∑ z ∈ Finset.univ.erase x, R t₁ x z * fiberExpectation R G n z t₁ T := by
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  obtain ⟨M, hM0, hM⟩ := hR.bounded
  rw [fiberExpectation, sum_validJumpStatesFinset_succ]
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he_apply (p : ℝ × (Fin n → ℝ)) : e p = Fin.cons p.1 p.2 := by
    ext k; refine Fin.cases ?_ (fun j ↦ ?_) k <;>
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  let inner (xs' : Fin (n + 1) → X) (t₁ : ℝ) : ℝ :=
    (Real.exp (- ∫ s in t₀..t₁, totalOutRate R s x) * R t₁ x (xs' 0)) *
      ∫ τ' in orderedJumpTimesOn n t₁ T,
        pathLikelihoodFrom R t₁ T ⟨n, (τ', xs')⟩ * G (xs' (Fin.last n))
  have hterm (xs' : Fin (n + 1) → X) :
      ((∫ τ in orderedJumpTimesOn (n + 1) t₀ T,
          pathLikelihoodFrom R t₀ T ⟨n + 1, (τ, Fin.cons (α := fun _ ↦ X) x xs')⟩ *
            G (Fin.cons (α := fun _ ↦ X) x xs' (Fin.last (n + 1)))) =
        ∫ t₁ in Set.Ioo t₀ T, inner xs' t₁) ∧
      IntegrableOn (inner xs') (Set.Ioo t₀ T) volume := by
    have hlast : Fin.cons (α := fun _ ↦ X) x xs' (Fin.last (n + 1)) = xs' (Fin.last n) :=
      Fin.cons_succ (α := fun _ ↦ X) x xs' (Fin.last n)
    let φ : (Fin (n + 1) → ℝ) → ℝ := fun τ ↦
      pathLikelihoodFrom R t₀ T ⟨n + 1, (τ, Fin.cons (α := fun _ ↦ X) x xs')⟩ * G (xs' (Fin.last n))
    have hφ_meas : Measurable φ :=
      ((measurable_pathLikelihoodFrom hR.measurable_rate t₀ T).comp
        ((measurable_sigma_mk_jumpPath (n + 1)).comp (measurable_id.prodMk measurable_const))).mul
        measurable_const
    have hφ_int : Integrable ((orderedJumpTimesOn (n + 1) t₀ T).indicator φ) volume := by
      rw [integrable_indicator_iff (measurableSet_orderedJumpTimesOn _ _ _)]
      refine Integrable.mono'
        (integrableOn_const (C := M ^ (n + 1) * |G (xs' (Fin.last n))|)
          (volume_orderedJumpTimesOn_lt_top _ _ _).ne) hφ_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderedJumpTimesOn _ _ _)] with τ hτ
      simp only [φ, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pathLikelihoodFrom_nonneg hR ht₀ hτ _)]
      exact mul_le_mul_of_nonneg_right (pathLikelihoodFrom_le_pow hR hM0 hM ht₀ hτ _) (abs_nonneg _)
    have hcomp_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        (orderedJumpTimesOn (n + 1) t₀ T).indicator φ (e p)) (volume.prod volume) :=
      (he.integrable_comp_emb e.measurableEmbedding).2 hφ_int
    have hslice_eq : (fun t₁ : ℝ ↦ ∫ τ' : Fin n → ℝ,
        (orderedJumpTimesOn (n + 1) t₀ T).indicator φ (e (t₁, τ'))) =
        (Set.Ioo t₀ T).indicator (inner xs') := by
      ext t₁
      by_cases ht₁ : t₁ ∈ Set.Ioo t₀ T
      · rw [Set.indicator_of_mem ht₁]
        simp only [inner, ← MeasureTheory.integral_const_mul,
          ← integral_indicator (measurableSet_orderedJumpTimesOn _ _ _)]
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun τ' ↦ ?_)
        dsimp only; rw [he_apply]
        by_cases hτ' : τ' ∈ orderedJumpTimesOn n t₁ T
        · rw [Set.indicator_of_mem (cons_mem_orderedJumpTimesOn_iff.2 ⟨ht₁, hτ'⟩),
            Set.indicator_of_mem hτ']
          simp only [φ, pathLikelihoodFrom_cons hR ht₀.1 ht₁ hτ' x xs', mul_assoc]
        · rw [Set.indicator_of_notMem (fun hm ↦ hτ' (cons_mem_orderedJumpTimesOn_iff.1 hm).2),
            Set.indicator_of_notMem hτ', mul_zero]
      · rw [Set.indicator_of_notMem ht₁]
        have hzero : ∀ τ', (orderedJumpTimesOn (n + 1) t₀ T).indicator φ (e (t₁, τ')) = 0 :=
          fun τ' ↦ by
            rw [he_apply]
            exact Set.indicator_of_notMem (fun hm ↦ ht₁ (cons_mem_orderedJumpTimesOn_iff.1 hm).1) _
        simp [hzero]
    have hint_ind : Integrable ((Set.Ioo t₀ T).indicator (inner xs')) volume :=
      hslice_eq ▸ hcomp_int.integral_prod_left
    refine ⟨?_, (integrable_indicator_iff measurableSet_Ioo).1 hint_ind⟩
    rw [hlast, ← integral_indicator (measurableSet_orderedJumpTimesOn _ _ _),
      ← he.integral_comp' (g := (orderedJumpTimesOn (n + 1) t₀ T).indicator φ),
      MeasureTheory.integral_prod _ hcomp_int, hslice_eq, integral_indicator measurableSet_Ioo]
  have hsum_inner (z : X) (t₁ : ℝ) : ∑ xs' ∈ validJumpStatesFinset z n, inner xs' t₁ =
      Real.exp (- ∫ s in t₀..t₁, totalOutRate R s x) *
        (R t₁ x z * fiberExpectation R G n z t₁ T) := by
    calc ∑ xs' ∈ validJumpStatesFinset z n, inner xs' t₁
        = ∑ xs' ∈ validJumpStatesFinset z n,
            (Real.exp (- ∫ s in t₀..t₁, totalOutRate R s x) * R t₁ x z) *
              ∫ τ' in orderedJumpTimesOn n t₁ T,
                pathLikelihoodFrom R t₁ T ⟨n, (τ', xs')⟩ * G (xs' (Fin.last n)) :=
          Finset.sum_congr rfl fun xs' hxs' ↦ by simp [inner, (mem_validJumpStatesFinset.1 hxs').1]
      _ = _ := by rw [← Finset.mul_sum, fiberExpectation, mul_assoc]
  have hsum_z (z : X) :
      (∑ xs' ∈ validJumpStatesFinset z n,
          ∫ τ in orderedJumpTimesOn (n + 1) t₀ T,
            pathLikelihoodFrom R t₀ T ⟨n + 1, (τ, Fin.cons (α := fun _ ↦ X) x xs')⟩ *
              G (Fin.cons (α := fun _ ↦ X) x xs' (Fin.last (n + 1)))) =
        ∫ t₁ in Set.Ioo t₀ T,
          Real.exp (- ∫ s in t₀..t₁, totalOutRate R s x) *
            (R t₁ x z * fiberExpectation R G n z t₁ T) := by
    simp_rw [fun xs' ↦ (hterm xs').1]
    rw [← integral_finsetSum _ fun xs' _ ↦ (hterm xs').2]
    exact setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ hsum_inner z t₁
  have hint_z (z : X) : IntegrableOn (fun t₁ ↦ Real.exp (- ∫ s in t₀..t₁, totalOutRate R s x) *
      (R t₁ x z * fiberExpectation R G n z t₁ T)) (Set.Ioo t₀ T) volume :=
    IntegrableOn.congr_fun (integrable_finsetSum' _ fun xs' _ ↦ (hterm xs').2)
      (fun t₁ _ ↦ by rw [Finset.sum_apply, hsum_inner z t₁]) measurableSet_Ioo
  simp_rw [hsum_z]
  rw [← integral_finsetSum _ fun z _ ↦ hint_z z]
  exact setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ (Finset.mul_sum _ _ _).symm

theorem fiberExpectation_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {R : ℝ → X → X → ℝ} {T : ℝ} (hR : IsBoundedJumpRate R T) {G : X → ℝ}
    (hG : ∀ y, 0 ≤ G y) (n : ℕ) (x : X) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    0 ≤ fiberExpectation R G n x t₀ T :=
  Finset.sum_nonneg fun xs _ ↦ setIntegral_nonneg (measurableSet_orderedJumpTimesOn n t₀ T)
    fun _ hτ ↦ mul_nonneg (pathLikelihoodFrom_nonneg hR ht₀ hτ xs) (hG _)

theorem integrableOn_weighted_erase_sum {X : Type*} [Fintype X] [DecidableEq X]
    {R : ℝ → X → X → ℝ} {T : ℝ} (hR : IsBoundedJumpRate R T) (y : X) {a : ℝ}
    (ha : a ∈ Set.Icc 0 T) {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Set.Icc a T)
    {g : X → ℝ → ℝ} (hg_cont : ∀ z, ContinuousOn (g z) (Set.Icc 0 T)) :
    IntegrableOn (fun t₁ ↦ Real.exp (- ∫ u in a..t₁, totalOutRate R u y) *
      ∑ z ∈ Finset.univ.erase y, R t₁ y z * g z t₁) s volume := by
  obtain ⟨M, hM0, hM⟩ := hR.bounded
  have hs_fin : volume s < ∞ := lt_of_le_of_lt (measure_mono hs_sub) measure_Icc_lt_top
  have hcont_exp : ContinuousOn
      (fun t₁ ↦ Real.exp (- ∫ u in a..t₁, totalOutRate R u y)) (Set.Icc a T) := by
    have hint : IntegrableOn (fun u ↦ totalOutRate R u y) (Set.uIcc a T) volume := by
      rw [Set.uIcc_of_le ha.2, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_totalOutRate hR ha ⟨hR.nonneg_horizon, le_rfl⟩ y).1
    have hp : ContinuousOn (fun t₁ ↦ ∫ u in a..t₁, totalOutRate R u y) (Set.Icc a T) := by
      simpa [Set.uIcc_of_le ha.2] using intervalIntegral.continuousOn_primitive_interval hint
    exact Real.continuous_exp.comp_continuousOn hp.neg
  have hsum : IntegrableOn
      (fun t₁ ↦ ∑ z ∈ Finset.univ.erase y,
        Real.exp (- ∫ u in a..t₁, totalOutRate R u y) * (R t₁ y z * g z t₁)) s volume := by
    refine integrable_finsetSum _ fun z _ ↦ ?_
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont z)
    have haesm : AEStronglyMeasurable
        (fun t₁ ↦ Real.exp (- ∫ u in a..t₁, totalOutRate R u y) * (R t₁ y z * g z t₁))
        (volume.restrict s) :=
      ((hcont_exp.mono hs_sub).aestronglyMeasurable hs_meas).mul
        (((hR.measurable_rate y z).aestronglyMeasurable).mul
          (((hg_cont z).mono (hs_sub.trans (Set.Icc_subset_Icc ha.1 le_rfl))).aestronglyMeasurable
            hs_meas))
    refine Integrable.mono' (integrableOn_const (C := M * max C 0) hs_fin.ne) haesm ?_
    filter_upwards [ae_restrict_mem hs_meas] with t₁ ht₁s
    have ht₁a : t₁ ∈ Set.Icc a T := hs_sub ht₁s
    have ht₁ : t₁ ∈ Set.Icc 0 T := ⟨ha.1.trans ht₁a.1, ht₁a.2⟩
    have hexp_le : Real.exp (- ∫ u in a..t₁, totalOutRate R u y) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 <| intervalIntegral.integral_nonneg ht₁a.1
        fun u hu ↦ totalOutRate_nonneg hR ⟨ha.1.trans hu.1, hu.2.trans ht₁a.2⟩ y)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (hR.rate_nonneg t₁ ht₁ y z)]
    have h1 : R t₁ y z * |g z t₁| ≤ M * max C 0 :=
      mul_le_mul (hM t₁ ht₁ y z) ((hC t₁ ht₁).trans (le_max_left _ _)) (abs_nonneg _) hM0
    calc Real.exp (- ∫ u in a..t₁, totalOutRate R u y) * (R t₁ y z * |g z t₁|)
        ≤ 1 * (M * max C 0) :=
          mul_le_mul hexp_le h1 (mul_nonneg (hR.rate_nonneg t₁ ht₁ y z) (abs_nonneg _)) zero_le_one
      _ = M * max C 0 := one_mul _
  exact IntegrableOn.congr_fun hsum (fun t₁ _ ↦ (Finset.mul_sum _ _ _).symm) hs_meas

theorem continuousOn_fiberExpectation {X : Type*} [Fintype X] [DecidableEq X]
    {R : ℝ → X → X → ℝ} {T : ℝ} (hR : IsBoundedJumpRate R T) (G : X → ℝ) (n : ℕ) (x : X) :
    ContinuousOn (fun t₀ ↦ fiberExpectation R G n x t₀ T) (Set.Icc 0 T) := by
  have hint_out (y : X) : IntegrableOn (fun u ↦ totalOutRate R u y) (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hR.nonneg_horizon, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_totalOutRate hR ⟨le_rfl, hR.nonneg_horizon⟩
      ⟨hR.nonneg_horizon, le_rfl⟩ y).1
  induction n generalizing x with
  | zero =>
    simp_rw [fiberExpectation_zero]
    have hprim : ContinuousOn (fun s ↦ ∫ u in s..T, totalOutRate R u x) (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hR.nonneg_horizon] using
        intervalIntegral.continuousOn_primitive_interval_left (hint_out x)
    exact (Real.continuous_exp.comp_continuousOn hprim.neg).mul continuousOn_const
  | succ m ih =>
    have hE : ContinuousOn (fun t₀ ↦ Real.exp (∫ s in 0..t₀, totalOutRate R s x))
        (Set.Icc 0 T) := by
      have hp : ContinuousOn (fun t₀ ↦ ∫ s in 0..t₀, totalOutRate R s x) (Set.Icc 0 T) := by
        simpa [Set.uIcc_of_le hR.nonneg_horizon] using
          intervalIntegral.continuousOn_primitive_interval (hint_out x)
      exact Real.continuous_exp.comp_continuousOn hp
    let K : ℝ → ℝ := fun t₁ ↦
      Real.exp (- ∫ s in 0..t₁, totalOutRate R s x) *
        ∑ z ∈ Finset.univ.erase x, R t₁ x z * fiberExpectation R G m z t₁ T
    have hK_int : IntegrableOn K (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hR.nonneg_horizon]
      exact integrableOn_weighted_erase_sum hR x ⟨le_rfl, hR.nonneg_horizon⟩
        measurableSet_Icc Set.Subset.rfl ih
    have hJ : ContinuousOn (fun t₀ ↦ ∫ t₁ in t₀..T, K t₁) (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hR.nonneg_horizon] using
        intervalIntegral.continuousOn_primitive_interval_left hK_int
    refine (hE.mul hJ).congr fun t₀ ht₀ ↦ ?_
    change fiberExpectation R G (m + 1) x t₀ T =
      Real.exp (∫ s in 0..t₀, totalOutRate R s x) * ∫ t₁ in t₀..T, K t₁
    rw [fiberExpectation_succ hR G m x ht₀, intervalIntegral.integral_of_le ht₀.2,
      integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_totalOutRate hR ⟨le_rfl, hR.nonneg_horizon⟩ ht₀ x)
      (intervalIntegrable_totalOutRate hR ht₀ ⟨ht₀.1.trans ht₁.1.le, ht₁.2.le⟩ x)
    have hexp_split : Real.exp (∫ s in 0..t₀, totalOutRate R s x) *
        Real.exp (- ∫ s in 0..t₁, totalOutRate R s x) =
        Real.exp (- ∫ s in t₀..t₁, totalOutRate R s x) := by
      rw [← Real.exp_add, ← hadj]; congr 1; ring
    simp only [K, ← mul_assoc, hexp_split]

private theorem absolutelyContinuousOnInterval_exp_comp {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (f t)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  let B := max C 0
  have hexp_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) Real.exp (Set.Icc (-B) B) := contDiff_exp.contDiffOn
  obtain ⟨L, hL⟩ := hexp_cd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hL.comp_absolutelyContinuousOnInterval (fun x hx ↦
    abs_le.1 ((Real.norm_eq_abs (f x) ▸ hC x hx).trans (le_max_left C 0))) hf

private theorem one_sub_exp_neg_integral {g : ℝ → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hg : IntervalIntegrable g volume t₀ T) :
    1 - Real.exp (- ∫ s in t₀..T, g s) =
      ∫ u in Set.Ioo t₀ T, Real.exp (- ∫ s in t₀..u, g s) * g u := by
  let I : ℝ → ℝ := fun u ↦ ∫ s in t₀..u, g s
  have hI_ac : AbsolutelyContinuousOnInterval I t₀ T :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  let F : ℝ → ℝ := fun u ↦ Real.exp ((-I) u)
  have hF_ac : AbsolutelyContinuousOnInterval F t₀ T :=
    absolutelyContinuousOnInterval_exp_comp hI_ac.neg
  have hae_deriv : ∀ᵐ u ∂volume.restrict (Set.uIoc t₀ T),
      deriv F u = - (Real.exp (- I u) * g u) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hg.ae_hasDerivAt_integral] with u hu hu_mem
    simpa [F, Pi.neg_apply, mul_neg] using
      (hu (Set.uIoc_subset_uIcc hu_mem) t₀ (by simp)).neg.exp.deriv
  have hftc := hF_ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae_restrict hae_deriv, intervalIntegral.integral_neg] at hftc
  have hF0 : F t₀ = 1 := by simp [F, I]
  have hsub : ∫ u in t₀..T, Real.exp (- I u) * g u = 1 - F T := by linarith
  rw [intervalIntegral.integral_of_le ht₀T, integral_Ioc_eq_integral_Ioo] at hsub
  simpa [F, I] using hsub.symm

private theorem fiberExpectation_sum_le_and_tendsto_one {X : Type*} [Fintype X] [DecidableEq X]
    {R : ℝ → X → X → ℝ} {T : ℝ} (hR : IsBoundedJumpRate R T) (x : X)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    HasSum (fun n ↦ fiberExpectation R (fun _ ↦ 1) n x t₀ T) 1 := by
  obtain ⟨M, hM0, hM⟩ := hR.bounded
  let S (N : ℕ) (y : X) (s : ℝ) : ℝ :=
    ∑ n ∈ Finset.range (N + 1), fiberExpectation R (fun _ ↦ 1) n y s T
  let K : ℝ := (Fintype.card X : ℝ) * M
  have hK0 : 0 ≤ K := by positivity
  have hrec : ∀ (N : ℕ) (y : X) {s : ℝ}, s ∈ Set.Icc 0 T →
      0 ≤ 1 - S N y s ∧ 1 - S N y s ≤ (K * (T - s)) ^ N / (N.factorial : ℝ) := by
    intro N; induction N with
    | zero =>
      intro y s hs
      have hS0 : S 0 y s = Real.exp (- ∫ u in s..T, totalOutRate R u y) := by
        simp [S, fiberExpectation_zero]
      have hint_nn : 0 ≤ ∫ u in s..T, totalOutRate R u y :=
        intervalIntegral.integral_nonneg hs.2 fun u hu ↦
          totalOutRate_nonneg hR ⟨hs.1.trans hu.1, hu.2⟩ y
      have hexp_le : Real.exp (- ∫ u in s..T, totalOutRate R u y) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith)
      have hexp_pos := Real.exp_pos (- ∫ u in s..T, totalOutRate R u y)
      rw [hS0]; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact ⟨by linarith, by linarith⟩
    | succ N ih =>
      intro y s hs
      have hSN_eq : S (N + 1) y s =
          fiberExpectation R (fun _ ↦ 1) 0 y s T +
            ∑ n ∈ Finset.range (N + 1), fiberExpectation R (fun _ ↦ 1) (n + 1) y s T := by
        simpa [S, add_comm] using Finset.sum_range_succ'
          (fun n ↦ fiberExpectation R (fun _ ↦ 1) n y s T) (N + 1)
      have h1_eq : 1 - fiberExpectation R (fun _ ↦ 1) 0 y s T =
          ∫ t₁ in Set.Ioo s T, Real.exp (- ∫ u in s..t₁, totalOutRate R u y) *
            ∑ z ∈ Finset.univ.erase y, R t₁ y z := by
        rw [fiberExpectation_zero, mul_one,
          one_sub_exp_neg_integral hs.2
            (intervalIntegrable_totalOutRate hR hs ⟨hR.nonneg_horizon, le_rfl⟩ y)]
        exact setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ by
          rw [totalOutRate_eq_sum_erase hR ⟨hs.1.trans ht₁.1.le, ht₁.2.le⟩ y]
      have hcont_S (z : X) : ContinuousOn (S N z) (Set.Icc 0 T) :=
        continuousOn_sum_finset _ fun n _ ↦ continuousOn_fiberExpectation hR _ n z
      have hsum_succ :
          (∑ n ∈ Finset.range (N + 1), fiberExpectation R (fun _ ↦ 1) (n + 1) y s T) =
            ∫ t₁ in Set.Ioo s T, Real.exp (- ∫ u in s..t₁, totalOutRate R u y) *
              ∑ z ∈ Finset.univ.erase y, R t₁ y z * S N z t₁ := by
        simp_rw [fun n ↦ fiberExpectation_succ hR (fun _ ↦ 1) n y hs]
        rw [← integral_finsetSum _ fun n _ ↦
          integrableOn_weighted_erase_sum hR y hs measurableSet_Ioo Set.Ioo_subset_Icc_self
            (fun z ↦ continuousOn_fiberExpectation hR _ n z)]
        refine setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ ?_
        simp only [S, Finset.mul_sum]; rw [Finset.sum_comm]
      have hdiff_eq : 1 - S (N + 1) y s =
          ∫ t₁ in Set.Ioo s T, Real.exp (- ∫ u in s..t₁, totalOutRate R u y) *
            ∑ z ∈ Finset.univ.erase y, R t₁ y z * (1 - S N z t₁) := by
        have h1_w : (fun t₁ ↦ Real.exp (- ∫ u in s..t₁, totalOutRate R u y) *
            ∑ z ∈ Finset.univ.erase y, R t₁ y z) =
            (fun t₁ ↦ Real.exp (- ∫ u in s..t₁, totalOutRate R u y) *
              ∑ z ∈ Finset.univ.erase y, R t₁ y z * 1) := by ext t₁; simp
        have hint1 := integrableOn_weighted_erase_sum hR y hs measurableSet_Ioo
          Set.Ioo_subset_Icc_self (g := fun _ _ ↦ 1) (fun _ ↦ continuousOn_const)
        have hintS := integrableOn_weighted_erase_sum hR y hs measurableSet_Ioo
          Set.Ioo_subset_Icc_self hcont_S
        rw [show 1 - S (N + 1) y s = (1 - fiberExpectation R (fun _ ↦ 1) 0 y s T) -
          ∑ n ∈ Finset.range (N + 1), fiberExpectation R (fun _ ↦ 1) (n + 1) y s T by linarith,
          h1_eq, h1_w, hsum_succ, ← MeasureTheory.integral_sub hint1 hintS]
        refine setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hdiff_eq]
      have hint_rem := integrableOn_weighted_erase_sum hR y hs measurableSet_Ioo
        Set.Ioo_subset_Icc_self (g := fun z t₁ ↦ 1 - S N z t₁)
        (fun z ↦ continuousOn_const.sub (hcont_S z))
      refine ⟨setIntegral_nonneg measurableSet_Ioo fun t₁ ht₁ ↦
        mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun z _ ↦
          mul_nonneg (hR.rate_nonneg t₁ ⟨hs.1.trans ht₁.1.le, ht₁.2.le⟩ y z)
            (ih z ⟨hs.1.trans ht₁.1.le, ht₁.2.le⟩).1), ?_⟩
      have hdom : IntegrableOn
          (fun t₁ ↦ K * ((K * (T - t₁)) ^ N / (N.factorial : ℝ))) (Set.Ioo s T) volume :=
        ((continuous_const.mul (((continuous_const.mul
          (continuous_const.sub continuous_id)).pow N).div_const _)).integrableOn_Icc).mono_set
            Set.Ioo_subset_Icc_self
      refine (setIntegral_mono_on hint_rem hdom measurableSet_Ioo fun t₁ ht₁ ↦ ?_).trans_eq
        (integral_pow_sub_div_factorial hs.2 N)
      have ht₁Icc : t₁ ∈ Set.Icc 0 T := ⟨hs.1.trans ht₁.1.le, ht₁.2.le⟩
      have hpow_nn : 0 ≤ (K * (T - t₁)) ^ N / (N.factorial : ℝ) :=
        div_nonneg (pow_nonneg (mul_nonneg hK0 (sub_nonneg.2 ht₁.2.le)) _) (Nat.cast_nonneg _)
      have hexp_le : Real.exp (- ∫ u in s..t₁, totalOutRate R u y) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 <| intervalIntegral.integral_nonneg ht₁.1.le
          fun u hu ↦ totalOutRate_nonneg hR ⟨hs.1.trans hu.1, hu.2.trans ht₁.2.le⟩ y)
      have hsum_le : (∑ z ∈ Finset.univ.erase y, R t₁ y z * (1 - S N z t₁)) ≤
          K * ((K * (T - t₁)) ^ N / (N.factorial : ℝ)) := by
        calc ∑ z ∈ Finset.univ.erase y, R t₁ y z * (1 - S N z t₁)
            ≤ ∑ _z ∈ Finset.univ.erase y, M * ((K * (T - t₁)) ^ N / (N.factorial : ℝ)) :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul (hM t₁ ht₁Icc y z) (ih z ht₁Icc).2
                (ih z ht₁Icc).1 hM0
          _ ≤ (Fintype.card X : ℝ) * (M * ((K * (T - t₁)) ^ N / (N.factorial : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _)
                (mul_nonneg hM0 hpow_nn)
          _ = K * ((K * (T - t₁)) ^ N / (N.factorial : ℝ)) := by simp [K, mul_assoc]
      simpa using mul_le_mul hexp_le hsum_le (Finset.sum_nonneg fun z _ ↦
        mul_nonneg (hR.rate_nonneg t₁ ht₁Icc y z) (ih z ht₁Icc).1) zero_le_one
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ fiberExpectation_nonneg hR
    (fun _ ↦ zero_le_one) n x ht₀)]
  have hlim0 := (Real.summable_pow_div_factorial (K * (T - t₀))).tendsto_atTop_zero
  have hlimS : Tendsto (fun N : ℕ ↦ S N x t₀) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (squeeze_zero (fun N ↦ (hrec N x ht₀).1) (fun N ↦ (hrec N x ht₀).2) hlim0)
    simpa only [sub_sub_cancel, sub_zero] using hsub
  rw [show (fun N : ℕ ↦ ∑ i ∈ Finset.range N, fiberExpectation R (fun _ ↦ 1) i x t₀ T) =
      fun N ↦ if N = 0 then 0 else S (N - 1) x t₀ by ext N; cases N <;> simp [S]]
  exact (hlimS.comp (tendsto_sub_atTop_nat 1)).congr'
    ((eventually_ne_atTop 0).mono fun N hN ↦ by simp [hN])

theorem lintegral_jumpBaseMeasureFrom_fiber {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (x₀ : X) (t₀ T : ℝ)
    {F : JumpPath X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ γ, F γ ∂(jumpBaseMeasureFrom x₀ t₀ T) =
      ∑' n : ℕ, ∑ xs ∈ validJumpStatesFinset x₀ n,
        ∫⁻ τ in orderedJumpTimesOn n t₀ T, F ⟨n, (τ, xs)⟩ := by
  rw [jumpBaseMeasureFrom, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_
  have hFn : Measurable (fun p : (Fin n → ℝ) × (Fin (n + 1) → X) ↦ F ⟨n, p⟩) :=
    hF.comp (measurable_sigma_mk_jumpPath n)
  rw [lintegral_map hF (measurable_sigma_mk_jumpPath n), jumpFiberBaseMeasure]
  change ∫⁻ p, F ⟨n, p⟩ ∂(volume.restrict (orderedJumpTimesOn n t₀ T)).prod
      (jumpStateCountMeasure x₀ n) = _
  rw [lintegral_prod_symm _ hFn.aemeasurable, jumpStateCountMeasure, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun xs _ ↦ lintegral_dirac' _ hFn.lintegral_prod_left'

theorem ae_jumpBaseMeasureFrom_iff {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] {x₀ : X} {t₀ T : ℝ}
    {P : JumpPath X → Prop} (hP : MeasurableSet {γ | P γ}) :
    (∀ᵐ γ ∂(jumpBaseMeasureFrom x₀ t₀ T), P γ) ↔
      ∀ n, ∀ xs ∈ validJumpStatesFinset x₀ n,
        ∀ᵐ τ ∂volume.restrict (orderedJumpTimesOn n t₀ T), P ⟨n, (τ, xs)⟩ := by
  have hm_ind : Measurable (({γ : JumpPath X | P γ}ᶜ).indicator (1 : JumpPath X → ℝ≥0∞)) :=
    measurable_one.indicator hP.compl
  rw [ae_iff, show {a : JumpPath X | ¬ P a} = {γ : JumpPath X | P γ}ᶜ from rfl,
    ← lintegral_indicator_one hP.compl, lintegral_jumpBaseMeasureFrom_fiber x₀ t₀ T hm_ind,
    tsum_eq_zero_iff]
  refine forall_congr' fun n ↦ ?_
  rw [Finset.sum_eq_zero_iff]
  refine forall_congr' fun xs ↦ imp_congr_right fun _ ↦ ?_
  have hcompl_n : MeasurableSet {τ : Fin n → ℝ | P ⟨n, (τ, xs)⟩}ᶜ :=
    ((measurable_sigma_mk_jumpPath n).comp (measurable_id.prodMk measurable_const)) hP.compl
  have hind_eq : (fun τ : Fin n → ℝ ↦ ({γ : JumpPath X | P γ}ᶜ).indicator (1 : JumpPath X → ℝ≥0∞)
      ⟨n, (τ, xs)⟩) = ({τ : Fin n → ℝ | P ⟨n, (τ, xs)⟩}ᶜ).indicator 1 := by
    ext τ; by_cases h : P ⟨n, (τ, xs)⟩ <;> simp [h]
  rw [ae_iff, show {τ : Fin n → ℝ | ¬ P ⟨n, (τ, xs)⟩} = {τ : Fin n → ℝ | P ⟨n, (τ, xs)⟩}ᶜ from rfl,
    ← lintegral_indicator_one hcompl_n, hind_eq]

theorem ae_mem_valid_of_jumpBaseMeasureFrom {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (x₀ : X) (t₀ T : ℝ) :
    ∀ᵐ γ ∂(jumpBaseMeasureFrom x₀ t₀ T),
      γ.2.1 ∈ orderedJumpTimesOn γ.1 t₀ T ∧ γ.2.2 ∈ validJumpStatesFinset x₀ γ.1 := by
  have hm : MeasurableSet {γ : JumpPath X |
      γ.2.1 ∈ orderedJumpTimesOn γ.1 t₀ T ∧ γ.2.2 ∈ validJumpStatesFinset x₀ γ.1} := by
    rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]; intro n
    change MeasurableSet (orderedJumpTimesOn n t₀ T ×ˢ
      (validJumpStatesFinset x₀ n : Set (Fin (n + 1) → X)))
    exact (measurableSet_orderedJumpTimesOn n t₀ T).prod
      (DiscreteMeasurableSpace.forall_measurableSet _)
  rw [ae_jumpBaseMeasureFrom_iff hm]; intro n xs hxs
  filter_upwards [ae_restrict_mem (measurableSet_orderedJumpTimesOn n t₀ T)] with τ hτ
  exact ⟨hτ, hxs⟩

private theorem measure_univ_jumpPathLawFrom {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) (x₀ : X) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    (jumpPathLawFrom R x₀ t₀ T) Set.univ = 1 := by
  obtain ⟨M, hM0, hM⟩ := hR.bounded
  have hmL := (measurable_pathLikelihoodFrom hR.measurable_rate t₀ T).ennreal_ofReal
  rw [jumpPathLawFrom, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_jumpBaseMeasureFrom_fiber x₀ t₀ T hmL]
  have hfiber_eq (n : ℕ) :
      (∑ xs ∈ validJumpStatesFinset x₀ n, ∫⁻ τ in orderedJumpTimesOn n t₀ T,
          ENNReal.ofReal (pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩)) =
        ENNReal.ofReal (fiberExpectation R (fun _ ↦ 1) n x₀ t₀ T) := by
    rw [fiberExpectation, ENNReal.ofReal_sum_of_nonneg fun xs _ ↦
      setIntegral_nonneg (measurableSet_orderedJumpTimesOn n t₀ T) fun τ hτ ↦
        by simpa using pathLikelihoodFrom_nonneg hR ht₀ hτ xs]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    have hm_τ : Measurable (fun τ : Fin n → ℝ ↦ pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩) :=
      (measurable_pathLikelihoodFrom hR.measurable_rate t₀ T).comp
        ((measurable_sigma_mk_jumpPath n).comp (measurable_id.prodMk measurable_const))
    have hint_τ : IntegrableOn (fun τ : Fin n → ℝ ↦ pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩)
        (orderedJumpTimesOn n t₀ T) volume := by
      refine Integrable.mono'
        (integrableOn_const (C := M ^ n) (volume_orderedJumpTimesOn_lt_top n t₀ T).ne)
        hm_τ.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderedJumpTimesOn n t₀ T)] with τ hτ
      rw [Real.norm_of_nonneg (pathLikelihoodFrom_nonneg hR ht₀ hτ xs)]
      exact pathLikelihoodFrom_le_pow hR hM0 hM ht₀ hτ xs
    have hae_nn : 0 ≤ᵐ[volume.restrict (orderedJumpTimesOn n t₀ T)]
        fun τ : Fin n → ℝ ↦ pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩ := by
      filter_upwards [ae_restrict_mem (measurableSet_orderedJumpTimesOn n t₀ T)] with τ hτ
      exact pathLikelihoodFrom_nonneg hR ht₀ hτ xs
    simpa [mul_one] using (ofReal_integral_eq_lintegral_ofReal hint_τ hae_nn).symm
  simp_rw [hfiber_eq]
  have hhas := fiberExpectation_sum_le_and_tendsto_one hR x₀ ht₀
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ fiberExpectation_nonneg hR (fun _ ↦ zero_le_one) n x₀ ht₀) hhas.summable,
    hhas.tsum_eq, ENNReal.ofReal_one]

/-- For any bounded measurable jump rate kernel `R` on `[0, T]` and any start time `t₀ ∈ [0, T]`,
the jump path law `jumpPathLawFrom R x₀ t₀ T` is a genuine probability measure. -/
theorem isProbabilityMeasure_jumpPathLawFrom {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) (x₀ : X) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    IsProbabilityMeasure (jumpPathLawFrom R x₀ t₀ T) :=
  ⟨measure_univ_jumpPathLawFrom hR x₀ ht₀⟩

/-- For any bounded measurable jump rate kernel `R` on `[0, T]`, the path law `jumpPathLaw R x₀ T`
is a genuine probability measure on `JumpPath X`. -/
theorem isProbabilityMeasure_jumpPathLaw {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) (x₀ : X) : IsProbabilityMeasure (jumpPathLaw R x₀ T) :=
  isProbabilityMeasure_jumpPathLawFrom hR x₀ ⟨le_rfl, hR.nonneg_horizon⟩

theorem integrable_jumpPathLawFrom_of_le_pow {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) (x₀ : X) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    {F : JumpPath X → ℝ} (hF_meas : Measurable F) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbound : ∀ n, ∀ xs ∈ validJumpStatesFinset x₀ n, ∀ τ ∈ orderedJumpTimesOn n t₀ T,
      |F ⟨n, (τ, xs)⟩| ≤ C * B ^ n) :
    Integrable F (jumpPathLawFrom R x₀ t₀ T) := by
  obtain ⟨M, hM0, hM⟩ := hR.bounded
  have hmL := (measurable_pathLikelihoodFrom hR.measurable_rate t₀ T).ennreal_ofReal
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, jumpPathLawFrom,
    lintegral_withDensity_eq_lintegral_mul₀ hmL.aemeasurable
      hF_meas.norm.ennreal_ofReal.aemeasurable,
    lintegral_jumpBaseMeasureFrom_fiber x₀ t₀ T (hmL.mul hF_meas.norm.ennreal_ofReal)]
  let K : ℝ := (Fintype.card X : ℝ) * M * B * (T - t₀)
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM0) hB)
    (sub_nonneg.2 ht₀.2)
  have hle (n : ℕ) :
      (∑ xs ∈ validJumpStatesFinset x₀ n, ∫⁻ τ in orderedJumpTimesOn n t₀ T,
          ENNReal.ofReal (pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩) *
            ENNReal.ofReal ‖F ⟨n, (τ, xs)⟩‖) ≤
        ENNReal.ofReal ((Fintype.card X : ℝ) * C * (K ^ n / (n.factorial : ℝ))) := by
    have hcard : (validJumpStatesFinset x₀ n).card ≤ (Fintype.card X) ^ (n + 1) := by
      simpa using Finset.card_le_univ (validJumpStatesFinset x₀ n)
    have hterm (xs : Fin (n + 1) → X) (hxs : xs ∈ validJumpStatesFinset x₀ n) :
        (∫⁻ τ in orderedJumpTimesOn n t₀ T,
          ENNReal.ofReal (pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩) *
            ENNReal.ofReal ‖F ⟨n, (τ, xs)⟩‖) ≤
          ENNReal.ofReal (C * (M * B) ^ n * ((T - t₀) ^ n / (n.factorial : ℝ))) := by
      calc ∫⁻ τ in orderedJumpTimesOn n t₀ T,
              ENNReal.ofReal (pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩) *
                ENNReal.ofReal ‖F ⟨n, (τ, xs)⟩‖
          ≤ ∫⁻ _τ in orderedJumpTimesOn n t₀ T, ENNReal.ofReal (C * (M * B) ^ n) := by
            refine setLIntegral_mono measurable_const fun τ hτ ↦ ?_
            rw [← ENNReal.ofReal_mul (pathLikelihoodFrom_nonneg hR ht₀ hτ xs), Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal <| (mul_le_mul
              (pathLikelihoodFrom_le_pow hR hM0 hM ht₀ hτ xs) (hbound n xs hxs τ hτ)
              (abs_nonneg _) (pow_nonneg hM0 n)).trans_eq (by rw [mul_pow]; ring)
        _ = ENNReal.ofReal (C * (M * B) ^ n * ((T - t₀) ^ n / (n.factorial : ℝ))) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
              ← ENNReal.ofReal_toReal (volume_orderedJumpTimesOn_lt_top n t₀ T).ne,
              ← Measure.real, volume_real_orderedJumpTimesOn_eq n ht₀.2,
              ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg (mul_nonneg hM0 hB) n))]
    calc ∑ xs ∈ validJumpStatesFinset x₀ n, ∫⁻ τ in orderedJumpTimesOn n t₀ T,
            ENNReal.ofReal (pathLikelihoodFrom R t₀ T ⟨n, (τ, xs)⟩) *
              ENNReal.ofReal ‖F ⟨n, (τ, xs)⟩‖
        ≤ ∑ _xs ∈ validJumpStatesFinset x₀ n,
            ENNReal.ofReal (C * (M * B) ^ n * ((T - t₀) ^ n / (n.factorial : ℝ))) :=
          Finset.sum_le_sum hterm
      _ ≤ ENNReal.ofReal (((Fintype.card X : ℝ) ^ (n + 1)) *
            (C * (M * B) ^ n * ((T - t₀) ^ n / (n.factorial : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_)
          exact mul_nonneg (mul_nonneg hC (pow_nonneg (mul_nonneg hM0 hB) n))
            (div_nonneg (pow_nonneg (sub_nonneg.2 ht₀.2) n) (Nat.cast_nonneg _))
      _ = ENNReal.ofReal ((Fintype.card X : ℝ) * C * (K ^ n / (n.factorial : ℝ))) := by
          congr 1; simp only [K, pow_succ']; rw [mul_pow, mul_pow, mul_pow]; ring
  refine lt_of_le_of_lt (tsum_le_tsum hle) ?_
  have hsum_real : Summable (fun n : ℕ ↦ (Fintype.card X : ℝ) * C * (K ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial K).mul_left ((Fintype.card X : ℝ) * C)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
    (div_nonneg (pow_nonneg hK0 n) (Nat.cast_nonneg _))) hsum_real]
  exact ENNReal.ofReal_lt_top

theorem integral_jumpPathLawFrom_eq_tsum {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) (x₀ : X) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (G : X → ℝ) :
    (∫ γ, G (pathStateAt γ T) ∂jumpPathLawFrom R x₀ t₀ T) =
      ∑' n : ℕ, fiberExpectation R G n x₀ t₀ T := by
  have _ := isProbabilityMeasure_jumpPathLawFrom hR x₀ ht₀
  obtain ⟨M, hM0, hM⟩ := hR.bounded
  have hG_dom : Measurable G := fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  have hG_m : Measurable (fun γ : JumpPath X ↦ G (pathStateAt γ T)) :=
    hG_dom.comp (measurable_pathStateAt T)
  have hmL := (measurable_pathLikelihoodFrom hR.measurable_rate t₀ T).ennreal_ofReal
  rw [jumpPathLawFrom, integral_withDensity_eq_integral_toReal_smul₀ hmL.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let BG := ∑ y : X, |G y|
  have hBG0 : 0 ≤ BG := Finset.sum_nonneg fun z _ ↦ abs_nonneg (G z)
  have hBG : ∀ y, |G y| ≤ BG := fun y ↦
    Finset.single_le_sum (fun z _ ↦ abs_nonneg (G z)) (Finset.mem_univ y)
  have h_sum_int : ∀ n, Integrable
      (fun p : (Fin n → ℝ) × (Fin (n + 1) → X) ↦
        (ENNReal.ofReal (pathLikelihoodFrom R t₀ T ⟨n, p⟩)).toReal •
          G (pathStateAt ⟨n, p⟩ T)) (jumpFiberBaseMeasure x₀ t₀ T n) := fun n ↦ by
    have hm_n := (((measurable_pathLikelihoodFrom hR.measurable_rate t₀ T).comp
      (measurable_sigma_mk_jumpPath n)).ennreal_ofReal.ennreal_toReal).smul
      (hG_m.comp (measurable_sigma_mk_jumpPath n))
    refine Integrable.mono' (integrable_const (M ^ n * BG)) hm_n.aestronglyMeasurable ?_
    have hae_f : ∀ᵐ p ∂(jumpFiberBaseMeasure x₀ t₀ T n), p.1 ∈ orderedJumpTimesOn n t₀ T := by
      rw [jumpFiberBaseMeasure, Measure.ae_prod_iff_ae_ae]
      · filter_upwards [ae_restrict_mem (measurableSet_orderedJumpTimesOn n t₀ T)] with τ hτ
        exact ae_of_all _ fun _ ↦ hτ
      · exact (measurableSet_orderedJumpTimesOn n t₀ T).preimage measurable_fst
    filter_upwards [hae_f] with ⟨τ, xs⟩ hτ
    have hnn := pathLikelihoodFrom_nonneg hR ht₀ hτ xs
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hnn, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul (pathLikelihoodFrom_le_pow hR hM0 hM ht₀ hτ xs) (hBG _)
      (abs_nonneg _) (pow_nonneg hM0 n)
  have hint_all : Integrable (fun γ : JumpPath X ↦
      (ENNReal.ofReal (pathLikelihoodFrom R t₀ T γ)).toReal • G (pathStateAt γ T))
      (jumpBaseMeasureFrom x₀ t₀ T) := by
    have hG_int := integrable_jumpPathLawFrom_of_le_pow hR x₀ ht₀ hG_m hBG0 zero_le_one
      fun n _ _ _ _ ↦ by rw [one_pow, mul_one]; exact hBG _
    rwa [jumpPathLawFrom, integrable_withDensity_iff_integrable_smul₀' hmL.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hG_int
  rw [jumpBaseMeasureFrom, integral_sum_measure hint_all]
  refine tsum_congr fun n ↦ ?_
  have hsm_integrand : AEStronglyMeasurable
      (fun γ : JumpPath X ↦ (ENNReal.ofReal (pathLikelihoodFrom R t₀ T γ)).toReal •
        G (pathStateAt γ T))
      ((jumpFiberBaseMeasure x₀ t₀ T n).map (jumpPathMk X n)) :=
    (hmL.ennreal_toReal.smul hG_m).aestronglyMeasurable
  rw [integral_map (measurable_sigma_mk_jumpPath n).aemeasurable hsm_integrand,
    jumpFiberBaseMeasure]
  change ∫ p, (ENNReal.ofReal (pathLikelihoodFrom R t₀ T ⟨n, p⟩)).toReal •
      G (pathStateAt ⟨n, p⟩ T)
      ∂(volume.restrict (orderedJumpTimesOn n t₀ T)).prod (jumpStateCountMeasure x₀ n) = _
  have hm_slice : StronglyMeasurable (fun xs' : Fin (n + 1) → X ↦
      ∫ τ in orderedJumpTimesOn n t₀ T,
        (ENNReal.ofReal (pathLikelihoodFrom R t₀ T ⟨n, (τ, xs')⟩)).toReal •
          G (pathStateAt ⟨n, (τ, xs')⟩ T)) :=
    ((((hmL.ennreal_toReal.smul hG_m).comp
      (measurable_sigma_mk_jumpPath n)).stronglyMeasurable).integral_prod_left')
  rw [MeasureTheory.integral_prod_symm _ (h_sum_int n), jumpStateCountMeasure,
    integral_finsetSum_measure fun xs _ ↦ integrable_dirac (by simp)]
  rw [fiberExpectation]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [integral_dirac' _ _ hm_slice]
  refine setIntegral_congr_fun (measurableSet_orderedJumpTimesOn n t₀ T) fun τ hτ ↦ ?_
  simp [smul_eq_mul, ENNReal.toReal_ofReal (pathLikelihoodFrom_nonneg hR ht₀ hτ xs),
    pathStateAt_end xs hτ]

end Papers.arxiv_2610_31361
