module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zechun Hu, Ting Ma, Renming Song, Li Wang,
   "The range of once-reinforced random walk on the half-line", arXiv:2602.10721v2,
   https://arxiv.org/abs/2602.10721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10721.ReflectedWalkGenFun
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Process.HittingTime

import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.Filtered.Stopping
import TauCeti.Probability.MarkovChain.Filtered.StrongMarkov

/-!
# Once-Reinforced Random Walk on the Half-Line and Excursion Decomposition

This module formalizes the once-reinforced random walk (ORRW) on `ℕ` with reinforcement
parameter `c > 0`, its running-maximum and range processes, its waiting-time and excursion
decompositions, and the exact probability generating functions of the waiting times `T_i`,
excursion durations `τ_i^j`, and range hitting times `S_k`.

## Main declarations

* `Papers.«arxiv-2602.10721».runningMax`, `Papers.«arxiv-2602.10721».rangeSet`: running maximum
  `R_n` and visited range `rangeSet X n` of a process `X : ℕ → Ω → ℕ`, together with
  `rangeSet_eq_Iic` and `rangeSet_card`.
* `Papers.«arxiv-2602.10721».orrwStepProb`, `Papers.«arxiv-2602.10721».orrwPairKernel`,
  `Papers.«arxiv-2602.10721».orrwPairLaw`, `Papers.«arxiv-2602.10721».orrwLaw`,
  `Papers.«arxiv-2602.10721».IsORRW`: canonical Markov transition kernel on `(X_n, R_n)`, path
  laws, general filtration-adapted predicate, conditional-expectation constructor
  `isORRW_of_condExp`, and pathwise almost-sure step and range bounds.
* `Papers.«arxiv-2602.10721».rangeHitTime`, `Papers.«arxiv-2602.10721».rangeWaitTime`: hitting
  times `S_k` of the running maximum and waiting times `T_i = S_{i+1} - S_i`, with
  `orrwPairKernel_hitBeforeGenFun_eq`, `IsORRW.rangeHitTime_ne_top_ae`,
  `IsORRW.rangeWaitTime_ne_top_ae`, `IsORRW.rangeHitTime_eq_one_add_sum_ae`,
  `IsORRW.rangeWaitTime_pgf`, `IsORRW.rangeHitTime_pgf`, and `reflected_excursion_pgf`.

## Source correspondence

* Section 1 (`(1.2)`, source label `\eqref{2.2}`, lines 83–103 of
  `Hu-Ma-Song-Wang-3-6-1.tex`, `arXiv:2602.10721v2`):
  `runningMax`, `rangeSet`, `rangeSet_card`, `orrwStepProb`, `orrwPairKernel`, `orrwLaw`,
  `IsORRW`, `isORRW_of_condExp`.
* Section 2 (`(2.1)`, source label `\eqref{2.3}`, lines 205–218):
  `rangeHitTime`, `rangeWaitTime`, `IsORRW.rangeHitTime_eq_one_add_sum_ae`.
* Section 2.2 (Lemma 2.3, `\label{lem-3.3}`, `(2.15)`, source label `\eqref{lem-3.3-a}`):
  `orrwPairKernel_hitBeforeGenFun_eq`, `reflected_excursion_pgf`, `IsORRW.rangeWaitTime_pgf`,
  `IsORRW.rangeHitTime_pgf`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2602_10721

/-! ### 1. Running maximum and range process -/

section RangeProcess

/-- Running maximum `R_n = max {X_0, …, X_n}` of a `ℕ`-valued process `X`. -/
def runningMax {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  (Finset.range (n + 1)).sup (fun m ↦ X m ω)

/-- Definitional unfolding of `runningMax`. -/
theorem runningMax_def {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    runningMax X n ω = (Finset.range (n + 1)).sup (fun m ↦ X m ω) := by rfl

/-- At time `0`, `runningMax X 0 ω = X 0 ω`. -/
@[simp, grind =]
theorem runningMax_zero {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) :
    runningMax X 0 ω = X 0 ω := by
  simp [runningMax_def]

/-- Recursive update `runningMax X (n + 1) ω = max (runningMax X n ω) (X (n + 1) ω)`. -/
@[simp, grind =]
theorem runningMax_succ {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    runningMax X (n + 1) ω = max (runningMax X n ω) (X (n + 1) ω) := by
  rw [runningMax_def, Finset.range_add_one, Finset.sup_insert, max_comm, runningMax_def]

/-- Every coordinate up to time `n` is bounded by `runningMax X n`. -/
theorem le_runningMax {Ω : Type*} (X : ℕ → Ω → ℕ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    X m ω ≤ runningMax X n ω := by
  rw [runningMax_def]
  exact Finset.le_sup (f := fun k ↦ X k ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))

/-- `runningMax X · ω` is monotone in time. -/
theorem runningMax_mono {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) :
    Monotone (fun n ↦ runningMax X n ω) := by
  intro m n hmn
  dsimp only
  rw [runningMax_def, runningMax_def]
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))

/-- If `X 0, …, X n` are measurable, then `runningMax X n` is measurable. -/
theorem measurable_runningMax {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℕ} (n : ℕ)
    (hX : ∀ m ≤ n, Measurable (X m)) : Measurable (runningMax X n) := by
  induction n with
  | zero =>
    have hfn : runningMax X 0 = X 0 := funext (runningMax_zero X)
    rw [hfn]
    exact hX 0 le_rfl
  | succ n ih =>
    have hfn : runningMax X (n + 1) = fun ω ↦ max (runningMax X n ω) (X (n + 1) ω) :=
      funext (runningMax_succ X n)
    rw [hfn]
    exact (ih fun m hm ↦ hX m (hm.trans (Nat.le_succ n))).max (hX (n + 1) le_rfl)

/-- If `X` is adapted to `ℱ`, then `runningMax X` is adapted to `ℱ`. -/
theorem adapted_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ} (hX : Adapted ℱ X) : Adapted ℱ (runningMax X) := by
  intro n
  exact @measurable_runningMax _ (ℱ n) X n fun m hm ↦ (hX m).mono (ℱ.mono hm) le_rfl

/-- Set of distinct states visited by `X` up to time `n`: `{X_0, …, X_n}`. -/
def rangeSet {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Finset ℕ :=
  (Finset.range (n + 1)).image (fun m ↦ X m ω)

/-- Definitional unfolding of `rangeSet`. -/
theorem rangeSet_def {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    rangeSet X n ω = (Finset.range (n + 1)).image (fun m ↦ X m ω) := by rfl

private lemma rangeSet_eq_Iic_of_le_add_one {Ω : Type*} (X : ℕ → Ω → ℕ) {n : ℕ} {ω : Ω}
    (h0 : X 0 ω = 0) (hstep : ∀ m < n, X (m + 1) ω ≤ X m ω + 1) :
    rangeSet X n ω = Finset.Iic (runningMax X n ω) := by
  induction n with
  | zero =>
    ext x
    simp [rangeSet_def, runningMax_zero, h0]
  | succ n ih =>
    have ih' := ih fun m hm ↦ hstep m (hm.trans (Nat.lt_succ_self n))
    rw [rangeSet_def, Finset.range_add_one, Finset.image_insert, runningMax_succ]
    change insert (X (n + 1) ω) (rangeSet X n ω) =
      Finset.Iic (max (runningMax X n ω) (X (n + 1) ω))
    rw [ih']
    rcases le_or_gt (X (n + 1) ω) (runningMax X n ω) with hle | hgt
    · rw [max_eq_left hle, Finset.insert_eq_of_mem (Finset.mem_Iic.mpr hle)]
    · have hle_step : X (n + 1) ω ≤ runningMax X n ω + 1 :=
        (hstep n (Nat.lt_succ_self n)).trans (Nat.add_le_add_right (le_runningMax X le_rfl ω) 1)
      have heq : X (n + 1) ω = runningMax X n ω + 1 := by omega
      rw [max_eq_right hgt.le, heq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_Iic]
      omega

/-- For a path starting at `0` with `±1` steps, the visited range through time `n` is the
interval `{0, …, R_n}`. -/
theorem rangeSet_eq_Iic {Ω : Type*} (X : ℕ → Ω → ℕ) {n : ℕ} {ω : Ω} (h0 : X 0 ω = 0)
    (hstep : ∀ m < n, (X (m + 1) ω : ℤ) = (X m ω : ℤ) + 1 ∨
      (X (m + 1) ω : ℤ) = (X m ω : ℤ) - 1) :
    rangeSet X n ω = Finset.Iic (runningMax X n ω) := by
  refine rangeSet_eq_Iic_of_le_add_one X h0 fun m hm ↦ ?_
  rcases hstep m hm with h | h <;> omega

/-- For a path starting at `0` with `±1` steps, the cardinality of the range through time `n` is
`runningMax X n ω + 1`. -/
theorem rangeSet_card {Ω : Type*} (X : ℕ → Ω → ℕ) {n : ℕ} {ω : Ω} (h0 : X 0 ω = 0)
    (hstep : ∀ m < n, (X (m + 1) ω : ℤ) = (X m ω : ℤ) + 1 ∨
      (X (m + 1) ω : ℤ) = (X m ω : ℤ) - 1) :
    (rangeSet X n ω).card = runningMax X n ω + 1 := by
  rw [rangeSet_eq_Iic X h0 hstep, Nat.card_Iic]

end RangeProcess

/-! ### 2. ORRW Markov kernel, path laws, and general process predicate -/

section ORRWKernelAndLaw

/-- Forward step probability `1 / (1 + c)` at the running maximum for `c > 0` (totalized to `1`
when `c ≤ 0`). -/
noncomputable def orrwStepProb (c : ℝ) : unitInterval :=
  if hc : 0 < c then
    ⟨1 / (1 + c), div_nonneg zero_le_one (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
  else 1

/-- For `0 < c`, `(orrwStepProb c : ℝ) = 1 / (1 + c)`. -/
@[simp, grind =]
theorem coe_orrwStepProb_of_pos {c : ℝ} (hc : 0 < c) :
    (orrwStepProb c : ℝ) = 1 / (1 + c) := by
  simp [orrwStepProb, hc]

/-- For `0 < c`, `1 - (orrwStepProb c : ℝ) = c / (1 + c)`. -/
theorem one_sub_coe_orrwStepProb_of_pos {c : ℝ} (hc : 0 < c) :
    1 - (orrwStepProb c : ℝ) = c / (1 + c) := by
  rw [coe_orrwStepProb_of_pos hc]
  field_simp [(by linarith : 1 + c ≠ 0)]
  ring

/-- `orrwStepProb c` is never `0`. -/
theorem orrwStepProb_ne_zero (c : ℝ) : orrwStepProb c ≠ 0 := by
  by_cases hc : 0 < c
  · intro h
    have hval := congrArg (fun u : unitInterval ↦ (u : ℝ)) h
    rw [coe_orrwStepProb_of_pos hc] at hval
    have hpos : (0 : ℝ) < 1 / (1 + c) := by positivity
    exact hpos.ne' (hval.trans (by simp))
  · simp [orrwStepProb, hc]

/-- For `0 < c`, `(orrwStepProb c : ℝ) < 1`. -/
theorem coe_orrwStepProb_lt_one_of_pos {c : ℝ} (hc : 0 < c) :
    (orrwStepProb c : ℝ) < 1 := by
  rw [coe_orrwStepProb_of_pos hc, div_lt_one (by linarith)]
  linarith

/-- For `0 < c`, `orrwStepProb c ≠ 1`. -/
theorem orrwStepProb_ne_one_of_pos {c : ℝ} (hc : 0 < c) : orrwStepProb c ≠ 1 := by
  intro h
  have hval := congrArg (fun u : unitInterval ↦ (u : ℝ)) h
  rw [coe_orrwStepProb_of_pos hc] at hval
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  exact (coe_orrwStepProb_lt_one_of_pos hc).ne (by rw [coe_orrwStepProb_of_pos hc, hval, h1])

/-- Joint Markov transition kernel of `(X_n, R_n)` for the once-reinforced random walk on `ℕ` with
parameter `c`:
- from `(0, r)`, moves deterministically to `(1, max r 1)`;
- from `(x, r)` with `0 < x < r`, moves symmetrically to `(x + 1, r)` or `(x - 1, r)`;
- otherwise (in particular at `(r, r)` with `r > 0`), moves to `(x + 1, max r (x + 1))` with
  probability `orrwStepProb c` and `(x - 1, r)` with probability `1 - orrwStepProb c`. -/
noncomputable def orrwPairKernel (c : ℝ) : Kernel (ℕ × ℕ) (ℕ × ℕ) :=
  Kernel.ofFunOfCountable fun p ↦
    if p.1 = 0 then Measure.dirac (1, max p.2 1)
    else if p.1 < p.2 then
      bernoulliMeasure (p.1 + 1, p.2) (p.1 - 1, p.2) ⟨1 / 2, by norm_num, by norm_num⟩
    else bernoulliMeasure (p.1 + 1, max p.2 (p.1 + 1)) (p.1 - 1, p.2) (orrwStepProb c)

/-- Definitional unfolding of `orrwPairKernel`. -/
theorem orrwPairKernel_def (c : ℝ) :
    orrwPairKernel c = Kernel.ofFunOfCountable fun p : ℕ × ℕ ↦
      if p.1 = 0 then Measure.dirac (1, max p.2 1)
      else if p.1 < p.2 then
        bernoulliMeasure (p.1 + 1, p.2) (p.1 - 1, p.2) ⟨1 / 2, by norm_num, by norm_num⟩
      else bernoulliMeasure (p.1 + 1, max p.2 (p.1 + 1)) (p.1 - 1, p.2) (orrwStepProb c) := by
  rfl

/-- Application of `orrwPairKernel` to `(x, r)`. -/
theorem orrwPairKernel_apply (c : ℝ) (x r : ℕ) :
    orrwPairKernel c (x, r) =
      if x = 0 then Measure.dirac (1, max r 1)
      else if x < r then
        bernoulliMeasure (x + 1, r) (x - 1, r) ⟨1 / 2, by norm_num, by norm_num⟩
      else bernoulliMeasure (x + 1, max r (x + 1)) (x - 1, r) (orrwStepProb c) := by
  rfl

instance (c : ℝ) : IsMarkovKernel (orrwPairKernel c) :=
  ⟨fun ⟨x, r⟩ ↦ by rw [orrwPairKernel_apply]; split_ifs <;> infer_instance⟩

/-- Transition measure from `(0, r)`. -/
@[simp, grind =]
theorem orrwPairKernel_apply_zero (c : ℝ) (r : ℕ) :
    orrwPairKernel c (0, r) = Measure.dirac (1, max r 1) := by
  rw [orrwPairKernel_apply, ite_eq_left rfl]

/-- Transition measure from `(x, r)` when `0 < x < r`. -/
theorem orrwPairKernel_apply_of_pos_lt (c : ℝ) {x r : ℕ} (hx : 0 < x) (hxr : x < r) :
    orrwPairKernel c (x, r) =
      bernoulliMeasure (x + 1, r) (x - 1, r) ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [orrwPairKernel_apply, ite_eq_right hx.ne', ite_eq_left hxr]

/-- Transition measure from `(x, r)` when `0 < x` and `r ≤ x`. -/
theorem orrwPairKernel_apply_of_le (c : ℝ) {x r : ℕ} (hx : 0 < x) (hrx : r ≤ x) :
    orrwPairKernel c (x, r) =
      bernoulliMeasure (x + 1, max r (x + 1)) (x - 1, r) (orrwStepProb c) := by
  rw [orrwPairKernel_apply, ite_eq_right hx.ne', ite_eq_right (not_lt.mpr hrx)]

/-- Integral against `orrwPairKernel c (0, r)`. -/
theorem integral_orrwPairKernel_zero (c : ℝ) (r : ℕ) (f : ℕ × ℕ → ℝ) :
    ∫ y, f y ∂orrwPairKernel c (0, r) = f (1, max r 1) := by
  rw [orrwPairKernel_apply_zero, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]

/-- Integral against `orrwPairKernel c (x, r)` for `0 < x < r`. -/
theorem integral_orrwPairKernel_of_pos_lt (c : ℝ) {x r : ℕ} (hx : 0 < x) (hxr : x < r)
    (f : ℕ × ℕ → ℝ) :
    ∫ y, f y ∂orrwPairKernel c (x, r) =
      (1 / 2 : ℝ) * f (x + 1, r) + (1 / 2 : ℝ) * f (x - 1, r) := by
  rw [orrwPairKernel_apply_of_pos_lt c hx hxr, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  change (1 / 2 : ℝ) * f (x + 1, r) + (1 - (1 / 2 : ℝ)) * f (x - 1, r) = _
  ring

/-- Integral against `orrwPairKernel c (x, r)` for `0 < x` and `r ≤ x`. -/
theorem integral_orrwPairKernel_of_le (c : ℝ) {x r : ℕ} (hx : 0 < x) (hrx : r ≤ x)
    (f : ℕ × ℕ → ℝ) :
    ∫ y, f y ∂orrwPairKernel c (x, r) =
      (orrwStepProb c : ℝ) * f (x + 1, max r (x + 1)) +
        (1 - (orrwStepProb c : ℝ)) * f (x - 1, r) := by
  rw [orrwPairKernel_apply_of_le c hx hrx, integral_bernoulliMeasure]
  simp [smul_eq_mul]

/-- Transition probability to `(1, max r 1)` from `(0, r)`. -/
theorem orrwPairKernel_apply_singleton_zero (c : ℝ) (r : ℕ) :
    (orrwPairKernel c (0, r)).real {(1, max r 1)} = 1 := by
  rw [orrwPairKernel_apply_zero, measureReal_def]
  simp

/-- Transition probability to `(x + 1, r)` from `(x, r)` with `0 < x < r`. -/
theorem orrwPairKernel_apply_singleton_pos_lt_add (c : ℝ) {x r : ℕ} (hx : 0 < x) (hxr : x < r) :
    (orrwPairKernel c (x, r)).real {(x + 1, r)} = 1 / 2 := by
  rw [orrwPairKernel_apply_of_pos_lt c hx hxr,
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num, by norm_num⟩
      (measurableSet_singleton _) (by simp) (by intro h; simp at h)]

/-- Transition probability to `(x - 1, r)` from `(x, r)` with `0 < x < r`. -/
theorem orrwPairKernel_apply_singleton_pos_lt_sub (c : ℝ) {x r : ℕ} (hx : 0 < x) (hxr : x < r) :
    (orrwPairKernel c (x, r)).real {(x - 1, r)} = 1 / 2 := by
  rw [orrwPairKernel_apply_of_pos_lt c hx hxr,
    bernoulliMeasure_real_apply_of_notMem_of_mem ⟨1 / 2, by norm_num, by norm_num⟩
      (measurableSet_singleton _) (by intro h; simp at h; omega) (by simp)]
  norm_num

/-- Transition probability to `(r + 1, r + 1)` from `(r, r)` when `0 < r`. -/
theorem orrwPairKernel_apply_singleton_diag_add (c : ℝ) {r : ℕ} (hr : 0 < r) :
    (orrwPairKernel c (r, r)).real {(r + 1, r + 1)} = (orrwStepProb c : ℝ) := by
  rw [orrwPairKernel_apply_of_le c hr le_rfl, show max r (r + 1) = r + 1 by omega,
    bernoulliMeasure_real_apply_of_mem_of_notMem (orrwStepProb c)
      (measurableSet_singleton _) (by simp) (by simp)]

/-- Transition probability to `(r - 1, r)` from `(r, r)` when `0 < r`. -/
theorem orrwPairKernel_apply_singleton_diag_sub (c : ℝ) {r : ℕ} (hr : 0 < r) :
    (orrwPairKernel c (r, r)).real {(r - 1, r)} = 1 - (orrwStepProb c : ℝ) := by
  rw [orrwPairKernel_apply_of_le c hr le_rfl, show max r (r + 1) = r + 1 by omega,
    bernoulliMeasure_real_apply_of_notMem_of_mem (orrwStepProb c)
      (measurableSet_singleton _) (by simp) (by simp)]

/-- Canonical path law on `ℕ → ℕ × ℕ` of the joint pair `(X_n, R_n)` started at `(0, 0)`. -/
noncomputable def orrwPairLaw (c : ℝ) : Measure (ℕ → ℕ × ℕ) :=
  markovChainLaw (Measure.dirac (0, 0)) (orrwPairKernel c)

instance (c : ℝ) : IsProbabilityMeasure (orrwPairLaw c) := by rw [orrwPairLaw]; infer_instance

/-- Canonical path law on `ℕ → ℕ` of the once-reinforced random walk on `ℕ` with parameter `c`. -/
noncomputable def orrwLaw (c : ℝ) : Measure (ℕ → ℕ) :=
  (orrwPairLaw c).map (fun ω n ↦ (ω n).1)

instance (c : ℝ) : IsProbabilityMeasure (orrwLaw c) :=
  ⟨by rw [orrwLaw, Measure.map_apply (Measurable.of_eval fun n ↦ (measurable_pi_apply n).fst)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Predicate asserting that `X = (X_n)_{n ≥ 0}` on `(Ω, P, ℱ)` is a once-reinforced random walk
on `ℕ` with parameter `c`: `X` is `ℱ`-adapted, `X_0 = 0` almost surely, and the joint pair
`(X_n, R_n)` is a Markov chain with kernel `orrwPairKernel c`. -/
def IsORRW {Ω : Type*} {mΩ : MeasurableSpace Ω} (c : ℝ) (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) : Prop :=
  Adapted ℱ X ∧
    (∀ᵐ ω ∂P, X 0 ω = 0) ∧
    IsMarkovChain ℱ (fun n ω ↦ (X n ω, runningMax X n ω)) (orrwPairKernel c) P

/-- Definitional unfolding of `IsORRW`. -/
theorem isORRW_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (c : ℝ) (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) :
    IsORRW c P ℱ X ↔
      Adapted ℱ X ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧
        IsMarkovChain ℱ (fun n ω ↦ (X n ω, runningMax X n ω)) (orrwPairKernel c) P := by
  rfl

/-- Constructor for `IsORRW` from the explicit piecewise one-step conditional transition
probabilities given `ℱ n` (`0 < c`). -/
theorem isORRW_of_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hadapt : Adapted ℱ X) (hinit : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hup : ∀ n, P[(fun ω ↦ if X (n + 1) ω = X n ω + 1 then (1 : ℝ) else 0) | ℱ n] =ᵐ[P]
      fun ω ↦ if X n ω = 0 then 1
        else if X n ω < runningMax X n ω then 1 / 2 else 1 / (1 + c))
    (hdown : ∀ n, P[(fun ω ↦ if (X (n + 1) ω : ℤ) = (X n ω : ℤ) - 1
        then (1 : ℝ) else 0) | ℱ n] =ᵐ[P]
      fun ω ↦ if X n ω = 0 then 0
        else if X n ω < runningMax X n ω then 1 / 2 else c / (1 + c)) :
    IsORRW c P ℱ X := by
  classical
  have hadaptR : Adapted ℱ (runningMax X) := adapted_runningMax hadapt
  have hadaptY : Adapted ℱ (fun n ω ↦ (X n ω, runningMax X n ω)) :=
    fun n ↦ (hadapt n).prodMk (hadaptR n)
  refine ⟨hadapt, hinit, ⟨hadaptY, fun n f hf ⟨C, hC⟩ ↦ ?_⟩⟩
  have hC0 : 0 ≤ C := (norm_nonneg (f (0, 0))).trans (hC (0, 0))
  have hXm : ∀ k, Measurable (X k) := fun k ↦ (hadapt k).mono (ℱ.le k) le_rfl
  have hRm : ∀ k, Measurable (runningMax X k) := fun k ↦ (hadaptR k).mono (ℱ.le k) le_rfl
  let U : Ω → ℝ := fun ω ↦ if X (n + 1) ω = X n ω + 1 then 1 else 0
  let D : Ω → ℝ := fun ω ↦ if (X (n + 1) ω : ℤ) = (X n ω : ℤ) - 1 then 1 else 0
  have hU_meas : Measurable U :=
    measurable_const.ite (measurableSet_eq_fun (hXm (n + 1)) ((hXm n).add_const 1)) measurable_const
  have hD_meas : Measurable D := measurable_const.ite
    (measurableSet_eq_fun (Measurable.of_discrete.comp (hXm (n + 1)))
      ((Measurable.of_discrete.comp (hXm n)).sub_const 1)) measurable_const
  have hU_bd : ∀ ω, ‖U ω‖ ≤ 1 := fun ω ↦ by dsimp only [U]; split_ifs <;> norm_num
  have hD_bd : ∀ ω, ‖D ω‖ ≤ 1 := fun ω ↦ by dsimp only [D]; split_ifs <;> norm_num
  have hU_int : Integrable U P := ⟨hU_meas.aestronglyMeasurable, .of_bounded (C := 1)
    (Eventually.of_forall hU_bd)⟩
  have hD_int : Integrable D P := ⟨hD_meas.aestronglyMeasurable, .of_bounded (C := 1)
    (Eventually.of_forall hD_bd)⟩
  have hUD_le : ∀ ω, U ω + D ω ≤ 1 := fun ω ↦ by
    dsimp only [U, D]; split_ifs with h1 h2 <;> [omega; norm_num; norm_num; norm_num]
  have hUD_int_eq : ∫ ω, (1 - (U ω + D ω)) ∂P = 0 := by
    let rhsU : Ω → ℝ := fun ω ↦ if X n ω = 0 then 1
      else if X n ω < runningMax X n ω then 1 / 2 else 1 / (1 + c)
    let rhsD : Ω → ℝ := fun ω ↦ if X n ω = 0 then 0
      else if X n ω < runningMax X n ω then 1 / 2 else c / (1 + c)
    have hEq0 : MeasurableSet {ω | X n ω = 0} := measurableSet_eq_fun (hXm n) measurable_const
    have hLtR : MeasurableSet {ω | X n ω < runningMax X n ω} := measurableSet_lt (hXm n) (hRm n)
    have hR1 : Integrable rhsU P :=
      ⟨(measurable_const.ite hEq0
          (measurable_const.ite hLtR measurable_const)).aestronglyMeasurable,
        .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
          dsimp only [rhsU]; split_ifs
          · norm_num
          · norm_num
          · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact (div_le_one (by linarith)).mpr (by linarith))⟩
    have hR2 : Integrable rhsD P :=
      ⟨(measurable_const.ite hEq0
          (measurable_const.ite hLtR measurable_const)).aestronglyMeasurable,
        .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
          dsimp only [rhsD]; split_ifs
          · norm_num
          · norm_num
          · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact (div_le_one (by linarith)).mpr (by linarith))⟩
    have hadd_rhs : (fun ω ↦ rhsU ω + rhsD ω) = fun _ ↦ (1 : ℝ) := by
      ext ω; dsimp only [rhsU, rhsD]
      split_ifs
      · norm_num
      · norm_num
      · field_simp [(by linarith : 1 + c ≠ 0)]
    have hsub : ∫ ω, (1 - (U ω + D ω)) ∂P = ∫ ω, (1 : ℝ) ∂P - ∫ ω, (U ω + D ω) ∂P :=
      integral_sub (integrable_const 1) (hU_int.add hD_int)
    rw [hsub, integral_add hU_int hD_int,
      show ∫ ω, U ω ∂P = ∫ ω, rhsU ω ∂P from
        (integral_condExp (ℱ.le n)).symm.trans (integral_congr_ae (hup n)),
      show ∫ ω, D ω ∂P = ∫ ω, rhsD ω ∂P from
        (integral_condExp (ℱ.le n)).symm.trans (integral_congr_ae (hdown n)),
      ← integral_add hR1 hR2, hadd_rhs, sub_self]
  have hstep_ae : ∀ᵐ ω ∂P,
      X (n + 1) ω = X n ω + 1 ∨ (X (n + 1) ω : ℤ) = (X n ω : ℤ) - 1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr (hUD_le ω))
      ((integrable_const 1).sub (hU_int.add hD_int))).mp hUD_int_eq
    filter_upwards [h0] with ω hω
    change 1 - (U ω + D ω) = 0 at hω
    rcases eq_or_ne (X (n + 1) ω) (X n ω + 1) with h1 | h1
    · exact Or.inl h1
    · rcases eq_or_ne (X (n + 1) ω : ℤ) ((X n ω : ℤ) - 1) with h2 | h2
      · exact Or.inr h2
      · simp [U, D, h1, h2] at hω
  let g₁ : Ω → ℝ := fun ω ↦ f (X n ω + 1, max (runningMax X n ω) (X n ω + 1))
  let g₂ : Ω → ℝ := fun ω ↦ f (X n ω - 1, runningMax X n ω)
  have hg₁_sm : StronglyMeasurable[ℱ n] g₁ :=
    (hf.comp (((hadapt n).add_const 1).prodMk
      ((hadaptR n).max ((hadapt n).add_const 1)))).stronglyMeasurable
  have hg₂_sm : StronglyMeasurable[ℱ n] g₂ :=
    (hf.comp (((hadapt n).sub_const 1).prodMk (hadaptR n))).stronglyMeasurable
  have hg₁U_int : Integrable (fun ω ↦ g₁ ω * U ω) P :=
    ⟨((hg₁_sm.mono (ℱ.le n)).mul hU_meas.stronglyMeasurable).aestronglyMeasurable,
      .of_bounded (C := C) (Eventually.of_forall fun ω ↦ by
        rw [norm_mul]; exact (mul_le_mul (hC _) (hU_bd ω) (norm_nonneg _) hC0).trans (by simp))⟩
  have hg₂D_int : Integrable (fun ω ↦ g₂ ω * D ω) P :=
    ⟨((hg₂_sm.mono (ℱ.le n)).mul hD_meas.stronglyMeasurable).aestronglyMeasurable,
      .of_bounded (C := C) (Eventually.of_forall fun ω ↦ by
        rw [norm_mul]; exact (mul_le_mul (hC _) (hD_bd ω) (norm_nonneg _) hC0).trans (by simp))⟩
  have hf_ae : (fun ω ↦ f (X (n + 1) ω, runningMax X (n + 1) ω)) =ᵐ[P]
      fun ω ↦ g₁ ω * U ω + g₂ ω * D ω := by
    filter_upwards [hstep_ae] with ω hω
    rcases hω with h1 | h2
    · have hU1 : U ω = 1 := ite_eq_left h1
      have hD0 : D ω = 0 := ite_eq_right (by omega)
      simp only [g₁, runningMax_succ, h1, hU1, hD0, mul_one, mul_zero, add_zero]
    · have hU0 : U ω = 0 := ite_eq_right (by omega)
      have hD1 : D ω = 1 := ite_eq_left h2
      have hle_max : X n ω - 1 ≤ runningMax X n ω :=
        (Nat.sub_le _ _).trans (le_runningMax X le_rfl ω)
      simp only [g₂, (by omega : X (n + 1) ω = X n ω - 1), runningMax_succ, max_eq_left hle_max,
        hU0, hD1, mul_zero, mul_one, zero_add]
  have hce_comb : P[fun ω ↦ f (X (n + 1) ω, runningMax X (n + 1) ω) | ℱ n] =ᵐ[P]
      fun ω ↦ g₁ ω * P[U | ℱ n] ω + g₂ ω * P[D | ℱ n] ω := by
    refine (condExp_congr_ae (m := ℱ n) hf_ae).trans
      ((condExp_add hg₁U_int hg₂D_int (ℱ n)).trans ?_)
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hg₁_sm hg₁U_int hU_int,
      condExp_mul_of_stronglyMeasurable_left hg₂_sm hg₂D_int hD_int] with ω h1 h2
    rw [Pi.add_apply]; change P[g₁ * U | ℱ n] ω + P[g₂ * D | ℱ n] ω = _; rw [h1, h2]; rfl
  filter_upwards [hce_comb, hup n, hdown n] with ω hω huω hdω
  rw [hω, huω, hdω]
  by_cases hx0 : X n ω = 0
  · rw [ite_eq_left hx0, ite_eq_left hx0, hx0, integral_orrwPairKernel_zero]
    simp [g₁, hx0]
  · have hxpos : 0 < X n ω := Nat.pos_of_ne_zero hx0
    by_cases hxr : X n ω < runningMax X n ω
    · rw [ite_eq_right hx0, ite_eq_right hx0, ite_eq_left hxr, ite_eq_left hxr,
        integral_orrwPairKernel_of_pos_lt c hxpos hxr]
      have hmax : max (runningMax X n ω) (X n ω + 1) = runningMax X n ω := by omega
      simp [g₁, g₂, hmax]; ring
    · have hrx : runningMax X n ω ≤ X n ω := not_lt.mp hxr
      rw [ite_eq_right hx0, ite_eq_right hx0, ite_eq_right hxr, ite_eq_right hxr,
        integral_orrwPairKernel_of_le c hxpos hrx, coe_orrwStepProb_of_pos hc]
      dsimp only [g₁, g₂]; field_simp [(by linarith : 1 + c ≠ 0)]; ring

/-- Any `IsORRW c P ℱ X` on a probability space has joint path law `(X_n, R_n)` equal to
`orrwPairLaw c`. -/
theorem IsORRW.hasLaw_orrwPairLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) :
    HasLaw (fun ω n ↦ (X n ω, runningMax X n ω)) (orrwPairLaw c) P := by
  let : TopologicalSpace (ℕ × ℕ) := ⊥
  let : DiscreteTopology (ℕ × ℕ) := ⟨rfl⟩
  let : BorelSpace (ℕ × ℕ) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_unique fun s _ ↦ s.to_countable.measurableSet⟩
  let Y : ℕ → Ω → ℕ × ℕ := fun n ω ↦ (X n ω, runningMax X n ω)
  have hYm : ∀ n, StronglyMeasurable (Y n) := fun n ↦
    ((hX.2.2.adapted n).mono (ℱ.le n) le_rfl).stronglyMeasurable
  have hle : Filtration.natural Y hYm ≤ ℱ := fun k ↦
    iSup_le fun j ↦ iSup_le fun hj ↦
      ((hX.2.2.adapted j).mono (ℱ.mono hj) le_rfl).comap_le
  have hmc : IsMarkovChain (Filtration.natural Y hYm) Y (orrwPairKernel c) P :=
    hX.2.2.mono hle (Filtration.stronglyAdapted_natural hYm).adapted
  have hY0 : ∀ᵐ ω ∂P, Y 0 ω = (0, 0) := by
    filter_upwards [hX.2.1] with ω hω
    simp [Y, runningMax_zero, hω]
  have hmap0 : P.map (Y 0) = Measure.dirac (0, 0) := by
    rw [Measure.map_congr hY0, Measure.map_const, measure_univ, one_smul]
  exact (hasLaw_markovChainLaw_iff_isMarkovChain_natural (Measure.dirac (0, 0)) hYm).mpr
    ⟨hmap0, hmc⟩

/-- Any `IsORRW c P ℱ X` on a probability space has path law `orrwLaw c`. -/
theorem IsORRW.hasLaw_orrwLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) :
    HasLaw (fun ω n ↦ X n ω) (orrwLaw c) P := by
  have hπ : Measurable (fun (w : ℕ → ℕ × ℕ) n ↦ (w n).1) :=
    Measurable.of_eval fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  exact (hasLaw_map hπ.aemeasurable).comp hX.hasLaw_orrwPairLaw

private lemma ae_bernoulliMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a b : α} (q : unitInterval) {P : α → Prop} (ha : P a) (hb : P b) :
    ∀ᵐ y ∂bernoulliMeasure a b q, P y := by
  rw [ae_iff, bernoulliMeasure_def, add_apply, smul_apply, smul_apply]
  have hda : Measure.dirac a {y | ¬P y} = 0 :=
    measure_mono_null (t := ({a} : Set α)ᶜ)
      (fun y (hy : ¬P y) (hya : y ∈ ({a} : Set α)) ↦
        hy ((Set.mem_singleton_iff.mp hya).symm ▸ ha))
      (by rw [Measure.dirac_apply' _ (measurableSet_singleton a).compl]; simp)
  have hdb : Measure.dirac b {y | ¬P y} = 0 :=
    measure_mono_null (t := ({b} : Set α)ᶜ)
      (fun y (hy : ¬P y) (hyb : y ∈ ({b} : Set α)) ↦
        hy ((Set.mem_singleton_iff.mp hyb).symm ▸ hb))
      (by rw [Measure.dirac_apply' _ (measurableSet_singleton b).compl]; simp)
  rw [hda, hdb, smul_zero, smul_zero, add_zero]

private def PairGoodStep (p q : ℕ × ℕ) : Prop :=
  q.2 = max p.2 q.1 ∧
    ((q.1 : ℤ) = (p.1 : ℤ) + 1 ∨ (q.1 : ℤ) = (p.1 : ℤ) - 1) ∧
    (p.1 = 0 → q.1 = 1) ∧
    q.1 ≤ q.2

private lemma orrwPairKernel_ae_pairGoodStep (c : ℝ) {p : ℕ × ℕ} (hp : p.1 ≤ p.2) :
    ∀ᵐ q ∂orrwPairKernel c p, PairGoodStep p q := by
  rcases p with ⟨x, r⟩
  dsimp only at hp
  by_cases hx0 : x = 0
  · subst hx0
    rw [orrwPairKernel_apply_zero, ae_dirac_iff MeasurableSet.of_discrete]
    refine ⟨rfl, Or.inl rfl, fun _ ↦ rfl, le_max_right r 1⟩
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    by_cases hxr : x < r
    · rw [orrwPairKernel_apply_of_pos_lt c hxpos hxr]
      refine ae_bernoulliMeasure _ ?_ ?_
      · refine ⟨by simp; omega, Or.inl (by push_cast; ring), fun h ↦ absurd h hx0, by omega⟩
      · refine ⟨by simp; omega, Or.inr (by omega), fun h ↦ absurd h hx0, by omega⟩
    · have hrx : r ≤ x := not_lt.mp hxr
      have hxr_eq : x = r := le_antisymm hp hrx
      rw [orrwPairKernel_apply_of_le c hxpos hrx]
      refine ae_bernoulliMeasure _ ?_ ?_
      · refine ⟨rfl, Or.inl (by push_cast; ring), fun h ↦ absurd h hx0, le_max_right r (x + 1)⟩
      · refine ⟨by simp; omega, Or.inr (by omega), fun h ↦ absurd h hx0, by omega⟩

private lemma orrwPairLaw_ae_step_of_le (c : ℝ) (n : ℕ)
    (hle : ∀ᵐ w ∂orrwPairLaw c, (w n).1 ≤ (w n).2) :
    ∀ᵐ w ∂orrwPairLaw c, PairGoodStep (w n) (w (n + 1)) := by
  rw [ae_iff]
  have hmeas : Measurable fun w : ℕ → ℕ × ℕ ↦ (w n, w (n + 1)) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  have hpre : {w : ℕ → ℕ × ℕ | ¬PairGoodStep (w n) (w (n + 1))} =
      (fun w ↦ (w n, w (n + 1))) ⁻¹' {p : (ℕ × ℕ) × (ℕ × ℕ) | ¬PairGoodStep p.1 p.2} := rfl
  rw [hpre, ← Measure.map_apply hmeas MeasurableSet.of_discrete, orrwPairLaw,
    markovChainLaw_map_pair_succ (Measure.dirac (0, 0)) (orrwPairKernel c) n,
    Measure.compProd_apply MeasurableSet.of_discrete]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have hmap_le : ∀ᵐ a ∂((orrwPairLaw c).map fun w ↦ w n), a.1 ≤ a.2 := by
    rw [ae_iff, Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete]
    exact ae_iff.mp hle
  filter_upwards [hmap_le] with a ha
  simpa [ae_iff] using orrwPairKernel_ae_pairGoodStep c ha

private lemma orrwPairLaw_ae_le_and_step (c : ℝ) (n : ℕ) :
    ∀ᵐ w ∂orrwPairLaw c,
      (w n).1 ≤ (w n).2 ∧ (w n).2 ≤ n ∧ PairGoodStep (w n) (w (n + 1)) := by
  have hle : ∀ k, ∀ᵐ w ∂orrwPairLaw c, (w k).1 ≤ (w k).2 ∧ (w k).2 ≤ k := by
    intro k
    induction k with
    | zero =>
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (orrwPairKernel c) (0, 0)] with w hw
      simp [hw]
    | succ k ih =>
      have hgood := orrwPairLaw_ae_step_of_le c k (ih.mono fun w hw ↦ hw.1)
      filter_upwards [ih, hgood] with w hw hg
      refine ⟨hg.2.2.2, ?_⟩
      rcases hg.2.1 with h1 | h1
      · have h2 : (w (k + 1)).1 = (w k).1 + 1 := by omega
        rw [hg.1, h2]
        exact max_le (hw.2.trans (Nat.le_succ k)) (Nat.add_le_add_right hw.1 1 |>.trans
          (Nat.add_le_add_right hw.2 1))
      · have h2 : (w (k + 1)).1 ≤ (w k).1 := by omega
        rw [hg.1, max_eq_left (h2.trans hw.1)]
        exact hw.2.trans (Nat.le_succ k)
  have hgood := orrwPairLaw_ae_step_of_le c n ((hle n).mono fun w hw ↦ hw.1)
  filter_upwards [hle n, hgood] with w hw hg
  exact ⟨hw.1, hw.2, hg⟩

private lemma orrwPairLaw_ae_snd_eq_runningMax (c : ℝ) :
    ∀ᵐ w ∂orrwPairLaw c, ∀ n, (w n).2 = runningMax (fun k u ↦ (u k).1) n w := by
  have hall : ∀ᵐ w ∂orrwPairLaw c, w 0 = (0, 0) ∧ ∀ n, PairGoodStep (w n) (w (n + 1)) :=
    (markovChainLaw_dirac_ae_apply_zero (orrwPairKernel c) (0, 0)).and
      (ae_all_iff.mpr fun n ↦ (orrwPairLaw_ae_le_and_step c n).mono fun w hw ↦ hw.2.2)
  filter_upwards [hall] with w ⟨hw0, hstep⟩ n
  induction n with
  | zero => simp [hw0, runningMax_zero]
  | succ n ih => rw [runningMax_succ, ← ih]; exact (hstep n).1

private def orrwCoordPair (n : ℕ) (ω : ℕ → ℕ) : ℕ × ℕ :=
  (ω n, runningMax (fun k u ↦ u k) n ω)

private lemma measurable_orrwCoordPair (n : ℕ) : Measurable (orrwCoordPair n) :=
  (measurable_pi_apply n).prodMk (measurable_runningMax n fun m _ ↦ measurable_pi_apply m)

private lemma piLE_eq_comap_orrwCoordPair (n : ℕ) :
    Filtration.piLE (X := fun _ : ℕ ↦ ℕ) n =
      MeasurableSpace.comap (fun (ω : ℕ → ℕ) (i : Fin (n + 1)) ↦ orrwCoordPair i.1 ω)
        inferInstance := by
  rw [Filtration.piLE_eq_comap_prefix]
  let f₁ : (ℕ → ℕ) → Fin (n + 1) → ℕ := fun ω i ↦ ω i.1
  let f₂ : (ℕ → ℕ) → Fin (n + 1) → ℕ × ℕ := fun ω i ↦ orrwCoordPair i.1 ω
  refine le_antisymm ?_ ?_
  · refine Measurable.comap_le (@Measurable.of_eval _ _ _
        (MeasurableSpace.comap f₂ inferInstance) (fun _ ↦ inferInstance) f₁ fun i ↦ ?_)
    have hYi : @Measurable (ℕ → ℕ) (ℕ × ℕ) (MeasurableSpace.comap f₂ inferInstance) inferInstance
        (orrwCoordPair i.1) := (measurable_pi_apply i).comp (comap_measurable f₂)
    exact measurable_fst.comp hYi
  · refine Measurable.comap_le (@Measurable.of_eval _ _ _
        (MeasurableSpace.comap f₁ inferInstance) (fun _ ↦ inferInstance) f₂ fun i ↦ ?_)
    have hcoord : ∀ j ≤ i.1, @Measurable (ℕ → ℕ) ℕ (MeasurableSpace.comap f₁ inferInstance)
        inferInstance (fun ω ↦ ω j) := fun j hj ↦
      (measurable_pi_apply (⟨j, lt_of_le_of_lt hj i.2⟩ : Fin (n + 1))).comp (comap_measurable f₁)
    exact (hcoord i.1 le_rfl).prodMk
      (@measurable_runningMax _ (MeasurableSpace.comap f₁ inferInstance) _ i.1 hcoord)

/-- The canonical coordinate process under `orrwLaw c` satisfies `IsORRW`. -/
theorem isORRW_orrwLaw (c : ℝ) :
    IsORRW c (orrwLaw c) Filtration.piLE (fun n (ω : ℕ → ℕ) ↦ ω n) := by
  have hπ : Measurable (fun (w : ℕ → ℕ × ℕ) n ↦ (w n).1) :=
    Measurable.of_eval fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have hYpath : Measurable (fun ω n ↦ orrwCoordPair n ω) :=
    Measurable.of_eval measurable_orrwCoordPair
  have hΦ : (fun (w : ℕ → ℕ × ℕ) n ↦ orrwCoordPair n (fun m ↦ (w m).1)) =ᵐ[orrwPairLaw c] id := by
    filter_upwards [orrwPairLaw_ae_snd_eq_runningMax c] with w hw
    ext n <;> [rfl; exact (hw n).symm]
  have hlaw : HasLaw (fun ω n ↦ orrwCoordPair n ω) (orrwPairLaw c) (orrwLaw c) := by
    refine ⟨hYpath.aemeasurable, ?_⟩
    rw [orrwLaw, Measure.map_map hYpath hπ]
    change (orrwPairLaw c).map (fun (w : ℕ → ℕ × ℕ) n ↦ orrwCoordPair n (fun m ↦ (w m).1)) =
      orrwPairLaw c
    rw [Measure.map_congr hΦ, Measure.map_id]
  have hmc : IsMarkovChain Filtration.piLE orrwCoordPair (orrwPairKernel c) (orrwLaw c) :=
    (isMarkovChain_iff_prefix_recursion piLE_eq_comap_orrwCoordPair).mpr
      ((hasLaw_markovChainLaw_iff (Measure.dirac (0, 0)) (orrwPairKernel c)
        (fun n ↦ (measurable_orrwCoordPair n).aemeasurable)).mp hlaw).2
  have hinit : ∀ᵐ ω ∂orrwLaw c, (ω 0 : ℕ) = 0 := by
    have h0 : ∀ᵐ w ∂orrwPairLaw c, (w 0).1 = 0 :=
      (markovChainLaw_dirac_ae_apply_zero (orrwPairKernel c) (0, 0)).mono fun _ h ↦ by simp [h]
    rw [orrwLaw]
    exact (ae_map_iff hπ.aemeasurable
      ((measurableSet_singleton 0).preimage (measurable_pi_apply 0))).2 h0
  exact ⟨Filtration.adapted_piLE, hinit, hmc⟩

/-- Any `IsORRW c P ℱ X` takes almost-surely nearest-neighbor `±1` steps at every time `n`. -/
theorem IsORRW.ae_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n : ℕ) :
    ∀ᵐ ω ∂P, (X (n + 1) ω : ℤ) = (X n ω : ℤ) + 1 ∨ (X (n + 1) ω : ℤ) = (X n ω : ℤ) - 1 := by
  have hm : MeasurableSet {w : ℕ → ℕ × ℕ |
      ((w (n + 1)).1 : ℤ) = ((w n).1 : ℤ) + 1 ∨ ((w (n + 1)).1 : ℤ) = ((w n).1 : ℤ) - 1} := by
    change MeasurableSet ((fun w : ℕ → ℕ × ℕ ↦ (w n, w (n + 1))) ⁻¹'
      {p : (ℕ × ℕ) × (ℕ × ℕ) | (p.2.1 : ℤ) = (p.1.1 : ℤ) + 1 ∨ (p.2.1 : ℤ) = (p.1.1 : ℤ) - 1})
    exact MeasurableSet.of_discrete.preimage
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
  exact (hX.hasLaw_orrwPairLaw.ae_iff (measurableSet_setOfPred.1 hm)).2
    ((orrwPairLaw_ae_le_and_step c n).mono fun _ hw ↦ hw.2.2.2.1)

/-- At time `n`, if `X_n = 0`, then `X_{n+1} = 1` almost surely for any `IsORRW`. -/
theorem IsORRW.ae_step_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n : ℕ) :
    ∀ᵐ ω ∂P, X n ω = 0 → X (n + 1) ω = 1 := by
  have hm : MeasurableSet {w : ℕ → ℕ × ℕ | (w n).1 = 0 → (w (n + 1)).1 = 1} := by
    change MeasurableSet ((fun w : ℕ → ℕ × ℕ ↦ (w n, w (n + 1))) ⁻¹'
      {p : (ℕ × ℕ) × (ℕ × ℕ) | p.1.1 = 0 → p.2.1 = 1})
    exact MeasurableSet.of_discrete.preimage
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
  exact (hX.hasLaw_orrwPairLaw.ae_iff (measurableSet_setOfPred.1 hm)).2
    ((orrwPairLaw_ae_le_and_step c n).mono fun _ hw ↦ hw.2.2.2.2.1)

/-- For any `IsORRW`, `runningMax X n ω ≤ n` almost surely at every time `n`. -/
theorem IsORRW.ae_runningMax_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n : ℕ) :
    ∀ᵐ ω ∂P, runningMax X n ω ≤ n := by
  have hm : MeasurableSet {w : ℕ → ℕ × ℕ | (w n).2 ≤ n} :=
    (MeasurableSet.of_discrete (s := {p : ℕ × ℕ | p.2 ≤ n})).preimage (measurable_pi_apply n)
  exact (hX.hasLaw_orrwPairLaw.ae_iff (measurableSet_setOfPred.1 hm)).2
    ((orrwPairLaw_ae_le_and_step c n).mono fun _ hw ↦ hw.2.1)

/-- For any `IsORRW`, `runningMax X (n + 1)` equals either `runningMax X n` or
`runningMax X n + 1` almost surely. -/
theorem IsORRW.ae_runningMax_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n : ℕ) :
    ∀ᵐ ω ∂P, runningMax X (n + 1) ω = runningMax X n ω ∨
      runningMax X (n + 1) ω = runningMax X n ω + 1 := by
  filter_upwards [hX.ae_step n] with ω hω
  rw [runningMax_succ]
  have hle : X n ω ≤ runningMax X n ω := le_runningMax X le_rfl ω
  rcases hω with h | h
  · rw [(by omega : X (n + 1) ω = X n ω + 1)]; omega
  · exact Or.inl (max_eq_left ((by omega : X (n + 1) ω ≤ X n ω).trans hle))

end ORRWKernelAndLaw

/-! ### 3. Range hitting times, waiting times, and Lemma 3.3 PGFs -/

section RangeTimesAndPGF

/-- First time `S_k = inf {n ≥ 0 : R_n = k}` that the running maximum reaches `k`. -/
noncomputable def rangeHitTime {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (runningMax X) {k} 0

/-- Definitional unfolding of `rangeHitTime`. -/
theorem rangeHitTime_def {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) :
    rangeHitTime X k = hittingAfter (runningMax X) {k} 0 := by rfl

/-- Waiting time `T_i = S_{i+1} - S_i` between consecutive range records (with `⊤` if either
hitting time is infinite). -/
noncomputable def rangeWaitTime {Ω : Type*} (X : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) : WithTop ℕ :=
  match rangeHitTime X i ω, rangeHitTime X (i + 1) ω with
  | Option.some a, Option.some b => ((b - a : ℕ) : WithTop ℕ)
  | _, _ => ⊤

/-- Definitional unfolding of `rangeWaitTime`. -/
theorem rangeWaitTime_def {Ω : Type*} (X : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) :
    rangeWaitTime X i ω =
      match rangeHitTime X i ω, rangeHitTime X (i + 1) ω with
      | Option.some a, Option.some b => ((b - a : ℕ) : WithTop ℕ)
      | _, _ => ⊤ := by rfl

@[simp]
private lemma rangeWaitTime_coe_coe {Ω : Type*} {X : ℕ → Ω → ℕ} {i a b : ℕ} {ω : Ω}
    (ha : rangeHitTime X i ω = (a : WithTop ℕ))
    (hb : rangeHitTime X (i + 1) ω = (b : WithTop ℕ)) :
    rangeWaitTime X i ω = ((b - a : ℕ) : WithTop ℕ) := by
  rw [rangeWaitTime_def, ha, hb]; rfl

@[simp]
private lemma rangeWaitTime_coe_top {Ω : Type*} {X : ℕ → Ω → ℕ} {i a : ℕ} {ω : Ω}
    (ha : rangeHitTime X i ω = (a : WithTop ℕ))
    (hb : rangeHitTime X (i + 1) ω = ⊤) :
    rangeWaitTime X i ω = ⊤ := by
  rw [rangeWaitTime_def, ha, hb]

/-- `rangeHitTime X k` is an `ℱ`-stopping time whenever `X` is `ℱ`-adapted. -/
theorem isStoppingTime_rangeHitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ} (hX : Adapted ℱ X) (k : ℕ) :
    IsStoppingTime ℱ (rangeHitTime X k) :=
  (adapted_runningMax hX).isStoppingTime_hittingAfter (measurableSet_singleton k)

private def ORRWGoodPath {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) : Prop :=
  X 0 ω = 0 ∧
    (∀ m, (X (m + 1) ω : ℤ) = (X m ω : ℤ) + 1 ∨ (X (m + 1) ω : ℤ) = (X m ω : ℤ) - 1) ∧
    (∀ m, X m ω = 0 → X (m + 1) ω = 1) ∧
    (∀ m, runningMax X (m + 1) ω = runningMax X m ω ∨
      runningMax X (m + 1) ω = runningMax X m ω + 1)

private lemma IsORRW.ae_goodPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) :
    ∀ᵐ ω ∂P, ORRWGoodPath X ω :=
  hX.2.1.and ((ae_all_iff.mpr hX.ae_step).and
    ((ae_all_iff.mpr hX.ae_step_zero).and (ae_all_iff.mpr hX.ae_runningMax_step)))

private lemma goodPath_runningMax_zero {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) : runningMax X 0 ω = 0 := by
  rw [runningMax_zero, hω.1]

private lemma goodPath_runningMax_one {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) : runningMax X 1 ω = 1 := by
  rw [runningMax_succ, runningMax_zero, hω.1, hω.2.2.1 0 hω.1]
  simp

private lemma goodPath_exists_runningMax_eq {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) {k n : ℕ} (hk : k ≤ runningMax X n ω) :
    ∃ j ≤ n, runningMax X j ω = k := by
  induction n generalizing k with
  | zero =>
    rw [goodPath_runningMax_zero hω] at hk
    exact ⟨0, le_rfl, by rw [goodPath_runningMax_zero hω]; omega⟩
  | succ n ih =>
    rcases le_or_gt k (runningMax X n ω) with hle | hgt
    · obtain ⟨j, hj, hjk⟩ := ih hle
      exact ⟨j, hj.trans (Nat.le_succ n), hjk⟩
    · rcases hω.2.2.2 n with heq | hsucc
      · rw [heq] at hk; omega
      · rw [hsucc] at hk; exact ⟨n + 1, le_rfl, by omega⟩

private lemma goodPath_rangeHitTime_le_iff {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) (k n : ℕ) :
    rangeHitTime X k ω ≤ (n : WithTop ℕ) ↔ k ≤ runningMax X n ω := by
  constructor
  · intro hle
    have hne : rangeHitTime X k ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    cases ha : rangeHitTime X k ω with
    | top => exact absurd ha hne
    | coe a =>
      have han : a ≤ n := WithTop.coe_le_coe.mp (ha ▸ hle)
      have hmem : runningMax X a ω = k := by
        have hm := hittingAfter_mem_set_of_ne_top (u := runningMax X) (s := {k}) (n := 0)
          (ω := ω) (by rw [← rangeHitTime_def]; exact hne)
        have huntop : (hittingAfter (runningMax X) {k} 0 ω).untopA = a := by
          rw [← rangeHitTime_def, ha]; rfl
        rwa [huntop] at hm
      exact hmem ▸ runningMax_mono X ω han
  · intro hk
    obtain ⟨j, hjn, hj⟩ := goodPath_exists_runningMax_eq hω hk
    exact (hittingAfter_le_of_mem (u := runningMax X) (s := {k}) (n := 0) (i := j)
      (Nat.zero_le j) hj).trans (WithTop.coe_le_coe.mpr hjn)

private lemma goodPath_rangeHitTime_zero {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) : rangeHitTime X 0 ω = 0 :=
  le_antisymm ((goodPath_rangeHitTime_le_iff hω 0 0).mpr (Nat.zero_le _))
    (by rw [rangeHitTime_def]; exact le_hittingAfter ω)

private lemma goodPath_rangeHitTime_one {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) : rangeHitTime X 1 ω = 1 := by
  refine le_antisymm
    ((goodPath_rangeHitTime_le_iff hω 1 1).mpr (by rw [goodPath_runningMax_one hω])) ?_
  by_contra hlt
  push Not at hlt
  have hle : rangeHitTime X 1 ω ≤ (0 : WithTop ℕ) := by
    cases h : rangeHitTime X 1 ω with
    | top => rw [h] at hlt; exact absurd (WithTop.coe_lt_top 1) (not_lt.mpr hlt.le)
    | coe a =>
      rw [h] at hlt
      have ha0 : a = 0 := Nat.lt_one_iff.mp (WithTop.coe_lt_coe.mp hlt)
      simp [ha0]
  have h10 := (goodPath_rangeHitTime_le_iff hω 1 0).mp hle
  rw [goodPath_runningMax_zero hω] at h10
  omega

private lemma goodPath_state_at_rangeHitTime {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) {i a : ℕ} (hi : 1 ≤ i) (ha : rangeHitTime X i ω = (a : WithTop ℕ)) :
    1 ≤ a ∧ X a ω = i ∧ runningMax X a ω = i := by
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have hle := (goodPath_rangeHitTime_le_iff hω i 0).mp (by rw [ha, (by omega : a = 0)])
    rw [goodPath_runningMax_zero hω] at hle
    omega
  have hmem : runningMax X a ω = i := by
    have hm := hittingAfter_mem_set_of_ne_top (u := runningMax X) (s := {i}) (n := 0) (ω := ω)
      (by rw [← rangeHitTime_def, ha]; exact WithTop.coe_ne_top)
    have huntop : (hittingAfter (runningMax X) {i} 0 ω).untopA = a := by
      rw [← rangeHitTime_def, ha]; rfl
    rwa [huntop] at hm
  have hlt : runningMax X (a - 1) ω ≠ i := by
    refine notMem_of_lt_hittingAfter (u := runningMax X) (s := {i}) (n := 0)
      (k := a - 1) (ω := ω) ?_ (Nat.zero_le _)
    rw [← rangeHitTime_def, ha]
    exact WithTop.coe_lt_coe.mpr (Nat.sub_lt ha_pos Nat.zero_lt_one)
  have hstepR := hω.2.2.2 (a - 1)
  rw [Nat.sub_add_cancel ha_pos, hmem] at hstepR
  have hprev : runningMax X (a - 1) ω = i - 1 := by omega
  have hXeq : X a ω = i := by
    have hsucc := runningMax_succ X (a - 1) ω
    rw [Nat.sub_add_cancel ha_pos, hmem, hprev] at hsucc
    omega
  exact ⟨ha_pos, hXeq, hmem⟩

private lemma goodPath_rangeHitTime_lt {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    {i j a b : ℕ} (hij : i < j) (hRa : runningMax X a ω = i)
    (hRb : runningMax X b ω = j) : a < b := by
  by_contra hba
  have hmono := runningMax_mono X ω (Nat.le_of_not_lt hba)
  dsimp only at hmono; rw [hRa, hRb] at hmono; omega

private lemma goodPath_rangeWaitTime_eq_hittingAfter {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) {i a : ℕ} (ha : rangeHitTime X i ω = (a : WithTop ℕ)) :
    rangeWaitTime X i ω = hittingAfter (fun k w ↦ w k) {(i + 1, i + 1)} 0
      (processShift (fun n u ↦ (X n u, runningMax X n u)) a ω) := by
  let Y : ℕ → Ω → ℕ × ℕ := fun n u ↦ (X n u, runningMax X n u)
  have hRa : runningMax X a ω = i := by
    have hm := hittingAfter_mem_set_of_ne_top (u := runningMax X) (s := {i}) (n := 0) (ω := ω)
      (by rw [← rangeHitTime_def, ha]; exact WithTop.coe_ne_top)
    have huntop : (hittingAfter (runningMax X) {i} 0 ω).untopA = a := by
      rw [← rangeHitTime_def, ha]; rfl
    rwa [huntop] at hm
  cases hhit : hittingAfter (fun k w ↦ w k) {(i + 1, i + 1)} 0 (processShift Y a ω) with
  | top =>
    have hS : rangeHitTime X (i + 1) ω = ⊤ := by
      by_contra hne
      cases hb : rangeHitTime X (i + 1) ω with
      | top => exact hne hb
      | coe b =>
        have hsb := goodPath_state_at_rangeHitTime hω (by omega) hb
        have hab := goodPath_rangeHitTime_lt (Nat.lt_succ_self i) hRa hsb.2.2
        have hmem : processShift Y a ω (b - a) ∈ ({(i + 1, i + 1)} : Set (ℕ × ℕ)) := by
          simp only [Y, processShift_apply, Nat.add_sub_cancel' hab.le, Set.mem_singleton_iff]
          exact Prod.ext hsb.2.1 hsb.2.2
        have hle := hittingAfter_le_of_mem (u := fun k (w : ℕ → ℕ × ℕ) ↦ w k)
          (s := {(i + 1, i + 1)}) (n := 0) (i := b - a) (Nat.zero_le _) hmem
        rw [hhit] at hle
        exact WithTop.top_ne_coe (le_antisymm le_top hle).symm
    exact rangeWaitTime_coe_top ha hS
  | coe m =>
    have hm_mem : Y (a + m) ω = (i + 1, i + 1) := by
      have hm := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → ℕ × ℕ) ↦ w k)
        (s := {(i + 1, i + 1)}) (n := 0) (ω := processShift Y a ω)
        (by rw [hhit]; exact WithTop.coe_ne_top)
      have huntop : (hittingAfter (fun k w ↦ w k) {(i + 1, i + 1)} 0
          (processShift Y a ω)).untopA = m := by rw [hhit]; rfl
      rw [huntop, Set.mem_singleton_iff, processShift_apply] at hm
      exact hm
    have hS_le : rangeHitTime X (i + 1) ω ≤ ((a + m : ℕ) : WithTop ℕ) :=
      (goodPath_rangeHitTime_le_iff hω (i + 1) (a + m)).mpr
        (by have h2 : (Y (a + m) ω).2 = i + 1 := congrArg Prod.snd hm_mem; dsimp [Y] at h2; omega)
    have hS_ne : rangeHitTime X (i + 1) ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hS_le
    cases hb : rangeHitTime X (i + 1) ω with
    | top => exact absurd hb hS_ne
    | coe b =>
      have hsb := goodPath_state_at_rangeHitTime hω (by omega) hb
      have hab := goodPath_rangeHitTime_lt (Nat.lt_succ_self i) hRa hsb.2.2
      have hmem : processShift Y a ω (b - a) ∈ ({(i + 1, i + 1)} : Set (ℕ × ℕ)) := by
        simp only [Y, processShift_apply, Nat.add_sub_cancel' hab.le, Set.mem_singleton_iff]
        exact Prod.ext hsb.2.1 hsb.2.2
      have hm_le : (m : WithTop ℕ) ≤ ((b - a : ℕ) : WithTop ℕ) := by
        calc (m : WithTop ℕ)
            = hittingAfter (fun k w ↦ w k) {(i + 1, i + 1)} 0 (processShift Y a ω) := hhit.symm
          _ ≤ ((b - a : ℕ) : WithTop ℕ) := hittingAfter_le_of_mem (Nat.zero_le _) hmem
      have hba_le_m : b ≤ a + m := WithTop.coe_le_coe.mp (hb ▸ hS_le)
      have hm_le' : m ≤ b - a := WithTop.coe_le_coe.mp hm_le
      have hm_eq : b - a = m := by omega
      rw [rangeWaitTime_coe_coe ha hb, hm_eq]
      rfl

private lemma hitTimePow_nonneg {s : ℝ} (hs : 0 ≤ s) (τ : WithTop ℕ) : 0 ≤ hitTimePow s τ := by
  cases τ with | top => simp [hitTimePow_top] | coe n => simp [hitTimePow_coe, pow_nonneg hs n]

private lemma hitTimePow_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : WithTop ℕ) :
    hitTimePow s τ ≤ 1 := by
  cases τ with | top => simp [hitTimePow_top] | coe n => simp [hitTimePow_coe, pow_le_one₀ hs0 hs1]

/-- For any `IsORRW`, `rangeHitTime X k ω ≤ n ↔ k ≤ runningMax X n ω` almost surely. -/
theorem IsORRW.rangeHitTime_le_iff_le_runningMax_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (k n : ℕ) :
    ∀ᵐ ω ∂P, rangeHitTime X k ω ≤ (n : WithTop ℕ) ↔ k ≤ runningMax X n ω :=
  hX.ae_goodPath.mono fun _ hω ↦ goodPath_rangeHitTime_le_iff hω k n

/-- For any `IsORRW`, `rangeHitTime X 0 = 0` almost surely. -/
theorem IsORRW.rangeHitTime_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) :
    ∀ᵐ ω ∂P, rangeHitTime X 0 ω = 0 :=
  hX.ae_goodPath.mono fun _ hω ↦ goodPath_rangeHitTime_zero hω

/-- For any `IsORRW`, `rangeHitTime X 1 = 1` almost surely. -/
theorem IsORRW.rangeHitTime_one_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) :
    ∀ᵐ ω ∂P, rangeHitTime X 1 ω = 1 :=
  hX.ae_goodPath.mono fun _ hω ↦ goodPath_rangeHitTime_one hω

/-- Closed-form generating function of the hitting time of `(i + 1, i + 1)` under
`orrwPairKernel c` started from `(x, i)` (`0 < c`, `1 ≤ i`, `x ≤ i`, `0 < s < 1`). -/
theorem orrwPairKernel_hitBeforeGenFun_eq {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 1 ≤ i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {x : ℕ} (hx : x ≤ i) :
    (orrwPairKernel c).hitBeforeGenFun {(i + 1, i + 1)} ∅ (x, i) s =
      GFun c (i : ℝ) s * reflectedWalkGenFun 0 (i : ℤ) (x : ℤ) s := by
  have hsabs : |s| < 1 := abs_lt.mpr ⟨by linarith, hs1⟩
  let H : ℕ → ℝ := fun z ↦ (orrwPairKernel c).hitBeforeGenFun {(i + 1, i + 1)} ∅ (z, i) s
  have hH0 : H 0 = s * H 1 := by
    have hnot : (0, i) ∉ ({(i + 1, i + 1)} : Set (ℕ × ℕ)) ∪ ∅ := by simp
    have h := (orrwPairKernel c).hitBeforeGenFun_eq_mul_integral
      (measurableSet_singleton _) MeasurableSet.empty hnot hsabs
    rwa [integral_orrwPairKernel_zero, show max i 1 = i by omega] at h
  have hH_rec : ∀ z : ℕ, 0 < z → z < i → H z = (s / 2) * H (z + 1) + (s / 2) * H (z - 1) := by
    intro z hz0 hzi
    have hnot : (z, i) ∉ ({(i + 1, i + 1)} : Set (ℕ × ℕ)) ∪ ∅ := by
      simp only [Set.union_empty, Set.mem_singleton_iff, Prod.mk.injEq]; intro h; omega
    have h := (orrwPairKernel c).hitBeforeGenFun_eq_mul_integral
      (measurableSet_singleton _) MeasurableSet.empty hnot hsabs
    rw [integral_orrwPairKernel_of_pos_lt c hz0 hzi] at h; dsimp only [H]; linarith
  let w : ℤ → ℝ := fun z ↦ H z.toNat + (1 - H i) * reflectedWalkGenFun 0 (i : ℤ) z s
  have hwi : w (i : ℤ) = 1 := by
    dsimp only [w]; rw [Int.toNat_natCast, reflectedWalkGenFun_self 0 (i : ℤ) hs0 hs1]; ring
  have hw0 : w (-0) = s * w (-0 + 1) := by
    dsimp only [w]
    rw [neg_zero, zero_add, Int.toNat_zero, show (1 : ℤ).toNat = 1 by rfl]
    have hR0 := reflectedWalkGenFun_neg_boundary 0 (i : ℤ) hs0 hs1
    rw [neg_zero, zero_add] at hR0; rw [hH0, hR0]; ring
  have hw_rec : ∀ z : ℤ, -0 < z → z < (i : ℤ) →
      w z = (s / 2) * w (z + 1) + (s / 2) * w (z - 1) := by
    intro z hz0 hzi
    rw [neg_zero] at hz0
    lift z to ℕ using hz0.le with k
    have hk0 : 0 < k := by omega
    have hki : k < i := Int.ofNat_lt.mp hzi
    have hp1 : (k + 1 : ℤ).toNat = k + 1 := by omega
    have hm1 : (k - 1 : ℤ).toNat = k - 1 := by omega
    have hRz := reflectedWalkGenFun_recurrence 0 (i : ℤ) k hs0 hs1
    dsimp only [w]; rw [Int.toNat_natCast, hp1, hm1, hH_rec k hk0 hki, hRz]; ring
  have hw_eq := eq_reflectedWalkGenFun_of_recurrence (a := 0) (b := (i : ℤ)) (by omega)
    hs0 hs1 hwi hw0 hw_rec
  have hHx_eq : ∀ z : ℕ, z ≤ i → H z = H i * reflectedWalkGenFun 0 (i : ℤ) (z : ℤ) s := by
    intro z hz
    have hwz := hw_eq (z : ℤ) (by omega) (by omega)
    dsimp only [w] at hwz; rw [Int.toNat_natCast] at hwz; linarith
  have hHim1 : H (i - 1) = H i * gFun (i : ℝ) s := by
    rw [hHx_eq (i - 1) (Nat.sub_le i 1), gFun_natCast_eq_reflectedWalkGenFun i hs0 hs1,
      show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega]
  have hHi_step : H i = s * ((1 / (1 + c)) + (c / (1 + c)) * (H i * gFun (i : ℝ) s)) := by
    have hnot : (i, i) ∉ ({(i + 1, i + 1)} : Set (ℕ × ℕ)) ∪ ∅ := by simp
    have h := (orrwPairKernel c).hitBeforeGenFun_eq_mul_integral
      (measurableSet_singleton _) MeasurableSet.empty hnot hsabs
    rw [integral_orrwPairKernel_of_le c (Nat.lt_of_lt_of_le Nat.zero_lt_one hi) le_rfl,
      show max i (i + 1) = i + 1 by omega,
      (orrwPairKernel c).hitBeforeGenFun_of_mem_left (measurableSet_singleton _)
        MeasurableSet.empty (Set.mem_singleton _), coe_orrwStepProb_of_pos hc] at h
    change H i = s * ((1 / (1 + c)) * 1 + (1 - 1 / (1 + c)) * H (i - 1)) at h
    rw [hHim1] at h
    have h1c : 1 + c ≠ 0 := by linarith
    calc H i = s * ((1 / (1 + c)) * 1 + (1 - 1 / (1 + c)) * (H i * gFun (i : ℝ) s)) := h
      _ = s * ((1 / (1 + c)) + (c / (1 + c)) * (H i * gFun (i : ℝ) s)) := by
          field_simp [h1c]; ring
  have hden_eq : 1 + c - c * s * gFun (i : ℝ) s =
      1 + c * phiFun (2 * (i : ℝ) * dFun s) * Real.sqrt (1 - s ^ 2) := by
    rw [gFun_eq_phiFun (i : ℝ) hs0 hs1]; field_simp [hs0.ne']; ring
  have hphi_nn : 0 ≤ phiFun (2 * (i : ℝ) * dFun s) :=
    phiFun_nonneg (mul_nonneg (by positivity) (dFun_pos hs0 hs1).le)
  have hden_pos : 0 < 1 + c - c * s * gFun (i : ℝ) s := by
    rw [hden_eq]; have hsq := Real.sqrt_nonneg (1 - s ^ 2); positivity
  have hHi_eq : H i = GFun c (i : ℝ) s := by
    rw [GFun_def]
    have h1c : 1 + c ≠ 0 := by linarith
    have hmul : (1 + c) * H i = s + c * s * gFun (i : ℝ) s * H i := by
      conv_lhs => rw [hHi_step]
      field_simp [h1c]
    exact (eq_div_iff hden_pos.ne').mpr (by linarith)
  simpa only [H] using (hHx_eq x hx).trans (by rw [hHi_eq])

private lemma tendsto_GFun_one {c : ℝ} (hc : 0 < c) (i : ℕ) :
    Tendsto (fun s ↦ GFun c (i : ℝ) s) (𝓝[<] 1) (𝓝 1) := by
  have hprod : Tendsto (fun s ↦ c * phiFun (2 * (i : ℝ) * dFun s) * Real.sqrt (1 - s ^ 2))
      (𝓝[<] 1) (𝓝 0) := by
    have hsqrt : Tendsto (fun s : ℝ ↦ c * Real.sqrt (1 - s ^ 2)) (𝓝[<] 1) (𝓝 0) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ c * Real.sqrt (1 - s ^ 2)) 1 :=
        continuousAt_const.mul ((continuous_const.sub (continuous_pow 2)).sqrt.continuousAt)
      exact ((by norm_num : c * Real.sqrt (1 - (1 : ℝ) ^ 2) = 0) ▸ hcont.tendsto).mono_left
        nhdsWithin_le_nhds
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
    · filter_upwards [hIoo] with s ⟨hs0, hs1⟩
      have hphi := phiFun_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg i)) (dFun_pos hs0 hs1).le)
      exact mul_nonneg (mul_nonneg hc.le hphi) (Real.sqrt_nonneg _)
    · filter_upwards [hIoo] with s ⟨_, hs1⟩
      have hphi := (phiFun_lt_one (2 * (i : ℝ) * dFun s)).le
      nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg (1 - s ^ 2))]
  have hden : Tendsto (fun s ↦ 1 + c * phiFun (2 * (i : ℝ) * dFun s) * Real.sqrt (1 - s ^ 2))
      (𝓝[<] 1) (𝓝 1) := by simpa only [add_zero] using tendsto_const_nhds.add hprod
  have hdiv : Tendsto (fun s ↦ s / (1 + c * phiFun (2 * (i : ℝ) * dFun s) * Real.sqrt (1 - s ^ 2)))
      (𝓝[<] 1) (𝓝 (1 / 1)) :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
  exact (GFun_eq_phiFun c (i : ℝ) hs0 hs1).symm

private lemma integral_hitTimePow_eq_hitBeforeGenFun {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {B : Set S} (hB : MeasurableSet B) (x : S)
    {s : ℝ} (hs : |s| < 1) :
    ∫ w, hitTimePow s (hittingAfter (fun k u ↦ u k) B 0 w)
        ∂markovChainLaw (Measure.dirac x) κ =
      κ.hitBeforeGenFun B ∅ x s := by
  let μ := markovChainLaw (Measure.dirac x) κ
  have hpow : ∀ n : ℕ,
      {w : ℕ → S | hittingAfter (fun k u ↦ u k) B 0 w = (n : WithTop ℕ)} =
        hitBeforeAtEvent B ∅ n := fun n ↦ by
    ext w
    simp only [Set.mem_ofPred_eq, hitBeforeAtEvent_def, Set.union_empty]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    have hm := hittingAfter_mem_set_of_ne_top (u := fun k (u : ℕ → S) ↦ u k) (s := B) (n := 0)
      (ω := w) (by simp [h])
    have huntop : (hittingAfter (fun k (u : ℕ → S) ↦ u k) B 0 w).untopA = n := by rw [h]; rfl
    rwa [huntop] at hm
  have hint_fn : ∀ w : ℕ → S,
      hitTimePow s (hittingAfter (fun k u ↦ u k) B 0 w) =
        ∑' n : ℕ, (hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w := fun w ↦ by
    cases h : hittingAfter (fun k u ↦ u k) B 0 w with
    | top =>
      have hn : ∀ n : ℕ, w ∉ hitBeforeAtEvent B ∅ n := fun n hw ↦ by
        have hw' : w ∈ {w : ℕ → S | hittingAfter (fun k u ↦ u k) B 0 w = (n : WithTop ℕ)} :=
          (hpow n).symm ▸ hw
        exact WithTop.top_ne_coe (h.symm.trans hw')
      simp only [hitTimePow_top]
      symm
      exact (tsum_eq_single 0 fun n _ ↦ Set.indicator_of_notMem (hn n) _).trans
        (Set.indicator_of_notMem (hn 0) _)
    | coe m =>
      have hm : w ∈ hitBeforeAtEvent B ∅ m := (hpow m) ▸ h
      have huniq : ∀ n : ℕ, n ≠ m → w ∉ hitBeforeAtEvent B ∅ n := fun n hnm hn ↦ by
        have hn' : w ∈ {w : ℕ → S | hittingAfter (fun k u ↦ u k) B 0 w = (n : WithTop ℕ)} :=
          (hpow n).symm ▸ hn
        exact hnm (WithTop.coe_inj.mp (hn'.symm.trans h))
      change hitTimePow s (m : WithTop ℕ) = _
      rw [hitTimePow_coe, tsum_eq_single m]
      · exact (Set.indicator_of_mem hm (fun _ ↦ s ^ m)).symm
      · intro n hnm; exact Set.indicator_of_notMem (huniq n hnm) _
  have hsum_norm : ∑' n : ℕ, ∫⁻ w, ‖(hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w‖ₑ ∂μ ≠
      ⊤ := by
    have hle : ∀ n : ℕ,
        ∫⁻ w, ‖(hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w‖ₑ ∂μ ≤
          ENNReal.ofReal (|s| ^ n) := fun n ↦ by
      calc ∫⁻ w, ‖(hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w‖ₑ ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal (|s| ^ n) ∂μ := lintegral_mono fun w ↦ by
            by_cases hw : w ∈ hitBeforeAtEvent B ∅ n
            · simp [Set.indicator_of_mem hw, Real.eNorm_eq_ofReal_abs]
            · simp [Set.indicator_of_notMem hw]
        _ = ENNReal.ofReal (|s| ^ n) := by simp
    refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (abs_nonneg s) _)
      (summable_geometric_of_lt_one (abs_nonneg s) hs)]
    exact ENNReal.ofReal_lt_top
  have hmeas_ind : ∀ n : ℕ,
      AEStronglyMeasurable (fun w ↦ (hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w) μ :=
    fun n ↦ (stronglyMeasurable_const.indicator
      (measurableSet_hitBeforeAtEvent hB MeasurableSet.empty n)).aestronglyMeasurable
  calc ∫ w, hitTimePow s (hittingAfter (fun k u ↦ u k) B 0 w) ∂μ
      = ∫ w, ∑' n : ℕ, (hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w ∂μ :=
        integral_congr_ae (Eventually.of_forall hint_fn)
    _ = ∑' n : ℕ, ∫ w, (hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w ∂μ :=
        integral_tsum hmeas_ind hsum_norm
    _ = ∑' n : ℕ, κ.hitBeforeAtProb B ∅ x n * s ^ n := tsum_congr fun n ↦ by
        rw [integral_indicator_const _ (measurableSet_hitBeforeAtEvent hB MeasurableSet.empty n),
          smul_eq_mul, Kernel.hitBeforeAtProb_def]
    _ = κ.hitBeforeGenFun B ∅ x s := (κ.hitBeforeGenFun_def B ∅ x s).symm

private lemma orrwPairKernel_ae_hittingAfter_ne_top {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 1 ≤ i) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac (i, i)) (orrwPairKernel c),
      hittingAfter (fun k u ↦ u k) {(i + 1, i + 1)} 0 w ≠ ⊤ := by
  let μ := markovChainLaw (Measure.dirac (i, i)) (orrwPairKernel c)
  let τ : (ℕ → ℕ × ℕ) → WithTop ℕ := hittingAfter (fun k u ↦ u k) {(i + 1, i + 1)} 0
  let F : (ℕ → ℕ × ℕ) → ℝ := fun w ↦ if τ w = ⊤ then 0 else 1
  let s : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hs0 : ∀ k, 0 < s k := fun k ↦ by
    dsimp only [s]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hs1 : ∀ k, s k < 1 := fun k ↦ by
    dsimp only [s]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hs_tend : Tendsto s atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ hs1 k⟩
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hF_lim : ∀ᵐ w ∂μ, Tendsto (fun k ↦ hitTimePow (s k) (τ w)) atTop (𝓝 (F w)) :=
    Eventually.of_forall fun w ↦ by
      cases h : τ w with
      | top => simpa only [F, h, ↓reduceIte, hitTimePow_top] using tendsto_const_nhds
      | coe m =>
        have hfn : (fun k ↦ hitTimePow (s k) ((m : ℕ) : WithTop ℕ)) = fun k ↦ (s k) ^ m :=
          funext fun k ↦ hitTimePow_coe (s k) m
        change Tendsto (fun k ↦ hitTimePow (s k) ((m : ℕ) : WithTop ℕ)) atTop (𝓝 (F w))
        rw [hfn]
        dsimp only [F]; rw [h]
        simp only [WithTop.coe_ne_top, ↓reduceIte]
        simpa only [one_pow] using (hs_tend.mono_right nhdsWithin_le_nhds).pow m
  have hτ_meas : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (measurableSet_singleton _)).measurable'
  have hF_meas : Measurable F :=
    measurable_const.ite ((measurableSet_singleton ⊤).preimage hτ_meas) measurable_const
  have hint_tend : Tendsto (fun k ↦ ∫ w, hitTimePow (s k) (τ w) ∂μ) atTop (𝓝 (∫ w, F w ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ ((measurable_of_countable (hitTimePow (s k))).comp hτ_meas).aestronglyMeasurable)
      (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hitTimePow_nonneg (hs0 k).le _)]
        exact hitTimePow_le_one (hs0 k).le (hs1 k).le _)
      hF_lim
  have hint_eq : ∀ k, ∫ w, hitTimePow (s k) (τ w) ∂μ = GFun c (i : ℝ) (s k) := fun k ↦ by
    rw [integral_hitTimePow_eq_hitBeforeGenFun (orrwPairKernel c)
        (measurableSet_singleton (i + 1, i + 1)) (i, i) (abs_lt.mpr ⟨by linarith [hs0 k], hs1 k⟩),
      orrwPairKernel_hitBeforeGenFun_eq hc hi (hs0 k) (hs1 k) le_rfl,
      reflectedWalkGenFun_self 0 (i : ℤ) (hs0 k) (hs1 k), mul_one]
  have hF_int : ∫ w, F w ∂μ = 1 :=
    tendsto_nhds_unique hint_tend (by
      have hGF : Tendsto (fun k ↦ GFun c (i : ℝ) (s k)) atTop (𝓝 1) :=
        (tendsto_GFun_one hc i).comp hs_tend
      exact hGF.congr fun k ↦ (hint_eq k).symm)
  have hF_intable : Integrable F μ :=
    ⟨hF_meas.aestronglyMeasurable, .of_bounded (C := 1) (Eventually.of_forall fun w ↦ by
      dsimp only [F]; split_ifs <;> norm_num)⟩
  have h1mF : ∫ w, (1 - F w) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hF_intable, integral_const, smul_eq_mul, probReal_univ,
      one_mul, hF_int, sub_self]
  have hF1 : ∀ᵐ w ∂μ, F w = 1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun w ↦ by
      change 0 ≤ 1 - F w; dsimp only [F]; split_ifs <;> norm_num)
      ((integrable_const 1).sub hF_intable)).mp h1mF
    filter_upwards [h0] with w hw
    change 1 - F w = 0 at hw; linarith
  filter_upwards [hF1] with w hw htop
  change (if hittingAfter (fun k u ↦ u k) {(i + 1, i + 1)} 0 w = ⊤ then (0 : ℝ) else 1) = 1 at hw
  rw [htop] at hw; norm_num at hw

private lemma IsORRW.stoppedValue_pair_at_rangeHitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) {i : ℕ} (hi : 1 ≤ i)
    (hfin : ∀ᵐ ω ∂P, rangeHitTime X i ω ≠ ⊤) :
    ∀ᵐ ω ∂P, stoppedValue (fun n u ↦ (X n u, runningMax X n u)) (rangeHitTime X i) ω = (i, i) := by
  filter_upwards [hX.ae_goodPath, hfin] with ω hω hne
  cases ha : rangeHitTime X i ω with
  | top => exact absurd ha hne
  | coe a =>
    have hs := goodPath_state_at_rangeHitTime hω hi ha
    rw [stoppedValue_of_eq ha]
    exact Prod.ext hs.2.1 hs.2.2

private lemma IsORRW.hasLaw_processShift_rangeHitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) {i : ℕ} (hi : 1 ≤ i)
    (hfin : ∀ᵐ ω ∂P, rangeHitTime X i ω ≠ ⊤) :
    HasLaw (stoppedValue (processShift fun n u ↦ (X n u, runningMax X n u)) (rangeHitTime X i))
      (markovChainLaw (Measure.dirac (i, i)) (orrwPairKernel c)) P := by
  let Y : ℕ → Ω → ℕ × ℕ := fun n u ↦ (X n u, runningMax X n u)
  have hτ : IsStoppingTime ℱ (rangeHitTime X i) := isStoppingTime_rangeHitTime hX.1 i
  have hYm : ∀ n, Measurable (Y n) := fun n ↦ (hX.2.2.adapted n).mono (ℱ.le n) le_rfl
  have hstop_shift_meas : Measurable (stoppedValue (processShift Y) (rangeHitTime X i)) :=
    measurable_stoppedValue_of_countable
      (fun n ↦ measurable_processShift fun m ↦ hYm (n + m)) hτ.measurable'
  have hmap := hX.2.2.map_stoppedValue_processShift_restrict_of_ae_ne_top hτ hfin MeasurableSet.univ
  rw [Measure.restrict_univ] at hmap
  have hmapY : P.map (stoppedValue Y (rangeHitTime X i)) = Measure.dirac (i, i) := by
    rw [Measure.map_congr (hX.stoppedValue_pair_at_rangeHitTime hi hfin), Measure.map_const,
      measure_univ, one_smul]
  rw [hmapY] at hmap
  exact ⟨hstop_shift_meas.aemeasurable, hmap⟩

/-- For `0 < c`, every range hitting time `rangeHitTime X k` is finite almost surely. -/
theorem IsORRW.rangeHitTime_ne_top_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) (k : ℕ) :
    ∀ᵐ ω ∂P, rangeHitTime X k ω ≠ ⊤ := by
  induction k with
  | zero => exact hX.rangeHitTime_zero_ae.mono fun _ h ↦ by simp [h]
  | succ k ih =>
    rcases k with _ | i
    · exact hX.rangeHitTime_one_ae.mono fun _ h ↦ by simp [h]
    · have hi : 1 ≤ i + 1 := by omega
      have hlaw := hX.hasLaw_processShift_rangeHitTime hi ih
      have hm : MeasurableSet {w : ℕ → ℕ × ℕ |
          hittingAfter (fun m u ↦ u m) {(i + 1 + 1, i + 1 + 1)} 0 w ≠ ⊤} :=
        measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton _) 0
      have hae_shift : ∀ᵐ ω ∂P,
          hittingAfter (fun m u ↦ u m) {(i + 1 + 1, i + 1 + 1)} 0
            (stoppedValue (processShift fun n u ↦ (X n u, runningMax X n u))
              (rangeHitTime X (i + 1)) ω) ≠ ⊤ :=
        (hlaw.ae_iff (measurableSet_setOfPred.1 hm)).2 (orrwPairKernel_ae_hittingAfter_ne_top hc hi)
      filter_upwards [hX.ae_goodPath, ih, hae_shift] with ω hω hfin hhit
      cases ha : rangeHitTime X (i + 1) ω with
      | top => exact absurd ha hfin
      | coe a =>
        have hwait := goodPath_rangeWaitTime_eq_hittingAfter hω ha
        rw [stoppedValue_of_eq ha] at hhit
        rw [← hwait] at hhit
        intro htop
        rw [rangeWaitTime_coe_top ha htop] at hhit
        exact hhit rfl

/-- For `0 < c`, every waiting time `rangeWaitTime X i` is finite almost surely. -/
theorem IsORRW.rangeWaitTime_ne_top_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) (i : ℕ) :
    ∀ᵐ ω ∂P, rangeWaitTime X i ω ≠ ⊤ := by
  filter_upwards [hX.rangeHitTime_ne_top_ae hc i, hX.rangeHitTime_ne_top_ae hc (i + 1)] with
    ω h1 h2
  cases ha : rangeHitTime X i ω with
  | top => exact absurd ha h1
  | coe a =>
    cases hb : rangeHitTime X (i + 1) ω with
    | top => exact absurd hb h2
    | coe b => rw [rangeWaitTime_coe_coe ha hb]; exact WithTop.coe_ne_top

private lemma goodPath_rangeHitTime_eq_one_add_sum {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWGoodPath X ω) {k : ℕ} (hk : 1 ≤ k)
    (hfin : ∀ j ≤ k, rangeHitTime X j ω ≠ ⊤) :
    rangeHitTime X k ω = 1 + ∑ i ∈ Finset.Ico 1 k, rangeWaitTime X i ω := by
  induction k, hk using Nat.le_induction with
  | base => simp [goodPath_rangeHitTime_one hω]
  | succ k hk ih =>
    have ih' := ih fun j hj ↦ hfin j (hj.trans (Nat.le_succ k))
    rw [Finset.sum_Ico_succ_top hk, ← add_assoc, ← ih']
    cases ha : rangeHitTime X k ω with
    | top => exact absurd ha (hfin k (Nat.le_succ k))
    | coe a =>
      cases hb : rangeHitTime X (k + 1) ω with
      | top => exact absurd hb (hfin (k + 1) le_rfl)
      | coe b =>
        have hsa := goodPath_state_at_rangeHitTime hω hk ha
        have hsb := goodPath_state_at_rangeHitTime hω (by omega) hb
        have hab := (goodPath_rangeHitTime_lt (Nat.lt_succ_self k) hsa.2.2 hsb.2.2).le
        rw [rangeWaitTime_coe_coe ha hb]
        change ((b : ℕ) : WithTop ℕ) = ((a : ℕ) : WithTop ℕ) + ((b - a : ℕ) : WithTop ℕ)
        norm_cast; omega

/-- Waiting-time telescoping decomposition (`\eqref{2.3}`): for `0 < c` and `1 ≤ k`,
`S_k = 1 + ∑_{i=1}^{k-1} T_i` almost surely. -/
theorem IsORRW.rangeHitTime_eq_one_add_sum_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, rangeHitTime X k ω = 1 + ∑ i ∈ Finset.Ico 1 k, rangeWaitTime X i ω := by
  have hall : ∀ᵐ ω ∂P, ORRWGoodPath X ω ∧ ∀ j ≤ k, rangeHitTime X j ω ≠ ⊤ :=
    hX.ae_goodPath.and (ae_all_iff.mpr fun j ↦ by
      by_cases hj : j ≤ k
      · exact (hX.rangeHitTime_ne_top_ae hc j).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hj)
  filter_upwards [hall] with ω ⟨hω, hfin⟩
  exact goodPath_rangeHitTime_eq_one_add_sum hω hk hfin

/-- **Lemma 3.3 (waiting-time PGF)**: for `0 < c`, `1 ≤ i`, and `0 < s < 1`,
`𝔼[s^{T_i}] = G_i(s) = s / (1 + c - c s g_i(s))`. -/
theorem IsORRW.rangeWaitTime_pgf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {i : ℕ} (hi : 1 ≤ i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ ω, hitTimePow s (rangeWaitTime X i ω) ∂P = GFun c (i : ℝ) s := by
  let Y : ℕ → Ω → ℕ × ℕ := fun n u ↦ (X n u, runningMax X n u)
  have hfin := hX.rangeHitTime_ne_top_ae hc i
  have hlaw := hX.hasLaw_processShift_rangeHitTime hi hfin
  have hae : (fun ω ↦ hitTimePow s (rangeWaitTime X i ω)) =ᵐ[P]
      fun ω ↦ hitTimePow s (hittingAfter (fun m u ↦ u m) {(i + 1, i + 1)} 0
        (stoppedValue (processShift Y) (rangeHitTime X i) ω)) := by
    filter_upwards [hX.ae_goodPath, hfin] with ω hω hne
    cases ha : rangeHitTime X i ω with
    | top => exact absurd ha hne
    | coe a => rw [goodPath_rangeWaitTime_eq_hittingAfter hω ha, stoppedValue_of_eq ha]
  have hf_meas : Measurable (fun w : ℕ → ℕ × ℕ ↦
      hitTimePow s (hittingAfter (fun m u ↦ u m) {(i + 1, i + 1)} 0 w)) :=
    (measurable_of_countable (hitTimePow s)).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton _)).measurable'
  rw [integral_congr_ae hae,
    ← integral_map hlaw.aemeasurable hf_meas.aestronglyMeasurable, hlaw.map_eq,
    integral_hitTimePow_eq_hitBeforeGenFun (orrwPairKernel c) (measurableSet_singleton _) (i, i)
      (abs_lt.mpr ⟨by linarith, hs1⟩),
    orrwPairKernel_hitBeforeGenFun_eq hc hi hs0 hs1 le_rfl,
    reflectedWalkGenFun_self 0 (i : ℤ) hs0 hs1, mul_one]

/-- **Lemma 3.3 (range hitting-time PGF, `\eqref{lem-3.3-a}`)**: for `0 < c`, `1 ≤ k`, and
`0 < s < 1`, `𝔼[s^{S_k}] = s ∏_{i=1}^{k-1} G_i(s)`. -/
theorem IsORRW.rangeHitTime_pgf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {k : ℕ} (hk : 1 ≤ k)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ ω, hitTimePow s (rangeHitTime X k ω) ∂P =
      s * ∏ i ∈ Finset.Ico 1 k, GFun c (i : ℝ) s := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hae : (fun ω ↦ hitTimePow s (rangeHitTime X 1 ω)) =ᵐ[P] fun _ ↦ s := by
      filter_upwards [hX.rangeHitTime_one_ae] with ω hω
      rw [hω]; change hitTimePow s ((1 : ℕ) : WithTop ℕ) = s; rw [hitTimePow_coe, pow_one]
    rw [integral_congr_ae hae]; simp
  | succ k hk ih =>
    let Y : ℕ → Ω → ℕ × ℕ := fun n u ↦ (X n u, runningMax X n u)
    let τ := rangeHitTime X k
    have hτ : IsStoppingTime ℱ τ := isStoppingTime_rangeHitTime hX.1 k
    have hfin := hX.rangeHitTime_ne_top_ae hc k
    let f : (ℕ → ℕ × ℕ) → ℝ := fun w ↦
      hitTimePow s (hittingAfter (fun m u ↦ u m) {(k + 1, k + 1)} 0 w)
    have hf_meas : Measurable f := (measurable_of_countable (hitTimePow s)).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton _)).measurable'
    have hfb : ∀ w, ‖f w‖ ≤ 1 := fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hitTimePow_nonneg hs0.le _)]
      exact hitTimePow_le_one hs0.le hs1.le _
    have hce : P[fun ω ↦ f (stoppedValue (processShift Y) τ ω) | hτ.measurableSpace] =ᵐ[P]
        fun _ ↦ GFun c (k : ℝ) s := by
      have h1 := hX.2.2.condExp_stoppedValue_processShift_of_ae_ne_top_of_bounded hτ hfin
        hf_meas ⟨1, hfb⟩
      filter_upwards [h1, hX.stoppedValue_pair_at_rangeHitTime hk hfin] with ω hω hsω
      rw [hω, hsω, Kernel.markovChainKernel_apply,
        integral_hitTimePow_eq_hitBeforeGenFun (orrwPairKernel c)
          (measurableSet_singleton (k + 1, k + 1)) (k, k) (abs_lt.mpr ⟨by linarith, hs1⟩),
        orrwPairKernel_hitBeforeGenFun_eq hc hk hs0 hs1 le_rfl,
        reflectedWalkGenFun_self 0 (k : ℤ) hs0 hs1, mul_one]
    let g : Ω → ℝ := fun ω ↦ hitTimePow s (τ ω)
    have hg_sm : StronglyMeasurable[hτ.measurableSpace] g :=
      ((measurable_of_countable (hitTimePow s)).comp hτ.measurable).stronglyMeasurable
    have hYm : ∀ n, Measurable (Y n) := fun n ↦ (hX.2.2.adapted n).mono (ℱ.le n) le_rfl
    have hstop_meas : Measurable (stoppedValue (processShift Y) τ) :=
      measurable_stoppedValue_of_countable
        (fun n ↦ measurable_processShift fun m ↦ hYm (n + m)) hτ.measurable'
    have hfstop_int : Integrable (fun ω ↦ f (stoppedValue (processShift Y) τ ω)) P :=
      ⟨(hf_meas.comp hstop_meas).aestronglyMeasurable,
        .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ hfb _)⟩
    have hg_bd : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hitTimePow_nonneg hs0.le _)]
      exact hitTimePow_le_one hs0.le hs1.le _
    have hgf_int : Integrable (fun ω ↦ g ω * f (stoppedValue (processShift Y) τ ω)) P :=
      ⟨((hg_sm.mono hτ.measurableSpace_le).mul
          (hf_meas.comp hstop_meas).stronglyMeasurable).aestronglyMeasurable,
        .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
          rw [norm_mul]; exact (mul_le_mul (hg_bd ω) (hfb _) (norm_nonneg _) zero_le_one).trans
            (by norm_num))⟩
    have hce_mul := condExp_mul_of_stronglyMeasurable_left hg_sm hgf_int hfstop_int
    have hae_prod : (fun ω ↦ hitTimePow s (rangeHitTime X (k + 1) ω)) =ᵐ[P]
        fun ω ↦ g ω * f (stoppedValue (processShift Y) τ ω) := by
      filter_upwards [hX.ae_goodPath, hfin, hX.rangeHitTime_ne_top_ae hc (k + 1)] with
        ω hω hfin_k hfin_k1
      cases ha : τ ω with
      | top => exact absurd ha hfin_k
      | coe a =>
        cases hb : rangeHitTime X (k + 1) ω with
        | top => exact absurd hb hfin_k1
        | coe b =>
          have hsa := goodPath_state_at_rangeHitTime hω hk ha
          have hsb := goodPath_state_at_rangeHitTime hω (by omega) hb
          have hab := (goodPath_rangeHitTime_lt (Nat.lt_succ_self k) hsa.2.2 hsb.2.2).le
          have hwait := goodPath_rangeWaitTime_eq_hittingAfter hω ha
          rw [rangeWaitTime_coe_coe ha hb] at hwait
          dsimp only [g, f]
          rw [stoppedValue_of_eq ha, ← hwait]
          change hitTimePow s ((b : ℕ) : WithTop ℕ) =
            hitTimePow s (τ ω) * hitTimePow s ((b - a : ℕ) : WithTop ℕ)
          rw [ha]
          change hitTimePow s ((b : ℕ) : WithTop ℕ) =
            hitTimePow s ((a : ℕ) : WithTop ℕ) * hitTimePow s ((b - a : ℕ) : WithTop ℕ)
          rw [hitTimePow_coe, hitTimePow_coe, hitTimePow_coe, ← pow_add, Nat.add_sub_cancel' hab]
    have hce_rhs : P[fun ω ↦ g ω * f (stoppedValue (processShift Y) τ ω) | hτ.measurableSpace] =ᵐ[P]
        fun ω ↦ g ω * GFun c (k : ℝ) s := by
      refine hce_mul.trans ?_
      filter_upwards [hce] with ω hω
      change g ω * P[fun u ↦ f (stoppedValue (processShift Y) τ u) | hτ.measurableSpace] ω = _
      rw [hω]
    calc ∫ ω, hitTimePow s (rangeHitTime X (k + 1) ω) ∂P
        = ∫ ω, g ω * f (stoppedValue (processShift Y) τ ω) ∂P := integral_congr_ae hae_prod
      _ = ∫ ω, P[fun u ↦ g u * f (stoppedValue (processShift Y) τ u) | hτ.measurableSpace] ω ∂P :=
          (integral_condExp hτ.measurableSpace_le).symm
      _ = ∫ ω, g ω * GFun c (k : ℝ) s ∂P := integral_congr_ae hce_rhs
      _ = (∫ ω, g ω ∂P) * GFun c (k : ℝ) s := integral_mul_const _ _
      _ = s * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c (i : ℝ) s := by
          rw [ih, Finset.prod_Ico_succ_top hk]; ring

/-- Generating function of the reflected excursion hitting time of level `i` started from `i - 1`
(`1 ≤ i`, `0 < s < 1`). -/
theorem reflected_excursion_pgf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝒢 : Filtration ℕ mΩ} {Z : ℕ → Ω → ℤ}
    {i : ℕ} (hi : 1 ≤ i) (hZ : IsReflectedSSWalk 0 ((i : ℤ) - 1) Q 𝒢 Z)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ ω, hitTimePow s (hittingAfter Z {(i : ℤ)} 0 ω) ∂Q = gFun (i : ℝ) s := by
  rw [(reflectedWalk_hitTime_pgf (a := 0) (b := (i : ℤ)) (by omega) (by omega) hZ hs0 hs1).2,
    Nat.cast_zero, gFun_natCast_eq_reflectedWalkGenFun i hs0 hs1]

end RangeTimesAndPGF

end Papers.arxiv_2602_10721
