module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.Contrast
public import Papers.arxiv_2608_21122.PopulationConstants
public import Papers.arxiv_2608_21122.PopulationPerturbation
public import Papers.arxiv_2608_21122.WindowLocalization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Intended-Domain Non-Vacuity Witnesses for LABS

This module constructs concrete, non-degenerate intended-domain signal and noise witnesses
verifying that all population, sample-signal, and stochastic noise hypotheses of the LABS
consistency and model-selection theory hold jointly:

## Main declarations

- `singleKink_strictMono`, `singleKink_popTerminates`, `singleKink_pop_eq`,
  `singleKink_popNonDegenerate`: every single-kink signal ($N = 1$, $q_0 \in (0, 1)$,
  $d_0 \ne 0$) satisfies population termination, exact population recovery, and curvature
  non-degeneracy.
- `trapKinks`, `trapJumps`, `trapKinks_strictMono`, `trapKinks_mem_Ioo`, `trapJumps_ne_zero`,
  `trap_root_argmax`, `trap_root_unique_max`, `trap_root_deriv2_eq`, `trap_root_deriv2_neg`,
  `trap_popTerminates`, `trap_pop_eq`, `trap_popNonDegenerate`: the flagship symmetric two-kink
  trap signal ($N = 2$, $q = (1/3, 2/3)$, $d = (-1, -1)$) where classical binary segmentation
  proposes the spurious midpoint $1/2$ at the root while the population look-ahead recursion
  terminates in three steps, rejects $1/2$, recovers $\{1/3, 2/3\}$, and satisfies strict
  curvature non-degeneracy at every active node.
- `trapArraySignal`, `trapArraySignal_isContinuousPiecewiseLinear`,
  `exists_trap_piecewiseLinear`: concrete triangular-array continuous piecewise-linear
  realizations on $\{1, \ldots, n\}$ for every $n \ge 6$ with knots $\lfloor n q_j \rfloor$ and
  exact slope jumps $d_j / n$.
- `gaussianNoiseSpace`, `gaussianNoiseMeasure`, `gaussianNoiseSeq`,
  `isProbabilityMeasure_gaussianNoiseMeasure`, `gaussianNoiseSeq_iIndepFun`,
  `gaussianNoiseSeq_identDistrib`, `gaussianNoiseSeq_hasSubgaussianMGF`,
  `gaussianNoiseSeq_integral_sq`, `trap_gaussian_joint_nonvacuity`: concrete infinite-product
  i.i.d. $\mathcal{N}(0, \sigma^2)$ probability space satisfying independence, identical
  distribution, $\sigma^2$-sub-Gaussian moment-generating functions, and exact variance
  $\sigma^2$, paired jointly with the two-kink trap signal.

## Source correspondence

Instantiates and verifies joint non-vacuity for the signal model and two-kink trap motivation of
Section 2 (`\ref{sec:motivation}`, `\eqref{eq:model}`--`\eqref{eq:trap}`), the look-ahead split
rejection of Section 3.1 (`\ref{sec:labs_algorithm}`), the population termination and
non-degeneracy assumptions of Section 4.2 (`\ref{ass:term}`, `\ref{ass:nondeg}`), and the i.i.d.
sub-Gaussian noise conditions of Section 4.1 and Supplement Section S5.2 (`\ref{ass:ssicnoise}`)
of Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a look-ahead
device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

section RecursionHelpers

private lemma popRun_zero {N : ℕ} (q d : Fin N → ℝ) (α β : ℝ) :
    popRun q d 0 α β = none :=
  rfl

private lemma popRun_succ_empty {N : ℕ} {q d : Fin N → ℝ} {k : ℕ} {α β : ℝ}
    (hV : ¬ (popLiveKinks q α β).Nonempty) :
    popRun q d (k + 1) α β = some (∅, {(α, β)}) :=
  ite_eq_right hV

private lemma popRun_succ_nonempty {N : ℕ} {q d : Fin N → ℝ} {k : ℕ} {α β : ℝ}
    (hV : (popLiveKinks q α β).Nonempty) :
    popRun q d (k + 1) α β =
      (let c := popArgmax q d α β
       match popRun q d k α c, popRun q d k c β with
       | some (L, TL), some (R, TR) =>
         let T := insert (α, β) (TL ∪ TR)
         if L.Nonempty ∨ R.Nonempty then
           let α' := if hL : L.Nonempty then L.max' hL else α
           let β' := if hR : R.Nonempty then R.min' hR else β
           if (popLiveKinks q α' β').Nonempty then
             some (L ∪ {popArgmax q d α' β'} ∪ R, T)
           else
             some (L ∪ R, T)
         else
           some ({c}, T)
       | _, _ => none) :=
  ite_eq_left hV

private lemma popRun_mono {N : ℕ} (q d : Fin N → ℝ) {fuel₁ fuel₂ : ℕ} (hle : fuel₁ ≤ fuel₂)
    {α β : ℝ} {res : Finset ℝ × Finset (ℝ × ℝ)} (hrun : popRun q d fuel₁ α β = some res) :
    popRun q d fuel₂ α β = some res := by
  induction fuel₁ generalizing fuel₂ α β res with
  | zero => rw [popRun_zero] at hrun; cases hrun
  | succ k ih =>
      obtain ⟨m, rfl⟩ : ∃ m, fuel₂ = m + 1 := ⟨fuel₂ - 1, by omega⟩
      have hkm : k ≤ m := by omega
      by_cases hV : (popLiveKinks q α β).Nonempty
      · rw [popRun_succ_nonempty hV] at hrun ⊢
        dsimp only at hrun ⊢
        cases hL : popRun q d k α (popArgmax q d α β) with
        | none => rw [hL] at hrun; simp at hrun
        | some pL =>
            cases hR : popRun q d k (popArgmax q d α β) β with
            | none => rw [hL, hR] at hrun; simp at hrun
            | some pR => rw [hL, hR] at hrun; rw [ih hkm hL, ih hkm hR]; exact hrun
      · rw [popRun_succ_empty hV] at hrun ⊢; exact hrun

private lemma popTree_and_pop_of_popRun {N : ℕ} {q d : Fin N → ℝ} {fuel : ℕ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hrun : popRun q d fuel 0 1 = some (S, T)) :
    PopTerminates q d ∧ pop q d 0 1 = S ∧ popTree q d = T := by
  classical
  have hex : ∃ f, (popRun q d f 0 1).isSome := ⟨fuel, by simp [hrun]⟩
  have hterm : PopTerminates q d := (PopTerminates_def q d).mpr hex
  obtain ⟨res₁, hres₁⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hex)
  have heq₁ : (S, T) = res₁ := Option.some.inj
    ((popRun_mono q d (le_max_left _ _) hrun).symm.trans
      (popRun_mono q d (le_max_right _ _) hres₁))
  have hpop : pop q d 0 1 = S := by
    have hdite : pop q d 0 1 = (Option.get _ (Classical.choose_spec hex)).1 :=
      dite_eq_left hex
    rw [hdite]; simp only [hres₁, Option.get_some, ← heq₁]
  obtain ⟨res₂, hres₂⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm)
  have heq₂ : (S, T) = res₂ := Option.some.inj
    ((popRun_mono q d (le_max_left _ _) hrun).symm.trans
      (popRun_mono q d (le_max_right _ _) hres₂))
  have htree : popTree q d = T := by
    have hdite : popTree q d = (Option.get _ (Classical.choose_spec hterm)).2 :=
      dite_eq_left hterm
    rw [hdite]; simp only [hres₂, Option.get_some, ← heq₂]
  exact ⟨hterm, hpop, htree⟩

private lemma popRun_two_of_singleton {N : ℕ} {q d : Fin N → ℝ}
    (hq : StrictMono q) (hd : ∀ i, d i ≠ 0) {α β : ℝ} {j : Fin N}
    (hV : popLiveKinks q α β = {j}) :
    popRun q d 2 α β = some ({q j}, insert (α, β) ({(α, q j)} ∪ {(q j, β)})) := by
  have hj_mem : j ∈ popLiveKinks q α β := hV ▸ Finset.mem_singleton_self j
  obtain ⟨haj, hjb⟩ := mem_popLiveKinks.mp hj_mem
  have hαβ : α < β := haj.trans hjb
  have hc : popArgmax q d α β = q j := (popArgmax_singleton hαβ hq hd hV).1
  have hVne : (popLiveKinks q α β).Nonempty := ⟨j, hj_mem⟩
  have hVL : ¬ (popLiveKinks q α (q j)).Nonempty := by
    rintro ⟨i, hi⟩
    obtain ⟨hai, hij⟩ := mem_popLiveKinks.mp hi
    have hi_parent : i ∈ popLiveKinks q α β := mem_popLiveKinks.mpr ⟨hai, hij.trans hjb⟩
    rw [hV, Finset.mem_singleton] at hi_parent
    subst hi_parent
    exact lt_irrefl (q i) hij
  have hVR : ¬ (popLiveKinks q (q j) β).Nonempty := by
    rintro ⟨i, hi⟩
    obtain ⟨hji, hib⟩ := mem_popLiveKinks.mp hi
    have hi_parent : i ∈ popLiveKinks q α β := mem_popLiveKinks.mpr ⟨haj.trans hji, hib⟩
    rw [hV, Finset.mem_singleton] at hi_parent
    subst hi_parent
    exact lt_irrefl (q i) hji
  rw [popRun_succ_nonempty hVne]
  dsimp only
  rw [hc, popRun_succ_empty hVL, popRun_succ_empty hVR]
  simp

private lemma singleton_node_nondeg {N : ℕ} {q d : Fin N → ℝ}
    (hq : StrictMono q) (hd : ∀ i, d i ≠ 0) {α β : ℝ} {j : Fin N}
    (hV : popLiveKinks q α β = {j}) :
    (∀ v ∈ Set.Ioo α β, |popProfile q d α β v| = popAmplitude q d α β → v = popArgmax q d α β) ∧
      deriv (deriv (fun v ↦ |popProfile q d α β v|)) (popArgmax q d α β) < 0 := by
  have hj_mem : j ∈ popLiveKinks q α β := hV ▸ Finset.mem_singleton_self j
  obtain ⟨haj, hjb⟩ := mem_popLiveKinks.mp hj_mem
  have hαβ : α < β := haj.trans hjb
  obtain ⟨hc, huniq⟩ := popArgmax_singleton hαβ hq hd hV
  refine ⟨fun v hv hamp ↦ (huniq v hv hamp).trans hc.symm, ?_⟩
  rw [hc]
  exact deriv_deriv_abs_popProfile_singleton_neg hαβ hV (hd j)

end RecursionHelpers

section SingleKink

/-- Every kink map on `Fin 1` is strictly increasing. -/
theorem singleKink_strictMono (q : Fin 1 → ℝ) : StrictMono q := by
  intro a b hab
  fin_cases a
  fin_cases b
  exact absurd hab (lt_irrefl _)

private lemma singleKink_liveKinks_root {q : Fin 1 → ℝ} (hq : q 0 ∈ Set.Ioo 0 1) :
    popLiveKinks q 0 1 = {0} := by
  ext j
  fin_cases j
  simp [mem_popLiveKinks, hq.1, hq.2]

private lemma singleKink_popRun {q d : Fin 1 → ℝ}
    (hq : q 0 ∈ Set.Ioo 0 1) (hd : d 0 ≠ 0) :
    popRun q d 2 0 1 = some ({q 0}, insert (0, 1) ({(0, q 0)} ∪ {(q 0, 1)})) := by
  have hd_all : ∀ j : Fin 1, d j ≠ 0 := by intro j; fin_cases j; exact hd
  exact popRun_two_of_singleton (singleKink_strictMono q) hd_all (singleKink_liveKinks_root hq)

/-- Population LABS terminates on every single-kink signal with $q_0 \in (0, 1)$ and $d_0 \ne 0$. -/
theorem singleKink_popTerminates {q d : Fin 1 → ℝ}
    (hq : q 0 ∈ Set.Ioo 0 1) (hd : d 0 ≠ 0) :
    PopTerminates q d :=
  (popTree_and_pop_of_popRun (singleKink_popRun hq hd)).1

/-- Population LABS recovers $\{q_0\}$ on every single-kink signal with $q_0 \in (0, 1)$ and
$d_0 \ne 0$. -/
theorem singleKink_pop_eq {q d : Fin 1 → ℝ}
    (hq : q 0 ∈ Set.Ioo 0 1) (hd : d 0 ≠ 0) :
    pop q d 0 1 = {q 0} :=
  (popTree_and_pop_of_popRun (singleKink_popRun hq hd)).2.1

/-- Population non-degeneracy holds for every single-kink signal with $q_0 \in (0, 1)$ and
$d_0 \ne 0$. -/
theorem singleKink_popNonDegenerate {q d : Fin 1 → ℝ}
    (hq : q 0 ∈ Set.Ioo 0 1) (hd : d 0 ≠ 0) :
    PopNonDegenerate q d := by
  have htree := (popTree_and_pop_of_popRun (singleKink_popRun hq hd)).2.2
  have hd_all : ∀ j : Fin 1, d j ≠ 0 := by intro j; fin_cases j; exact hd
  rw [PopNonDegenerate_def]
  intro α β hmem hVne
  rw [htree] at hmem
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact singleton_node_nondeg (singleKink_strictMono q) hd_all (singleKink_liveKinks_root hq)
  · rcases hVne with ⟨j, hj⟩
    fin_cases j
    exact absurd (mem_popLiveKinks.mp hj).2 (lt_irrefl _)
  · rcases hVne with ⟨j, hj⟩
    fin_cases j
    exact absurd (mem_popLiveKinks.mp hj).1 (lt_irrefl _)

end SingleKink

section TrapSignal

/-- Normalized kink locations $q = (1/3, 2/3)$ of the symmetric two-kink trap signal. -/
def trapKinks : Fin 2 → ℝ :=
  ![1 / 3, 2 / 3]

/-- Definitional unfolding lemma for `trapKinks`. -/
theorem trapKinks_def : trapKinks = ![1 / 3, 2 / 3] := by
  rfl

/-- Evaluation of the first trap kink $q_0 = 1/3$. -/
@[simp]
theorem trapKinks_zero : trapKinks 0 = 1 / 3 := by
  rfl

/-- Evaluation of the second trap kink $q_1 = 2/3$. -/
@[simp]
theorem trapKinks_one : trapKinks 1 = 2 / 3 := by
  rfl

/-- Rescaled slope-jump vector $d = (-1, -1)$ of the symmetric two-kink trap signal. -/
def trapJumps : Fin 2 → ℝ :=
  ![-1, -1]

/-- Definitional unfolding lemma for `trapJumps`. -/
theorem trapJumps_def : trapJumps = ![-1, -1] := by
  rfl

/-- Evaluation of the first trap slope jump $d_0 = -1$. -/
@[simp]
theorem trapJumps_zero : trapJumps 0 = -1 := by
  rfl

/-- Evaluation of the second trap slope jump $d_1 = -1$. -/
@[simp]
theorem trapJumps_one : trapJumps 1 = -1 := by
  rfl

/-- The trap kink locations $(1/3, 2/3)$ are strictly increasing. -/
theorem trapKinks_strictMono : StrictMono trapKinks := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd hab (lt_irrefl _)
  · simp; norm_num
  · exact absurd hab (by decide)
  · exact absurd hab (lt_irrefl _)

/-- Both trap kinks lie strictly inside $(0, 1)$. -/
theorem trapKinks_mem_Ioo : ∀ j, trapKinks j ∈ Set.Ioo 0 1 := by
  intro j
  fin_cases j <;> simp <;> norm_num

/-- Both trap slope jumps are non-zero. -/
theorem trapJumps_ne_zero : ∀ j, trapJumps j ≠ 0 := by
  intro j
  fin_cases j <;> simp

private def trapNum (w : ℝ) : ℝ :=
  -unitGram (1 / 3) w - unitGram (2 / 3) w

private lemma popLiveKinks_trap_root : popLiveKinks trapKinks 0 1 = Finset.univ := by
  ext j
  simp [mem_popLiveKinks, (trapKinks_mem_Ioo j).1, (trapKinks_mem_Ioo j).2]

private lemma popProfile_trap_root {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    popProfile trapKinks trapJumps 0 1 w =
      trapNum w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3) := by
  rw [popProfile_def,
    popProfileSubset_eq_sum_unit trapKinks trapJumps _ (by norm_num : (0 : ℝ) < 1) hw,
    popLiveKinks_trap_root, Fin.sum_univ_two]
  simp only [sub_zero, div_one, Real.one_rpow, one_mul, trapKinks_zero, trapKinks_one,
    trapJumps_zero, trapJumps_one]
  have h1 : max (0 : ℝ) (min (1 / 3) 1) = 1 / 3 := by norm_num
  have h2 : max (0 : ℝ) (min (2 / 3) 1) = 2 / 3 := by norm_num
  rw [h1, h2, trapNum]
  ring

private lemma trapNum_le_third {w : ℝ} (hw : w ≤ 1 / 3) :
    trapNum w = w ^ 2 * (3 * w - 2) / 18 := by
  rw [trapNum, unitGram_def, unitGram_def, max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

private lemma trapNum_mid {w : ℝ} (hw1 : 1 / 3 ≤ w) (hw2 : w ≤ 2 / 3) :
    trapNum w = (9 * w ^ 2 - 9 * w + 1) / 162 := by
  rw [trapNum, unitGram_def, unitGram_def, max_eq_left (by linarith),
    max_eq_right (by linarith)]
  ring

private lemma trapNum_ge_two_thirds {w : ℝ} (hw : 2 / 3 ≤ w) :
    trapNum w = trapNum (1 - w) := by
  have hrhs := trapNum_le_third (w := 1 - w) (by linarith)
  rw [hrhs, trapNum, unitGram_def, unitGram_def, max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

private lemma trap_profile_sq_eq {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    |popProfile trapKinks trapJumps 0 1 w| ^ 2 =
      trapNum w ^ 2 / (w ^ 3 * (1 - w) ^ 3 / 3) := by
  have hw0 : 0 < w := hw.1
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  rw [sq_abs, popProfile_trap_root hw, div_pow, Real.sq_sqrt (by positivity)]

private lemma trap_profile_sq_half :
    |popProfile trapKinks trapJumps 0 1 (1 / 2)| ^ 2 = 25 / 2187 := by
  rw [trap_profile_sq_eq ⟨by norm_num, by norm_num⟩, trapNum_mid (by norm_num) (by norm_num)]
  norm_num

private lemma trap_profile_sq_lt_left {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1 / 3) :
    |popProfile trapKinks trapJumps 0 1 w| ^ 2 < 25 / 2187 := by
  have h1w : 0 < 1 - w := by linarith
  rw [trap_profile_sq_eq ⟨hw0, by linarith⟩, trapNum_le_third hw1]
  have hsimp : (w ^ 2 * (3 * w - 2) / 18) ^ 2 / (w ^ 3 * (1 - w) ^ 3 / 3) =
      w * (2 - 3 * w) ^ 2 / (108 * (1 - w) ^ 3) := by
    field_simp [hw0.ne', h1w.ne']
    ring
  rw [hsimp, div_lt_iff₀ (by positivity)]
  set u : ℝ := 1 / 3 - w
  have hu : 0 ≤ u := sub_nonneg.mpr hw1
  have hdiff : (25 : ℝ) / 2187 * (108 * (1 - w) ^ 3) - w * (2 - 3 * w) ^ 2 =
      (71 / 27 + 157 / 3 * u + 443 * u ^ 2 + 829 * u ^ 3) / 81 := by
    dsimp [u]
    ring
  have hpos : 0 < (71 / 27 + 157 / 3 * u + 443 * u ^ 2 + 829 * u ^ 3) / 81 := by positivity
  linarith

private lemma trap_profile_sq_lt_mid {w : ℝ}
    (hw1 : 1 / 3 ≤ w) (hw2 : w ≤ 2 / 3) (hne : w ≠ 1 / 2) :
    |popProfile trapKinks trapJumps 0 1 w| ^ 2 < 25 / 2187 := by
  rw [trap_profile_sq_eq ⟨by linarith, by linarith⟩, trapNum_mid hw1 hw2]
  set t : ℝ := (w - 1 / 2) ^ 2
  have ht_pos : 0 < t := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have ht_le : t ≤ 1 / 36 := by dsimp [t]; nlinarith
  have hq_pos : 0 < 1 / 4 - t := by linarith
  have hden_eq : w ^ 3 * (1 - w) ^ 3 = (1 / 4 - t) ^ 3 := by dsimp [t]; ring
  have hnum_eq : 9 * w ^ 2 - 9 * w + 1 = -(5 / 4 - 9 * t) := by dsimp [t]; ring
  rw [hden_eq, hnum_eq, div_lt_iff₀ (by positivity)]
  have hdiff : (25 : ℝ) / 2187 * ((1 / 4 - t) ^ 3 / 3) - (-(5 / 4 - 9 * t) / 162) ^ 2 =
      t * (15 / 4 - 6 * t - 100 * t ^ 2) / 26244 := by
    ring
  have hpoly_pos : 0 < 15 / 4 - 6 * t - 100 * t ^ 2 := by nlinarith
  have hpos : 0 < t * (15 / 4 - 6 * t - 100 * t ^ 2) / 26244 :=
    div_pos (mul_pos ht_pos hpoly_pos) (by norm_num)
  linarith

private lemma trap_profile_sq_lt_right {w : ℝ} (hw1 : 2 / 3 ≤ w) (hw2 : w < 1) :
    |popProfile trapKinks trapJumps 0 1 w| ^ 2 < 25 / 2187 := by
  have heq : |popProfile trapKinks trapJumps 0 1 w| ^ 2 =
      |popProfile trapKinks trapJumps 0 1 (1 - w)| ^ 2 := by
    rw [trap_profile_sq_eq ⟨by linarith, hw2⟩, trap_profile_sq_eq ⟨by linarith, by linarith⟩,
      trapNum_ge_two_thirds hw1]
    congr 2
    ring
  rw [heq]
  exact trap_profile_sq_lt_left (by linarith) (by linarith)

private lemma trap_profile_strict_max {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hne : v ≠ 1 / 2) :
    |popProfile trapKinks trapJumps 0 1 v| < |popProfile trapKinks trapJumps 0 1 (1 / 2)| := by
  have hsq : |popProfile trapKinks trapJumps 0 1 v| ^ 2 <
      |popProfile trapKinks trapJumps 0 1 (1 / 2)| ^ 2 := by
    rw [trap_profile_sq_half]
    by_cases h1 : v ≤ 1 / 3
    · exact trap_profile_sq_lt_left hv.1 h1
    · by_cases h2 : v ≤ 2 / 3
      · exact trap_profile_sq_lt_mid (le_of_not_ge h1) h2 hne
      · exact trap_profile_sq_lt_right (le_of_not_ge h2) hv.2
  exact (abs_lt_of_sq_lt_sq' hsq (abs_nonneg _)).2

private lemma trap_popAmplitude_root :
    popAmplitude trapKinks trapJumps 0 1 = |popProfile trapKinks trapJumps 0 1 (1 / 2)| := by
  rw [popAmplitude_def]
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hle : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      |popProfile trapKinks trapJumps 0 1 v| ≤ |popProfile trapKinks trapJumps 0 1 (1 / 2)| := by
    intro v hv
    by_cases hne : v = 1 / 2
    · rw [hne]
    · exact (trap_profile_strict_max hv hne).le
  apply le_antisymm
  · refine csSup_le (Set.image_nonempty.mpr ⟨1 / 2, hmem⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hle v hv
  · refine le_csSup ⟨|popProfile trapKinks trapJumps 0 1 (1 / 2)|, ?_⟩
      (Set.mem_image_of_mem _ hmem)
    rintro _ ⟨v, hv, rfl⟩
    exact hle v hv

/-- On the root interval $(0, 1)$, the absolute population profile of the two-kink trap signal
attains its maximum uniquely at $1/2$. -/
theorem trap_root_unique_max :
    ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      |popProfile trapKinks trapJumps 0 1 v| = popAmplitude trapKinks trapJumps 0 1 →
        v = 1 / 2 := by
  intro v hv heq
  rw [trap_popAmplitude_root] at heq
  by_contra hne
  exact (trap_profile_strict_max hv hne).ne heq

/-- On the root interval $(0, 1)$, the leftmost population maximizer of the two-kink trap signal
is the spurious midpoint $c(0, 1) = 1/2$ (the first split proposed by classical binary
segmentation). -/
theorem trap_root_argmax : popArgmax trapKinks trapJumps 0 1 = 1 / 2 := by
  have hVne : (popLiveKinks trapKinks 0 1).Nonempty := ⟨0, by simp [popLiveKinks_trap_root]⟩
  obtain ⟨hc_mem, hc_eq⟩ := popArgmax_mem (by norm_num : (0 : ℝ) < 1)
    trapKinks_strictMono trapJumps_ne_zero hVne
  exact trap_root_unique_max _ hc_mem hc_eq

private def trapAbsMidFactor (v : ℝ) : ℝ :=
  (Real.sqrt 3 / 162) *
    (-(9 / 2 : ℝ) * (v * (1 - v)) ^ (-(3 / 2 : ℝ)) +
      (3 / 2 : ℝ) * (v * (1 - v)) ^ (-(5 / 2 : ℝ)))

private def trapAbsMid (v : ℝ) : ℝ :=
  (Real.sqrt 3 / 162) *
    (9 * (v * (1 - v)) ^ (-(1 / 2 : ℝ)) - (v * (1 - v)) ^ (-(3 / 2 : ℝ)))

private def trapAbsMidD1 (v : ℝ) : ℝ :=
  trapAbsMidFactor v * (1 - 2 * v)

private lemma abs_popProfile_trap_eq_mid {v : ℝ} (hv : v ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    |popProfile trapKinks trapJumps 0 1 v| = trapAbsMid v := by
  have hv0 : 0 < v := by linarith [hv.1]
  have hv1 : v < 1 := by linarith [hv.2]
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  set s : ℝ := v * (1 - v)
  have hs : 0 < s := mul_pos hv0 h1v
  have hnum_neg : trapNum v < 0 := by
    rw [trapNum_mid hv.1.le hv.2.le]
    nlinarith [hv.1, hv.2]
  have hden_pos : 0 < Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) := by positivity
  have hprof_neg : popProfile trapKinks trapJumps 0 1 v < 0 := by
    rw [popProfile_trap_root ⟨hv0, hv1⟩]
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have hinv : (Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3))⁻¹ =
      Real.sqrt 3 * s ^ (-(3 / 2 : ℝ)) := by
    rw [show v ^ 3 * (1 - v) ^ 3 = s ^ 3 by dsimp [s]; ring,
      Real.sqrt_div (by positivity), inv_div, Real.sqrt_eq_rpow (x := s ^ 3),
      ← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
    norm_num
  have hs_mul : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
    calc s * s ^ (-(3 / 2 : ℝ))
        = s ^ (1 : ℝ) * s ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = s ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hs 1 (-(3 / 2 : ℝ))).symm
      _ = s ^ (-(1 / 2 : ℝ)) := by norm_num
  rw [abs_of_neg hprof_neg, popProfile_trap_root ⟨hv0, hv1⟩, trapNum_mid hv.1.le hv.2.le,
    div_eq_mul_inv, hinv, trapAbsMid]
  calc -((9 * v ^ 2 - 9 * v + 1) / 162 * (Real.sqrt 3 * s ^ (-(3 / 2 : ℝ))))
      = (Real.sqrt 3 / 162) * ((9 * s - 1) * s ^ (-(3 / 2 : ℝ))) := by dsimp [s]; ring
    _ = (Real.sqrt 3 / 162) * (9 * (s * s ^ (-(3 / 2 : ℝ))) - s ^ (-(3 / 2 : ℝ))) := by ring
    _ = (Real.sqrt 3 / 162) * (9 * s ^ (-(1 / 2 : ℝ)) - s ^ (-(3 / 2 : ℝ))) := by rw [hs_mul]

private lemma hasDerivAt_comp' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t ↦ f (g t)) (f' * g') x :=
  hf.comp x hg

private lemma hasDerivAt_trapAbsMid {v : ℝ} (hv : v ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    HasDerivAt trapAbsMid (trapAbsMidD1 v) v := by
  have hs : v * (1 - v) ≠ 0 := (mul_pos (by linarith [hv.1]) (by linarith [hv.2])).ne'
  have hquad : HasDerivAt (fun u : ℝ ↦ u * (1 - u)) (1 - 2 * v) v :=
    ((hasDerivAt_id' v).fun_mul
      ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v))).congr_deriv (by ring)
  have hr1 : HasDerivAt (fun u : ℝ ↦ (u * (1 - u)) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (v * (1 - v)) ^ (-(3 / 2 : ℝ)) * (1 - 2 * v)) v :=
    (hasDerivAt_comp' hquad
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs))).congr_deriv
      (by rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num])
  have hr2 : HasDerivAt (fun u : ℝ ↦ (u * (1 - u)) ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * (v * (1 - v)) ^ (-(5 / 2 : ℝ)) * (1 - 2 * v)) v :=
    (hasDerivAt_comp' hquad
      (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs))).congr_deriv
      (by rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num])
  exact (((hr1.const_mul 9).fun_sub hr2).const_mul (Real.sqrt 3 / 162)).congr_deriv
    (by unfold trapAbsMidD1 trapAbsMidFactor; ring)

/-- Exact second derivative $\partial_v^2 |\bar D_{0,1}|(1/2) = -4\sqrt{3}/27$ of the root
population profile for the two-kink trap signal. -/
theorem trap_root_deriv2_eq :
    deriv (deriv (fun v ↦ |popProfile trapKinks trapJumps 0 1 v|)) (1 / 2) =
      -4 * Real.sqrt 3 / 27 := by
  have hd1_eq : ∀ v ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3),
      deriv (fun u ↦ |popProfile trapKinks trapJumps 0 1 u|) v = trapAbsMidD1 v := by
    intro v hv
    have hev : (fun u ↦ |popProfile trapKinks trapJumps 0 1 u|) =ᶠ[𝓝 v] trapAbsMid := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
      exact abs_popProfile_trap_eq_mid hu
    exact (hev.hasDerivAt_iff.mpr (hasDerivAt_trapAbsMid hv)).deriv
  have hs_half : (1 / 2 : ℝ) * (1 - 1 / 2) ≠ 0 := by norm_num
  have hquad : HasDerivAt (fun u : ℝ ↦ u * (1 - u)) 0 (1 / 2) :=
    ((hasDerivAt_id' (1 / 2 : ℝ)).fun_mul
      ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub
        (hasDerivAt_id' (1 / 2 : ℝ)))).congr_deriv (by ring)
  have hf_diff : DifferentiableAt ℝ trapAbsMidFactor (1 / 2) := by
    have hr3 := (hasDerivAt_comp' hquad
      (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs_half))).differentiableAt
    have hr5 := (hasDerivAt_comp' hquad
      (Real.hasDerivAt_rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hs_half))).differentiableAt
    exact (((hr3.const_mul (-(9 / 2 : ℝ))).fun_add
      (hr5.const_mul (3 / 2 : ℝ))).const_mul (Real.sqrt 3 / 162))
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) (1 / 2) :=
    ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub
      ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2)).congr_deriv (by ring)
  have hrpow3 : ((1 / 4 : ℝ)) ^ (-(3 / 2 : ℝ)) = 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (1 / 2 : ℝ) 2,
      ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    norm_num
  have hrpow5 : ((1 / 4 : ℝ)) ^ (-(5 / 2 : ℝ)) = 32 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (1 / 2 : ℝ) 2,
      ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * -(5 / 2 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    norm_num
  have hf_val : trapAbsMidFactor (1 / 2) = 2 * Real.sqrt 3 / 27 := by
    unfold trapAbsMidFactor
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num, hrpow3, hrpow5]
    ring
  have hd2_mid : HasDerivAt trapAbsMidD1 (-4 * Real.sqrt 3 / 27) (1 / 2) := by
    refine (hf_diff.hasDerivAt.fun_mul hlin).congr_deriv ?_
    rw [hf_val]
    ring
  have hev_d1 : deriv (fun u ↦ |popProfile trapKinks trapJumps 0 1 u|) =ᶠ[𝓝 (1 / 2)]
      trapAbsMidD1 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 2 / 3)] with v hv
    exact hd1_eq v hv
  exact (hev_d1.hasDerivAt_iff.mpr hd2_mid).deriv

/-- Strict negativity $\partial_v^2 |\bar D_{0,1}|(1/2) < 0$ of the root curvature for the
two-kink trap signal. -/
theorem trap_root_deriv2_neg :
    deriv (deriv (fun v ↦ |popProfile trapKinks trapJumps 0 1 v|)) (1 / 2) < 0 := by
  rw [trap_root_deriv2_eq]
  have hs3 : 0 < Real.sqrt 3 := by positivity
  linarith

private lemma popLiveKinks_trap_left : popLiveKinks trapKinks 0 (1 / 2) = {0} := by
  ext j
  fin_cases j <;> simp [mem_popLiveKinks] <;> norm_num

private lemma popLiveKinks_trap_right : popLiveKinks trapKinks (1 / 2) 1 = {1} := by
  ext j
  fin_cases j <;> simp [mem_popLiveKinks] <;> norm_num

private lemma popLiveKinks_trap_retest :
    ¬ (popLiveKinks trapKinks (1 / 3) (2 / 3)).Nonempty := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [mem_popLiveKinks] at hj

private def trapLeftTree : Finset (ℝ × ℝ) :=
  insert (0, 1 / 2) ({(0, 1 / 3)} ∪ {(1 / 3, 1 / 2)})

private def trapRightTree : Finset (ℝ × ℝ) :=
  insert (1 / 2, 1) ({(1 / 2, 2 / 3)} ∪ {(2 / 3, 1)})

private lemma trap_popRun_three :
    popRun trapKinks trapJumps 3 0 1 =
      some ({1 / 3, 2 / 3}, insert (0, 1) (trapLeftTree ∪ trapRightTree)) := by
  have hVroot : (popLiveKinks trapKinks 0 1).Nonempty := ⟨0, by simp [popLiveKinks_trap_root]⟩
  have hL : popRun trapKinks trapJumps 2 0 (1 / 2) = some ({1 / 3}, trapLeftTree) := by
    simpa [trapLeftTree] using popRun_two_of_singleton trapKinks_strictMono trapJumps_ne_zero
      popLiveKinks_trap_left
  have hR : popRun trapKinks trapJumps 2 (1 / 2) 1 = some ({2 / 3}, trapRightTree) := by
    simpa [trapRightTree] using popRun_two_of_singleton trapKinks_strictMono trapJumps_ne_zero
      popLiveKinks_trap_right
  rw [popRun_succ_nonempty hVroot]
  dsimp only
  rw [trap_root_argmax, hL, hR]
  dsimp only
  have hLR : ({(1 / 3 : ℝ)} : Finset ℝ).Nonempty ∨ ({(2 / 3 : ℝ)} : Finset ℝ).Nonempty :=
    Or.inl (Finset.singleton_nonempty _)
  rw [ite_eq_left hLR]
  simp only [Finset.singleton_nonempty, dite_true, Finset.max'_singleton, Finset.min'_singleton]
  rw [ite_eq_right popLiveKinks_trap_retest]
  ext
  simp

/-- Population LABS terminates in three steps on the two-kink trap signal. -/
theorem trap_popTerminates : PopTerminates trapKinks trapJumps :=
  (popTree_and_pop_of_popRun trap_popRun_three).1

/-- Population LABS rejects the spurious root split $1/2$ via the look-ahead re-test on
$(1/3, 2/3)$ and recovers the exact change-point set $\{1/3, 2/3\}$. -/
theorem trap_pop_eq : pop trapKinks trapJumps 0 1 = {1 / 3, 2 / 3} :=
  (popTree_and_pop_of_popRun trap_popRun_three).2.1

/-- Population non-degeneracy holds at all active nodes $(0, 1)$, $(0, 1/2)$, and $(1/2, 1)$ of
the two-kink trap signal's recursion tree. -/
theorem trap_popNonDegenerate : PopNonDegenerate trapKinks trapJumps := by
  have htree := (popTree_and_pop_of_popRun trap_popRun_three).2.2
  rw [PopNonDegenerate_def]
  intro α β hmem hVne
  rw [htree] at hmem
  simp only [trapLeftTree, trapRightTree, Finset.mem_insert, Finset.mem_union,
    Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ |
    ((⟨rfl, rfl⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | (⟨rfl, rfl⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)))
  · refine ⟨fun v hv hamp ↦ (trap_root_unique_max v hv hamp).trans trap_root_argmax.symm, ?_⟩
    rw [trap_root_argmax]
    exact trap_root_deriv2_neg
  · exact singleton_node_nondeg trapKinks_strictMono trapJumps_ne_zero popLiveKinks_trap_left
  · rcases hVne with ⟨j, hj⟩; fin_cases j <;> norm_num [mem_popLiveKinks] at hj
  · rcases hVne with ⟨j, hj⟩; fin_cases j <;> norm_num [mem_popLiveKinks] at hj
  · exact singleton_node_nondeg trapKinks_strictMono trapJumps_ne_zero popLiveKinks_trap_right
  · rcases hVne with ⟨j, hj⟩; fin_cases j <;> norm_num [mem_popLiveKinks] at hj
  · rcases hVne with ⟨j, hj⟩; fin_cases j <;> norm_num [mem_popLiveKinks] at hj

/-- Triangular-array continuous piecewise-linear realization of the two-kink trap signal on
$\{1, \ldots, n\}$, with knots $\lfloor n / 3 \rfloor$, $\lfloor 2n / 3 \rfloor$ and slope jumps
$-1 / n$. -/
def trapArraySignal (n t : ℕ) : ℝ :=
  (t : ℝ) / (n : ℝ) + ∑ j : Fin 2, (trapJumps j / (n : ℝ)) * hinge (triangularKink trapKinks n j) t

/-- Definitional unfolding lemma for `trapArraySignal`. -/
theorem trapArraySignal_def (n t : ℕ) :
    trapArraySignal n t =
      (t : ℝ) / (n : ℝ) +
        ∑ j : Fin 2, (trapJumps j / (n : ℝ)) * hinge (triangularKink trapKinks n j) t := by
  rfl

private lemma second_diff_hinge_eq {b m : ℕ} (hm : 1 ≤ m) :
    hinge b (m + 1) - 2 * hinge b m + hinge b (m - 1) = if b = m then 1 else 0 := by
  by_cases hbm : b = m
  · subst hbm
    rw [ite_eq_left rfl, hinge_of_lt (by omega : b < b + 1), hinge_eq_zero_of_le le_rfl,
      hinge_eq_zero_of_le (Nat.sub_le b 1)]
    push_cast
    ring
  · rw [ite_eq_right hbm]
    rcases lt_or_gt_of_ne hbm with hlt | hgt
    · rw [hinge_of_le (by omega : b ≤ m + 1), hinge_of_le (by omega : b ≤ m),
        hinge_of_le (by omega : b ≤ m - 1)]
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub hm
      rw [hm_cast]
      push_cast
      ring
    · rw [hinge_eq_zero_of_le (by omega : m + 1 ≤ b), hinge_eq_zero_of_le (by omega : m ≤ b),
        hinge_eq_zero_of_le (by omega : m - 1 ≤ b)]
      ring

private lemma slope_jump_eq_of_hinges {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (a₀ a₁ : ℝ) (δ : Fin N → ℝ)
    (hpl : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hτ : StrictMono τ) (hbounds : ∀ j : Fin N, 1 < τ j ∧ τ j < n)
    (hf : ∀ t : ℕ, 1 ≤ t → t ≤ n →
      f t = a₀ + a₁ * (t : ℝ) + ∑ k : Fin N, δ k * hinge (τ k) t) :
    ∀ j : Fin N, θ₂ j.succ - θ₂ j.castSucc = δ j := by
  intro j
  have hm1 : 1 < τ j := (hbounds j).1
  have hmn : τ j < n := (hbounds j).2
  have hm_ge : 1 ≤ τ j := by omega
  have hm_cast : ((τ j - 1 : ℕ) : ℝ) = (τ j : ℝ) - 1 := by simpa using Nat.cast_sub hm_ge
  have heq_f : ∀ (c₀ c₁ : ℝ) (w : Fin N → ℝ),
      (∀ t : ℕ, 1 ≤ t → t ≤ n → f t = c₀ + c₁ * (t : ℝ) + ∑ k : Fin N, w k * hinge (τ k) t) →
      f (τ j + 1) - 2 * f (τ j) + f (τ j - 1) = w j := by
    intro c₀ c₁ w hw
    rw [hw (τ j + 1) (by omega) (by omega), hw (τ j) (by omega) (by omega),
      hw (τ j - 1) (by omega) (by omega)]
    have hsum : (∑ k : Fin N, w k * hinge (τ k) (τ j + 1)) -
        2 * (∑ k : Fin N, w k * hinge (τ k) (τ j)) +
        (∑ k : Fin N, w k * hinge (τ k) (τ j - 1)) =
        ∑ k : Fin N,
          w k * (hinge (τ k) (τ j + 1) - 2 * hinge (τ k) (τ j) + hinge (τ k) (τ j - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hval : (∑ k : Fin N,
        w k * (hinge (τ k) (τ j + 1) - 2 * hinge (τ k) (τ j) + hinge (τ k) (τ j - 1))) = w j := by
      have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin N)),
          w k * (hinge (τ k) (τ j + 1) - 2 * hinge (τ k) (τ j) + hinge (τ k) (τ j - 1)) =
            if k = j then w j else 0 := by
        intro k _
        rw [second_diff_hinge_eq hm_ge]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : τ k ≠ τ j := fun heq ↦ hkj (hτ.injective heq)
          rw [ite_eq_right hne, ite_eq_right hkj, mul_zero]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
    rw [hm_cast]
    push_cast
    linarith [hsum, hval]
  have h1 := heq_f (θ₁ 0) (θ₂ 0) (fun k ↦ θ₂ k.succ - θ₂ k.castSucc)
    fun t ht1 htn ↦ hpl.eq_affine_add_hinges ht1 htn
  have h2 := heq_f a₀ a₁ δ hf
  linarith

private lemma triangularKink_trap_strictMono_and_bounds {n : ℕ} (hn : 6 ≤ n) :
    StrictMono (triangularKink trapKinks n) ∧
      ∀ j : Fin 2, 1 < triangularKink trapKinks n j ∧ triangularKink trapKinks n j < n := by
  have hn_cast : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0_ge : 2 ≤ triangularKink trapKinks n 0 := by
    rw [triangularKink_def trapKinks n 0, trapKinks_zero]
    exact Nat.le_floor (by norm_num; linarith)
  have h0_le : (triangularKink trapKinks n 0 : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) := by
    rw [triangularKink_def trapKinks n 0, trapKinks_zero]
    exact Nat.floor_le (by positivity)
  have h01 : triangularKink trapKinks n 0 + 2 ≤ triangularKink trapKinks n 1 := by
    rw [triangularKink_def trapKinks n 1, trapKinks_one]
    exact Nat.le_floor (by push_cast; linarith)
  have h1_lt : triangularKink trapKinks n 1 < n := by
    rw [triangularKink_def trapKinks n 1, trapKinks_one]
    exact (Nat.floor_lt (by positivity)).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · intro a b hab
    induction a using Fin.cases with
    | zero =>
        induction b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b =>
            induction b using Fin.cases with
            | zero => change triangularKink trapKinks n 0 < triangularKink trapKinks n 1; omega
            | succ b => exact b.elim0
    | succ a =>
        induction a using Fin.cases with
        | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (Nat.not_lt_zero _)
            | succ b =>
                induction b using Fin.cases with
                | zero => exact absurd hab (lt_irrefl _)
                | succ b => exact b.elim0
        | succ a => exact a.elim0
  · intro j
    induction j using Fin.cases with
    | zero => exact ⟨by omega, by omega⟩
    | succ j =>
        induction j using Fin.cases with
        | zero =>
            change 1 < triangularKink trapKinks n 1 ∧ triangularKink trapKinks n 1 < n
            exact ⟨by omega, h1_lt⟩
        | succ j => exact j.elim0

/-- For every sample size $n \ge 6$, `trapArraySignal n` is a continuous piecewise-linear signal
on $\{1, \ldots, n\}$ with knots `triangularKink trapKinks n` and exact slope jumps
`trapJumps j / n`. -/
theorem trapArraySignal_isContinuousPiecewiseLinear {n : ℕ} (hn : 6 ≤ n) :
    ∃ θ₁ θ₂ : Fin 3 → ℝ,
      IsContinuousPiecewiseLinear (trapArraySignal n) n 2 (triangularKink trapKinks n) θ₁ θ₂ ∧
        ∀ j : Fin 2, θ₂ j.succ - θ₂ j.castSucc = trapJumps j / (n : ℝ) := by
  obtain ⟨hmono, hbounds⟩ := triangularKink_trap_strictMono_and_bounds hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hδ : ∀ j : Fin 2, trapJumps j / (n : ℝ) ≠ 0 :=
    fun j ↦ div_ne_zero (trapJumps_ne_zero j) hn_ne
  have hf : ∀ t : ℕ, 1 ≤ t → t ≤ n →
      trapArraySignal n t =
        0 + (1 / (n : ℝ)) * (t : ℝ) +
          ∑ j : Fin 2, (trapJumps j / (n : ℝ)) * hinge (triangularKink trapKinks n j) t := by
    intro t _ _
    rw [trapArraySignal_def]
    ring
  obtain ⟨θ₁, θ₂, hpl⟩ :=
    isContinuousPiecewiseLinear_of_affine_add_hinges 0 (1 / (n : ℝ))
      (fun j ↦ trapJumps j / (n : ℝ)) hmono hbounds hδ hf
  exact ⟨θ₁, θ₂, hpl, slope_jump_eq_of_hinges 0 (1 / (n : ℝ)) _ hpl hmono hbounds hf⟩

/-- Existence of a continuous piecewise-linear triangular-array realization of the two-kink trap
signal for every sample size $n \ge 6$. -/
theorem exists_trap_piecewiseLinear {n : ℕ} (hn : 6 ≤ n) :
    ∃ (f : ℕ → ℝ) (θ₁ θ₂ : Fin 3 → ℝ),
      IsContinuousPiecewiseLinear f n 2 (triangularKink trapKinks n) θ₁ θ₂ ∧
        ∀ j : Fin 2, θ₂ j.succ - θ₂ j.castSucc = trapJumps j / (n : ℝ) := by
  obtain ⟨θ₁, θ₂, hpl, hjump⟩ := trapArraySignal_isContinuousPiecewiseLinear hn
  exact ⟨trapArraySignal n, θ₁, θ₂, hpl, hjump⟩

end TrapSignal

section GaussianNoise

/-- Sample space $\mathbb{R}^{\mathbb{N}}$ of infinite real-valued noise trajectories. -/
abbrev gaussianNoiseSpace : Type :=
  ℕ → ℝ

/-- Infinite-product Gaussian probability measure $\bigotimes_{t \in \mathbb{N}}
\mathcal{N}(0, \sigma^2)$ on `gaussianNoiseSpace`. -/
def gaussianNoiseMeasure (σ : ℝ≥0) : Measure gaussianNoiseSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 (σ ^ 2))

/-- Definitional unfolding lemma for `gaussianNoiseMeasure`. -/
theorem gaussianNoiseMeasure_def (σ : ℝ≥0) :
    gaussianNoiseMeasure σ = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 (σ ^ 2)) := by
  rfl

/-- Coordinate noise process $\varepsilon_t(\omega) = \omega(t)$ on `gaussianNoiseSpace`. -/
def gaussianNoiseSeq (t : ℕ) (ω : gaussianNoiseSpace) : ℝ :=
  ω t

/-- Definitional unfolding lemma for `gaussianNoiseSeq`. -/
theorem gaussianNoiseSeq_def (t : ℕ) (ω : gaussianNoiseSpace) :
    gaussianNoiseSeq t ω = ω t := by
  rfl

/-- Pointwise coordinate evaluation of `gaussianNoiseSeq`. -/
@[simp]
theorem gaussianNoiseSeq_apply (t : ℕ) (ω : gaussianNoiseSpace) :
    gaussianNoiseSeq t ω = ω t := by
  rfl

/-- The infinite-product Gaussian noise measure is a probability measure for every
$\sigma \ge 0$. -/
instance isProbabilityMeasure_gaussianNoiseMeasure (σ : ℝ≥0) :
    IsProbabilityMeasure (gaussianNoiseMeasure σ) := by
  rw [gaussianNoiseMeasure_def]
  infer_instance

private lemma hasLaw_gaussianNoiseSeq (σ : ℝ≥0) (t : ℕ) :
    HasLaw (gaussianNoiseSeq t) (gaussianReal 0 (σ ^ 2)) (gaussianNoiseMeasure σ) := by
  rw [gaussianNoiseMeasure_def]
  exact (measurePreserving_eval_infinitePi
    (μ := fun _ : ℕ ↦ gaussianReal 0 (σ ^ 2)) t).hasLaw

/-- The coordinate variables `gaussianNoiseSeq` are mutually independent under
`gaussianNoiseMeasure σ`. -/
theorem gaussianNoiseSeq_iIndepFun (σ : ℝ≥0) :
    iIndepFun gaussianNoiseSeq (gaussianNoiseMeasure σ) := by
  rw [gaussianNoiseMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 (σ ^ 2))
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-- Every coordinate `gaussianNoiseSeq t` is identically distributed to `gaussianNoiseSeq 0`
under `gaussianNoiseMeasure σ`. -/
theorem gaussianNoiseSeq_identDistrib (σ : ℝ≥0) (t : ℕ) :
    IdentDistrib (gaussianNoiseSeq t) (gaussianNoiseSeq 0)
      (gaussianNoiseMeasure σ) (gaussianNoiseMeasure σ) :=
  (hasLaw_gaussianNoiseSeq σ t).identDistrib (hasLaw_gaussianNoiseSeq σ 0)

/-- Every coordinate `gaussianNoiseSeq t` has a $\sigma^2$-sub-Gaussian moment-generating
function under `gaussianNoiseMeasure σ`. -/
theorem gaussianNoiseSeq_hasSubgaussianMGF (σ : ℝ≥0) (t : ℕ) :
    HasSubgaussianMGF (gaussianNoiseSeq t) (σ ^ 2) (gaussianNoiseMeasure σ) := by
  have hlaw := hasLaw_gaussianNoiseSeq σ t
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [← mgf_pos_iff, mgf_gaussianReal hlaw s]
    exact Real.exp_pos _
  · rw [mgf_gaussianReal hlaw s, zero_mul, zero_add]

/-- Every coordinate `gaussianNoiseSeq t` has exact second moment $\mathbb{E}[\varepsilon_t^2] =
\sigma^2$ under `gaussianNoiseMeasure σ`. -/
theorem gaussianNoiseSeq_integral_sq (σ : ℝ≥0) (t : ℕ) :
    ∫ ω, gaussianNoiseSeq t ω ^ 2 ∂(gaussianNoiseMeasure σ) = (σ : ℝ) ^ 2 := by
  have hlaw := hasLaw_gaussianNoiseSeq σ t
  have hmap : ∫ ω, gaussianNoiseSeq t ω ^ 2 ∂(gaussianNoiseMeasure σ) =
      ∫ x, x ^ 2 ∂(gaussianReal 0 (σ ^ 2)) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  have hvar : Var[fun x ↦ x; gaussianReal 0 (σ ^ 2)] = (σ : ℝ) ^ 2 := by
    simp [NNReal.coe_pow]
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  rw [hmap]
  simpa using hvar

/-- Combined intended-domain non-vacuity witness: for every sample size $n \ge 6$ and noise scale
$\sigma > 0$, the symmetric two-kink trap signal `(trapKinks, trapJumps)` and the i.i.d. Gaussian
product space `(gaussianNoiseSpace, gaussianNoiseMeasure σ, gaussianNoiseSeq)` jointly satisfy
all deterministic signal, population recursion, curvature non-degeneracy, piecewise-linear
realization, and positive-variance sub-Gaussian i.i.d. noise hypotheses. -/
theorem trap_gaussian_joint_nonvacuity {n : ℕ} (hn : 6 ≤ n) {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) :
    StrictMono trapKinks ∧
      (∀ j, trapKinks j ∈ Set.Ioo 0 1) ∧
      (∀ j, trapJumps j ≠ 0) ∧
      PopTerminates trapKinks trapJumps ∧
      PopNonDegenerate trapKinks trapJumps ∧
      pop trapKinks trapJumps 0 1 = {1 / 3, 2 / 3} ∧
      (∃ (f : ℕ → ℝ) (θ₁ θ₂ : Fin 3 → ℝ),
        IsContinuousPiecewiseLinear f n 2 (triangularKink trapKinks n) θ₁ θ₂ ∧
          ∀ j : Fin 2, θ₂ j.succ - θ₂ j.castSucc = trapJumps j / (n : ℝ)) ∧
      IsProbabilityMeasure (gaussianNoiseMeasure σ) ∧
      iIndepFun gaussianNoiseSeq (gaussianNoiseMeasure σ) ∧
      (∀ t : ℕ, IdentDistrib (gaussianNoiseSeq t) (gaussianNoiseSeq 0)
        (gaussianNoiseMeasure σ) (gaussianNoiseMeasure σ)) ∧
      (∀ t : ℕ, HasSubgaussianMGF (gaussianNoiseSeq t) (σ ^ 2) (gaussianNoiseMeasure σ)) ∧
      (∀ t : ℕ, ∫ ω, gaussianNoiseSeq t ω ^ 2 ∂(gaussianNoiseMeasure σ) = (σ : ℝ) ^ 2) ∧
      (∀ t : ℕ, 0 < ∫ ω, gaussianNoiseSeq t ω ^ 2 ∂(gaussianNoiseMeasure σ)) := by
  refine ⟨trapKinks_strictMono, trapKinks_mem_Ioo, trapJumps_ne_zero, trap_popTerminates,
    trap_popNonDegenerate, trap_pop_eq, exists_trap_piecewiseLinear hn,
    isProbabilityMeasure_gaussianNoiseMeasure σ, gaussianNoiseSeq_iIndepFun σ,
    gaussianNoiseSeq_identDistrib σ, gaussianNoiseSeq_hasSubgaussianMGF σ,
    gaussianNoiseSeq_integral_sq σ, fun t ↦ ?_⟩
  rw [gaussianNoiseSeq_integral_sq σ t]
  exact sq_pos_of_pos hσ

end GaussianNoise

end Papers.arxiv_2608_21122

end

end
