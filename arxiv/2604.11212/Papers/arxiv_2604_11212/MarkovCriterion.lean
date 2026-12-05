module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.HigherBlockLinearRep
public import Papers.arxiv_2604_11212.SkewSubspaceFamilies

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Markov Characterization of Sofic Measures and Exponential Order Bound

This module formalizes Section 4 and the exponential Markov-order
bound of Section 6 (`\label{sectionBollobas}`, `\begin{proofof}{of the bound $k = 2^{n^2-1}$}`) of
Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg, Jean Mairesse, and Dominique Perrin,
*Sofic measures* (`arXiv:2604.11212v2`), using the canonical `TauCeti.LinearRepresentation`
carrier and `HigherBlockLinearRep.lean`:

* **Lemma 4.5**: `lemmaJM_cleared` and `lemmaJM` characterize `1`-step
  Markov probability measures `μ` on `A^ℤ` by the word-measure factorization
  `μ̂(a b w) μ̂(b) = μ̂(a b) μ̂(b w)` (equivalently `μ̂(a b w) = μ̂(a b) μ̂(b w) / μ̂(b)` whenever
  `μ̂(b) > 0`), derived from the general-subshift characterization
  `isOneStepMarkovMeasureUnrestricted_iff_jmCleared`.
* **Theorem 4.4**: `theoremHolland_one` and `theoremHolland` prove
  Holland's (1968) criterion: an invariant sofic measure `μ` on `Y` is `k`-step Markov (`k ≥ 1`)
  if and only if, in its minimal (reduced) linear representation `rep` (`IsReducedRep rep`),
  every matrix `rep.matrixWord w` for a word `w` of length `k` has rank at most `1`.
* **Section 6 (`\label{sectionBollobas}`, `k = 2 ^ (n ^ 2 - 1)` bound)**: `theoremNew` combines
  Holland's criterion with the iterated skew-subspace rank-drop bound `rank_le_one_of_length_ge`
  (`SkewSubspaceFamilies.lean`) to show that if an invariant sofic measure with reduced
  representation of dimension `n ≥ 1` is not `K`-step Markov for `K = 2 ^ (n ^ 2 - 1)`, then it
  is not `k`-step Markov for any `k ≥ 1`.

## Source correspondence
* `soficMeasures.tex`:
  - Section 4 (`\label{sectionMarkovSofic}`, lines 570–650):
    `isOneStepMarkovMeasureUnrestricted_iff_jmCleared`, `lemmaJM_cleared`, `lemmaJM`,
    `theoremHolland_one`, `theoremHolland`.
  - Section 6 (`\label{sectionBollobas}`, lines 1074–1078,
    `\begin{proofof}{of the bound $k = 2^{n^2-1}$}`, previewed in Introduction line 192):
    `theoremNew`.
-/

public section

noncomputable section

open Filter MeasureTheory Set SymbolicDynamics.FullShift

namespace Papers.arxiv_2604_11212

/-! ### 1. Word-Measure Characterization of `1`-Step Markov Measures (Lemma 4.5) -/

section LemmaJM

/-- Cleared-denominator identity satisfied by any Markov word function `markovWordFun v M`. -/
private lemma markovWordFun_jm_cleared {A : Type*} (v : A → ℝ) (M : Matrix A A ℝ)
    (a b : A) (w : List A) :
    markovWordFun v M (a :: b :: w) * markovWordFun v M [b] =
      markovWordFun v M [a, b] * markovWordFun v M (b :: w) := by
  simp only [markovWordFun_cons, markovTransitionProd_cons, markovTransitionProd_nil]
  ring

/-- Prefix monotonicity `μ̂(p ++ u) ≤ μ̂(p)` for any shift-invariant probability measure `μ`. -/
private lemma wordMeasure_append_le {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Finite A]
    {X : Subshift A ℤ} {μ : Measure X} (hμ : IsShiftInvariantMeasure X μ)
    (p u : List A) : wordMeasure μ (p ++ u) ≤ wordMeasure μ p := by
  classical
  have : Fintype A := Fintype.ofFinite A
  induction u generalizing p with
  | nil => simp
  | cons c u ih =>
    have hsplit : p ++ (c :: u) = (p ++ [c]) ++ u := by simp
    rw [hsplit]
    refine (ih (p ++ [c])).trans ?_
    rw [wordMeasure_eq_sum_append hμ p]
    exact Finset.single_le_sum (fun x _ ↦ wordMeasure_nonneg μ (p ++ [x])) (Finset.mem_univ c)

/-- General reconstruction of a `1`-step Markov presentation `(v, M)` on an arbitrary subshift `X`
from the cleared JM identity `μ̂(a b w) μ̂(b) = μ̂(a b) μ̂(b w)` by directing zero-measure rows to a
positive-measure symbol `b₀` so `markovSubshift M ≤ measureSupport X μ ≤ X`. -/
private lemma isOneStepMarkovMeasureUnrestricted_of_jmCleared {B : Type*}
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] [Fintype B]
    {X : Subshift B ℤ} {μ : Measure X} (hμ : IsShiftInvariantMeasure X μ)
    (hcle : ∀ (a b : B) (w : List B),
      wordMeasure μ (a :: b :: w) * wordMeasure μ [b] =
        wordMeasure μ [a, b] * wordMeasure μ (b :: w)) :
    IsOneStepMarkovMeasureUnrestricted X μ := by
  classical
  have hb0_ex : ∃ b₀ : B, 0 < wordMeasure μ [b₀] := by
    by_contra hno
    push Not at hno
    have hsum0 : (∑ b : B, wordMeasure μ [b]) ≤ 0 := Finset.sum_nonpos fun b _ ↦ hno b
    have h1 := wordMeasure_eq_sum_append hμ []
    rw [wordMeasure_nil hμ] at h1
    simp only [List.nil_append] at h1
    linarith
  obtain ⟨b₀, hb₀⟩ := hb0_ex
  let v : B → ℝ := fun a ↦ wordMeasure μ [a]
  let M : Matrix B B ℝ := Matrix.of fun a b ↦
    if 0 < wordMeasure μ [a] then wordMeasure μ [a, b] / wordMeasure μ [a]
    else if b = b₀ then 1 else 0
  have hv_nonneg : ∀ a : B, 0 ≤ v a := fun a ↦ wordMeasure_nonneg μ [a]
  have hv_sum : ∑ a : B, v a = 1 := by
    have h0 := wordMeasure_eq_sum_append hμ []
    rw [wordMeasure_nil hμ] at h0
    simpa [v] using h0.symm
  have hM_nonneg : ∀ a b : B, 0 ≤ M a b := by
    intro a b
    dsimp only [M, Matrix.of_apply]
    split_ifs with ha hb
    · exact div_nonneg (wordMeasure_nonneg μ [a, b]) (le_of_lt ha)
    · exact zero_le_one
    · exact le_rfl
  have hM_row : ∀ a : B, ∑ b : B, M a b = 1 := by
    intro a
    dsimp only [M, Matrix.of_apply]
    by_cases ha : 0 < wordMeasure μ [a]
    · simp only [ha, ↓reduceIte, ← Finset.sum_div]
      have hsum := wordMeasure_eq_sum_append hμ [a]
      have hsum' : ∑ b : B, wordMeasure μ [a, b] = wordMeasure μ [a] := by
        simpa using hsum.symm
      rw [hsum', div_self (ne_of_gt ha)]
    · simp only [ha, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  have hpair_prod : ∀ a b : B, v a * M a b = wordMeasure μ [a, b] := by
    intro a b
    dsimp only [v, M, Matrix.of_apply]
    by_cases ha : 0 < wordMeasure μ [a]
    · simp only [ha, ↓reduceIte]
      exact mul_div_cancel₀ _ (ne_of_gt ha)
    · simp only [ha, ↓reduceIte]
      have ha0 : wordMeasure μ [a] = 0 :=
        le_antisymm (not_lt.mp ha) (wordMeasure_nonneg μ [a])
      have hab_le : wordMeasure μ [a, b] ≤ wordMeasure μ [a] := by
        simpa using wordMeasure_append_le hμ [a] [b]
      have hab0 : wordMeasure μ [a, b] = 0 :=
        le_antisymm (hab_le.trans ha0.le) (wordMeasure_nonneg μ [a, b])
      rw [ha0, zero_mul, hab0]
  have hstat : ProbabilityTheory.IsStationaryMeasure M v := by
    ext b
    simp only [Matrix.vecMul, dotProduct]
    simp_rw [hpair_prod]
    have hsum := wordMeasure_eq_sum_prepend hμ [b]
    simpa [v] using hsum.symm
  have hp : IsMarkovPairUnrestricted v M := ⟨⟨hv_nonneg, hv_sum⟩, ⟨hM_nonneg, hM_row⟩, hstat⟩
  have hword_len : ∀ (m : ℕ) (w : List B), w.length = m →
      wordMeasure μ w = markovWordFun v M w := by
    intro m
    induction m with
    | zero =>
      intro w hw
      obtain rfl : w = [] := List.length_eq_zero_iff.mp hw
      rw [wordMeasure_nil hμ, markovWordFun_nil]
    | succ m ih =>
      intro w hw
      cases w with
      | nil => simp at hw
      | cons a u =>
        cases u with
        | nil =>
          simp [v, markovWordFun_cons, markovTransitionProd_nil]
        | cons b u' =>
          have hlen_bu : (b :: u').length = m := by simp at hw; omega
          have ih_bu := ih (b :: u') hlen_bu
          by_cases hb : 0 < wordMeasure μ [b]
          · have hjm := hcle a b u'
            rw [ih_bu, markovWordFun_cons] at hjm
            have hmul : markovWordFun v M (a :: b :: u') * wordMeasure μ [b] =
                wordMeasure μ [a, b] * (v b * markovTransitionProd M b u') := by
              rw [markovWordFun_cons, markovTransitionProd_cons, ← mul_assoc, hpair_prod a b]
              dsimp only [v]
              ring
            exact mul_right_cancel₀ (ne_of_gt hb) (hjm.trans hmul.symm)
          · have hb0 : wordMeasure μ [b] = 0 :=
              le_antisymm (not_lt.mp hb) (wordMeasure_nonneg μ [b])
            have hbu_le : wordMeasure μ (b :: u') ≤ wordMeasure μ [b] := by
              simpa using wordMeasure_append_le hμ [b] u'
            have hbu0 : wordMeasure μ (b :: u') = 0 :=
              le_antisymm (hbu_le.trans hb0.le) (wordMeasure_nonneg μ (b :: u'))
            have habu_le : wordMeasure μ (a :: b :: u') ≤ wordMeasure μ (b :: u') := by
              rw [wordMeasure_eq_sum_prepend hμ (b :: u')]
              exact Finset.single_le_sum
                (fun x _ ↦ wordMeasure_nonneg μ (x :: b :: u')) (Finset.mem_univ a)
            have habu0 : wordMeasure μ (a :: b :: u') = 0 :=
              le_antisymm (habu_le.trans hbu0.le) (wordMeasure_nonneg μ (a :: b :: u'))
            have hab_le : wordMeasure μ [a, b] ≤ wordMeasure μ [b] := by
              rw [wordMeasure_eq_sum_prepend hμ [b]]
              exact Finset.single_le_sum
                (fun x _ ↦ wordMeasure_nonneg μ (x :: [b])) (Finset.mem_univ a)
            have hab0 : wordMeasure μ [a, b] = 0 :=
              le_antisymm (hab_le.trans hb0.le) (wordMeasure_nonneg μ [a, b])
            rw [habu0, markovWordFun_cons, markovTransitionProd_cons, ← mul_assoc,
              hpair_prod a b, hab0, zero_mul]
  have hXM : markovSubshift M ≤ X := by
    intro z hz
    have hpos_v : ∀ i : ℤ, 0 < v (z i) := by
      intro i
      have hstep := hz (i - 1)
      have hidx : i - 1 + 1 = i := by omega
      rw [hidx] at hstep
      dsimp only [M, Matrix.of_apply] at hstep
      split_ifs at hstep with ha hb
      · have hab_pos : 0 < wordMeasure μ [z (i - 1), z i] :=
          lt_of_le_of_ne (wordMeasure_nonneg μ _) fun h0 ↦ by
            rw [← h0, zero_div] at hstep
            exact lt_irrefl 0 hstep
        have hab_le : wordMeasure μ [z (i - 1), z i] ≤ wordMeasure μ [z i] := by
          rw [wordMeasure_eq_sum_prepend hμ [z i]]
          exact Finset.single_le_sum
            (fun x _ ↦ wordMeasure_nonneg μ (x :: [z i])) (Finset.mem_univ (z (i - 1)))
        exact lt_of_lt_of_le hab_pos hab_le
      · rw [hb]
        exact hb₀
      · exact absurd hstep (lt_irrefl 0)
    have htrans_pos : ∀ (m : ℕ) (i : ℤ),
        0 < markovTransitionProd M (z i)
          (List.ofFn fun j : Fin m ↦ z (i + 1 + (j.1 : ℤ))) := by
      intro m
      induction m with
      | zero =>
        intro i
        simp [markovTransitionProd_nil]
      | succ m ih =>
        intro i
        rw [List.ofFn_succ, markovTransitionProd_cons]
        have hshift :
            (fun j : Fin m ↦ z (i + 1 + ((j.succ).1 : ℤ))) =
              fun j : Fin m ↦ z (i + 1 + 1 + (j.1 : ℤ)) := by
          funext j
          congr 1
          simp only [Fin.val_succ]
          push_cast
          ring
        have h1 : 0 < M (z i) (z (i + 1)) := hz i
        have h2 : 0 < markovTransitionProd M (z (i + 1))
            (List.ofFn fun j : Fin m ↦ z (i + 1 + ((j.succ).1 : ℤ))) := by
          rw [hshift]
          exact ih (i + 1)
        have hsum_cast : i + 1 + ((0 : Fin (m + 1)).1 : ℤ) = i + 1 := by simp
        rw [hsum_cast]
        exact mul_pos h1 h2
    have hsupp : z ∈ measureSupport X μ := by
      intro i m
      rw [hword_len m _ List.length_ofFn]
      cases m with
      | zero => simp [markovWordFun_nil]
      | succ m =>
        rw [List.ofFn_succ, markovWordFun_cons]
        have hidx0 : i + ((0 : Fin (m + 1)).1 : ℤ) = i := by simp
        have htail :
            (fun j : Fin m ↦ z (i + ((j.succ).1 : ℤ))) =
              fun j : Fin m ↦ z (i + 1 + (j.1 : ℤ)) := by
          funext j
          congr 1
          simp only [Fin.val_succ]
          push_cast
          ring
        rw [hidx0, htail]
        exact mul_pos (hpos_v i) (htrans_pos m i)
    exact measureSupport_le X μ hsupp
  exact isOneStepMarkovMeasureUnrestricted_iff.mpr
    ⟨hμ, v, M, hp, hXM, fun w ↦ hword_len w.length w rfl⟩

/-- **Cleared-denominator characterization of `1`-step Markov measures on any subshift `X`**: a
shift-invariant probability measure `μ` on `X` is an unrestricted `1`-step Markov measure on `X` if
and only if `μ̂(a b w) μ̂(b) = μ̂(a b) μ̂(b w)` for all `a, b ∈ B` and `w ∈ B*`. -/
theorem isOneStepMarkovMeasureUnrestricted_iff_jmCleared {B : Type*}
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] [Fintype B]
    {X : Subshift B ℤ} {μ : Measure X} (hμ : IsShiftInvariantMeasure X μ) :
    IsOneStepMarkovMeasureUnrestricted X μ ↔
      ∀ (a b : B) (w : List B),
        wordMeasure μ (a :: b :: w) * wordMeasure μ [b] =
          wordMeasure μ [a, b] * wordMeasure μ (b :: w) := by
  constructor
  · intro hmarkov a b w
    obtain ⟨_, v, M, _, _, hword⟩ := isOneStepMarkovMeasureUnrestricted_iff.mp hmarkov
    rw [hword (a :: b :: w), hword [b], hword [a, b], hword (b :: w)]
    exact markovWordFun_jm_cleared v M a b w
  · exact isOneStepMarkovMeasureUnrestricted_of_jmCleared hμ

/-- **Lemma 4.5 (`\label{lemmaJM}`, cleared-denominator form)**: a shift-invariant probability
measure `μ` on the full shift `A^ℤ` is `1`-step Markov if and only if
`μ̂(a b w) μ̂(b) = μ̂(a b) μ̂(b w)` for all `a, b ∈ A` and `w ∈ A*`. -/
theorem lemmaJM_cleared {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]
    {μ : Measure (⊤ : Subshift A ℤ)} (hμ : IsShiftInvariantMeasure ⊤ μ) :
    IsOneStepMarkovMeasureUnrestricted ⊤ μ ↔
      ∀ (a b : A) (w : List A),
        wordMeasure μ (a :: b :: w) * wordMeasure μ [b] =
          wordMeasure μ [a, b] * wordMeasure μ (b :: w) :=
  isOneStepMarkovMeasureUnrestricted_iff_jmCleared hμ

/-- **Lemma 4.5 (`\label{lemmaJM}`, division form)**: if `μ` is a `1`-step Markov measure on
`A^ℤ` and `μ̂(b) > 0`, then `μ̂(a b w) = μ̂(a b) μ̂(b w) / μ̂(b)` for all `a ∈ A` and `w ∈ A*`. -/
theorem lemmaJM {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]
    {μ : Measure (⊤ : Subshift A ℤ)} (hμ : IsShiftInvariantMeasure ⊤ μ)
    (hmarkov : IsOneStepMarkovMeasureUnrestricted ⊤ μ)
    (a b : A) (w : List A) (hb : 0 < wordMeasure μ [b]) :
    wordMeasure μ (a :: b :: w) =
      wordMeasure μ [a, b] * wordMeasure μ (b :: w) / wordMeasure μ [b] :=
  eq_div_of_mul_eq (ne_of_gt hb) ((lemmaJM_cleared hμ).mp hmarkov a b w)

end LemmaJM

/-! ### 2. Holland's Rank-`1` Criterion for `k`-Step Markov Measures (Theorem 4.4) -/

section TheoremHolland

/-- Every sofic morphism measure on `Y` is a shift-invariant probability measure. -/
theorem isShiftInvariantMeasure_of_isSoficMorphismMeasure {A : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ) :
    IsShiftInvariantMeasure Y μ := by
  rcases hμ with ⟨B, tB, dB, mB, bB, ftB, _, X, μ₀, ϕ, _, hμ₀, hϕ, rfl⟩
  have : SecondCountableTopology B := Finite.toSecondCountableTopology
  have hμ₀_inv : IsShiftInvariantMeasure X μ₀ :=
    (isOneStepMarkovMeasureUnrestricted_iff.mp hμ₀).1
  exact isShiftInvariantMeasure_map hμ₀_inv hϕ.1 fun x ↦ hϕ.2 1 x

/-- Pushing a measure `μ` on `Y` forward along `Set.inclusion (le_top : Y ≤ ⊤)` preserves all
word measures `wordMeasure`. -/
theorem wordMeasure_map_inclusion_top {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {Y : Subshift A ℤ} {μ : Measure Y} (w : List A) :
    wordMeasure (μ.map (Set.inclusion (le_top : Y ≤ ⊤))) w = wordMeasure μ w := by
  have hcont : Continuous (Set.inclusion (le_top : Y ≤ ⊤)) := continuous_inclusion le_top
  have hmeas : MeasurableSet (subshiftCylinder (⊤ : Subshift A ℤ) w) :=
    measurableSet_subshiftCylinder ⊤ w
  rw [wordMeasure_def, measureReal_def, Measure.map_apply hcont.measurable hmeas,
    ← measureReal_def, wordMeasure_def]
  congr 1

/-- A shift-invariant probability measure `μ` on `Y` is unrestricted `1`-step Markov on `Y` if
and only if its pushforward to the full shift `⊤` is unrestricted `1`-step Markov on `⊤`. -/
theorem isOneStepMarkovMeasureUnrestricted_iff_map_inclusion_top {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsShiftInvariantMeasure Y μ) :
    IsOneStepMarkovMeasureUnrestricted Y μ ↔
      IsOneStepMarkovMeasureUnrestricted ⊤ (μ.map (Set.inclusion (le_top : Y ≤ ⊤))) := by
  have htop_inv : IsShiftInvariantMeasure ⊤ (μ.map (Set.inclusion (le_top : Y ≤ ⊤))) :=
    isShiftInvariantMeasure_map hμ (continuous_inclusion le_top) fun _ ↦ rfl
  rw [isOneStepMarkovMeasureUnrestricted_iff_jmCleared hμ,
    isOneStepMarkovMeasureUnrestricted_iff_jmCleared htop_inv]
  simp only [wordMeasure_map_inclusion_top]

/-- A shift-invariant probability measure `μ` on `Y` is unrestricted `k`-step Markov on `Y` if
and only if its pushforward to the full shift `⊤` is unrestricted `k`-step Markov on `⊤`. -/
theorem isKStepMarkovMeasureUnrestricted_iff_map_inclusion_top {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsShiftInvariantMeasure Y μ) (k : ℕ) :
    IsKStepMarkovMeasureUnrestricted Y μ k ↔
      IsKStepMarkovMeasureUnrestricted ⊤ (μ.map (Set.inclusion (le_top : Y ≤ ⊤))) k := by
  classical
  rw [isKStepMarkovMeasureUnrestricted_iff, isKStepMarkovMeasureUnrestricted_iff]
  refine exists_congr fun hk ↦ ?_
  let ν : Measure (⊤ : Subshift A ℤ) := μ.map (Set.inclusion (le_top : Y ≤ ⊤))
  have hν_inv : IsShiftInvariantMeasure ⊤ ν :=
    isShiftInvariantMeasure_map hμ (continuous_inclusion le_top) fun _ ↦ rfl
  let X_k := Y.twoSidedHigherBlock hk
  let T_k := (⊤ : Subshift A ℤ).twoSidedHigherBlock hk
  let μ_k : Measure X_k := μ.map (Y.twoSidedHigherBlockHomeomorph hk)
  let ν_k : Measure T_k := ν.map ((⊤ : Subshift A ℤ).twoSidedHigherBlockHomeomorph hk)
  have hμk_inv : IsShiftInvariantMeasure X_k μ_k :=
    isShiftInvariantMeasure_map hμ (Y.twoSidedHigherBlockHomeomorph hk).continuous
      (fun x ↦ Y.twoSidedHigherBlockHomeomorph_restrictShift hk 1 x)
  have hνk_inv : IsShiftInvariantMeasure T_k ν_k :=
    isShiftInvariantMeasure_map hν_inv
      ((⊤ : Subshift A ℤ).twoSidedHigherBlockHomeomorph hk).continuous
      (fun x ↦ (⊤ : Subshift A ℤ).twoSidedHigherBlockHomeomorph_restrictShift hk 1 x)
  rw [isOneStepMarkovMeasureUnrestricted_iff_jmCleared hμk_inv,
    isOneStepMarkovMeasureUnrestricted_iff_jmCleared hνk_inv]
  have hword_eq : ∀ (u : Fin k → A) (U : List (Fin k → A)),
      wordMeasure ν_k (u :: U) = wordMeasure μ_k (u :: U) := by
    intro u U
    dsimp only [ν_k, T_k, μ_k, X_k]
    rw [wordMeasure_twoSidedHigherBlock_cons ⊤ ν hk u U,
      wordMeasure_twoSidedHigherBlock_cons Y μ hk u U]
    split_ifs
    · exact wordMeasure_map_inclusion_top (projHigherBlockChain hk u U)
    · rfl
  simp only [hword_eq]

/-- **Theorem 4.4 (`\label{theoremHolland}`, `k = 1` case)**: an invariant sofic measure `μ` on
`Y` is `1`-step Markov on `Y` if and only if in its reduced linear representation `(λ, φ, γ)`,
every letter matrix `φ(a)` has rank at most `1`. -/
theorem theoremHolland_one {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {n : ℕ} (_hn : 0 < n) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w) :
    IsOneStepMarkovMeasureUnrestricted Y μ ↔
      ∀ a : A, (rep.transition a).rank ≤ 1 := by
  classical
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  have hμ_inv : IsShiftInvariantMeasure Y μ := isShiftInvariantMeasure_of_isSoficMorphismMeasure hμ
  constructor
  · intro hmarkov a
    obtain ⟨_, v, M, hp, _, hM_word⟩ := isOneStepMarkovMeasureUnrestricted_iff.mp hmarkov
    let m := Fintype.card A
    let e : Fin m ≃ A := (Fintype.equivFin A).symm
    let repM : TauCeti.LinearRepresentation A (Fin m) ℝ :=
      { init := fun i ↦ v (e i)
        transition := fun a ↦ Matrix.of fun i j ↦ if a = e j then M (e i) (e j) else 0
        final := fun _ ↦ 1 }
    obtain ⟨hrepM_word, hrepM_rank⟩ := oneStepMarkovRep_properties v M hp
    have hequiv : EquivalentRep repM rep := by
      ext w
      rw [hrepM_word w, hrep w, hM_word w]
    have hle := matrixWord_rank_le_of_equivalent_reduced hequiv hred [a]
    rw [TauCeti.LinearRepresentation.matrixWord_singleton,
      TauCeti.LinearRepresentation.matrixWord_singleton] at hle
    exact hle.trans (hrepM_rank a)
  · intro hrank
    refine (isOneStepMarkovMeasureUnrestricted_iff_jmCleared hμ_inv).mpr fun a b w ↦ ?_
    rw [← hrep, ← hrep, ← hrep, ← hrep]
    obtain ⟨ca, la, hphia⟩ := (rank_le_one_iff_exists_outer (rep.transition a)).mp (hrank a)
    obtain ⟨cb, lb, hphib⟩ := (rank_le_one_iff_exists_outer (rep.transition b)).mp (hrank b)
    have h_b : rep.eval [b] = dotProduct rep.init cb * dotProduct lb rep.final := by
      rw [eval_eq_dotProduct_colVec, ← colVec_nil rep, colVec_cons, hphib,
        dotProduct_mulVec_vecMulVec]
    have h_bw : rep.eval (b :: w) =
        dotProduct rep.init cb * dotProduct lb (colVec rep w) := by
      rw [eval_eq_dotProduct_colVec, colVec_cons, hphib, dotProduct_mulVec_vecMulVec]
    have h_ab : rep.eval [a, b] =
        dotProduct rep.init ca * (dotProduct la cb * dotProduct lb rep.final) := by
      rw [eval_eq_dotProduct_colVec, colVec_cons, colVec_cons, colVec_nil, hphia,
        dotProduct_mulVec_vecMulVec, hphib, dotProduct_mulVec_vecMulVec]
    have h_abw : rep.eval (a :: b :: w) =
        dotProduct rep.init ca * (dotProduct la cb * dotProduct lb (colVec rep w)) := by
      rw [eval_eq_dotProduct_colVec, colVec_cons, colVec_cons, hphia,
        dotProduct_mulVec_vecMulVec, hphib, dotProduct_mulVec_vecMulVec]
    rw [h_abw, h_b, h_ab, h_bw]
    ring

/-- **Theorem 4.4 (`\label{theoremHolland}`, general `k ≥ 1` case)**: an invariant sofic measure
`μ` on `Y` is `k`-step Markov on `Y` (`k ≥ 1`) if and only if in its reduced linear representation
`(λ, φ, γ)`, every matrix `φ(w)` corresponding to a word `w` of length `k` has rank at most `1`. -/
theorem theoremHolland {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {n : ℕ} (_hn : 0 < n) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    {k : ℕ} (hk : 0 < k) :
    IsKStepMarkovMeasureUnrestricted Y μ k ↔
      ∀ w : List A, w.length = k → (rep.matrixWord w).rank ≤ 1 := by
  classical
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  let X_k := Y.twoSidedHigherBlock hk
  let γ_k := Y.twoSidedHigherBlockHomeomorph hk
  let μ_k : Measure X_k := μ.map γ_k
  have hμ_inv : IsShiftInvariantMeasure Y μ := isShiftInvariantMeasure_of_isSoficMorphismMeasure hμ
  have hμ_k_inv : IsShiftInvariantMeasure X_k μ_k :=
    isShiftInvariantMeasure_map hμ_inv γ_k.continuous
      (fun x ↦ Y.twoSidedHigherBlockHomeomorph_restrictShift hk 1 x)
  have hk_iff : IsKStepMarkovMeasureUnrestricted Y μ k ↔
      IsOneStepMarkovMeasureUnrestricted X_k μ_k := by
    rw [isKStepMarkovMeasureUnrestricted_iff]
    exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨hk, hm⟩⟩
  rw [hk_iff]
  constructor
  · intro hmarkov w hw
    obtain ⟨_, v, M, hp, _, hM_word⟩ := isOneStepMarkovMeasureUnrestricted_iff.mp hmarkov
    let repM := higherBlockMarkovRep hk v M
    obtain ⟨hrepM_word, hrepM_rank⟩ := higherBlockMarkovRep_properties hμ_inv hk hp hM_word
    have hequiv : EquivalentRep repM rep := by
      ext u
      rw [hrepM_word u, hrep u]
    exact (matrixWord_rank_le_of_equivalent_reduced hequiv hred w).trans (hrepM_rank w hw)
  · intro hrank
    refine (isOneStepMarkovMeasureUnrestricted_iff_jmCleared hμ_k_inv).mpr fun u₁ u₂ U ↦ ?_
    by_cases hval : ValidHigherBlockList (u₁ :: u₂ :: U)
    · obtain ⟨hov, htail⟩ := (validHigherBlockList_cons_cons_iff u₁ u₂ U).mp hval
      have hval_u₂ : ValidHigherBlockList [u₂] := validHigherBlockList_singleton u₂
      have hval_u₁₂ : ValidHigherBlockList [u₁, u₂] :=
        (validHigherBlockList_cons_cons_iff u₁ u₂ []).mpr ⟨hov, hval_u₂⟩
      rw [wordMeasure_twoSidedHigherBlock_cons Y μ hk u₁ (u₂ :: U),
        ite_eq_left_iff.mpr fun h ↦ absurd hval h,
        wordMeasure_twoSidedHigherBlock_cons Y μ hk u₂ [],
        ite_eq_left_iff.mpr fun h ↦ absurd hval_u₂ h,
        wordMeasure_twoSidedHigherBlock_cons Y μ hk u₁ [u₂],
        ite_eq_left_iff.mpr fun h ↦ absurd hval_u₁₂ h,
        wordMeasure_twoSidedHigherBlock_cons Y μ hk u₂ U,
        ite_eq_left_iff.mpr fun h ↦ absurd htail h,
        ← hrep, ← hrep, ← hrep, ← hrep]
      let tailA : List A := U.map (fun b ↦ b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
      have hp_u₂ : projHigherBlockChain hk u₂ [] = List.ofFn u₂ :=
        projHigherBlockChain_nil hk u₂
      have hp_u₂U : projHigherBlockChain hk u₂ U = List.ofFn u₂ ++ tailA := rfl
      have hp_u₁₂ : projHigherBlockChain hk u₁ [u₂] =
          [u₁ ⟨0, hk⟩] ++ List.ofFn u₂ := by
        rw [projHigherBlockChain_cons_of_overlap hk hov [], hp_u₂]
        rfl
      have hp_u₁₂U : projHigherBlockChain hk u₁ (u₂ :: U) =
          [u₁ ⟨0, hk⟩] ++ (List.ofFn u₂ ++ tailA) := by
        rw [projHigherBlockChain_cons_of_overlap hk hov U, hp_u₂U]
        rfl
      rw [hp_u₂, hp_u₂U, hp_u₁₂, hp_u₁₂U]
      obtain ⟨c, l, hphi_u₂⟩ :=
        (rank_le_one_iff_exists_outer (rep.matrixWord (List.ofFn u₂))).mp
          (hrank (List.ofFn u₂) List.length_ofFn)
      have h_1 : rep.eval (List.ofFn u₂) = dotProduct rep.init c * dotProduct l rep.final := by
        rw [eval_eq_dotProduct_colVec, ← colVec_nil rep,
          show List.ofFn u₂ = List.ofFn u₂ ++ [] from (List.append_nil _).symm,
          colVec_append, hphi_u₂, dotProduct_mulVec_vecMulVec]
      have h_2 : rep.eval (List.ofFn u₂ ++ tailA) =
          dotProduct rep.init c * dotProduct l (colVec rep tailA) := by
        rw [eval_eq_dotProduct_colVec, colVec_append, hphi_u₂, dotProduct_mulVec_vecMulVec]
      have h_3 : rep.eval ([u₁ ⟨0, hk⟩] ++ List.ofFn u₂) =
          dotProduct (rep.evalVec [u₁ ⟨0, hk⟩]) c * dotProduct l rep.final := by
        rw [eval_append_colVec, ← colVec_nil rep,
          show List.ofFn u₂ = List.ofFn u₂ ++ [] from (List.append_nil _).symm,
          colVec_append, hphi_u₂, dotProduct_mulVec_vecMulVec]
      have h_4 : rep.eval ([u₁ ⟨0, hk⟩] ++ (List.ofFn u₂ ++ tailA)) =
          dotProduct (rep.evalVec [u₁ ⟨0, hk⟩]) c * dotProduct l (colVec rep tailA) := by
        rw [eval_append_colVec, colVec_append, hphi_u₂, dotProduct_mulVec_vecMulVec]
      rw [h_4, h_1, h_3, h_2]
      ring
    · rw [wordMeasure_twoSidedHigherBlock_cons Y μ hk u₁ (u₂ :: U),
        ite_eq_right_iff.mpr fun h ↦ absurd h hval, zero_mul]
      rw [validHigherBlockList_cons_cons_iff u₁ u₂ U, not_and] at hval
      by_cases hov : BlockOverlap u₁ u₂
      · have hntail := hval hov
        rw [wordMeasure_twoSidedHigherBlock_cons Y μ hk u₂ U,
          ite_eq_right_iff.mpr fun h ↦ absurd h hntail, mul_zero]
      · have hn12 : ¬ ValidHigherBlockList [u₁, u₂] := fun h12 ↦
          hov ((validHigherBlockList_cons_cons_iff u₁ u₂ []).mp h12).1
        rw [wordMeasure_twoSidedHigherBlock_cons Y μ hk u₁ [u₂],
          ite_eq_right_iff.mpr fun h ↦ absurd h hn12, zero_mul]

end TheoremHolland

/-! ### 3. Exponential Bound for Markov Order Identification (Section 6, `k = 2^{n^2-1}`) -/

section TheoremNew

/-- Multiplicative evaluation `rep.matrixWord w` agrees with the list product
`(w.map rep.transition).prod`. -/
private lemma matrixWord_eq_map_prod {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (w : List A) :
    rep.matrixWord w = (w.map rep.transition).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- **Section 6 (`\label{sectionBollobas}`, lines 1074–1078,
`\begin{proofof}{of the bound $k = 2^{n^2-1}$}`, previewed in Introduction line 192)**: let `μ`
be an invariant sofic measure on `Y` with a reduced linear representation `(λ, φ, γ)` of
dimension `n ≥ 1`, and set `K = 2 ^ (n ^ 2 - 1)`. If `μ` is not a `K`-step Markov measure, then
`μ` is not a `k`-step Markov measure for any `k ≥ 1`. -/
theorem theoremNew {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {n : ℕ} (hn : 1 ≤ n) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    (hnotK : ¬ IsKStepMarkovMeasureUnrestricted Y μ (2 ^ (n ^ 2 - 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsKStepMarkovMeasureUnrestricted Y μ k := by
  classical
  intro hmarkov_k
  apply hnotK
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := by omega
  have hrank_k := (theoremHolland hμ hn_pos rep hred hrep hk_pos).mp hmarkov_k
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := Set.range rep.transition
  have hdrop : ∃ L : ℕ, ∀ (ms : List (Matrix (Fin n) (Fin n) ℝ)),
      ms.length = L → (∀ M ∈ ms, M ∈ S) → ms.prod.rank ≤ 1 := by
    refine ⟨k, fun ms hms_len hms_mem ↦ ?_⟩
    have hex : ∀ i : Fin ms.length, ∃ a : A, rep.transition a = ms[i.1] := fun i ↦
      hms_mem ms[i.1] (List.getElem_mem i.2)
    let w : List A := List.ofFn fun i : Fin ms.length ↦ Classical.choose (hex i)
    have hw_map : w.map rep.transition = ms := by
      refine List.ext_getElem (by simp [w]) fun i hi₁ hi₂ ↦ ?_
      simp only [w, List.getElem_map, List.getElem_ofFn]
      exact Classical.choose_spec (hex ⟨i, hi₂⟩)
    have hw_len : w.length = k := by
      simp [w, hms_len]
    rw [← hw_map, ← matrixWord_eq_map_prod]
    exact hrank_k w hw_len
  refine (theoremHolland hμ hn_pos rep hred hrep (Nat.two_pow_pos _)).mpr fun w hw_len ↦ ?_
  rw [matrixWord_eq_map_prod]
  exact rank_le_one_of_length_ge hn S hdrop (w.map rep.transition) (by simpa using hw_len)
    (fun M hM ↦ by
      rcases List.mem_map.mp hM with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩)

end TheoremNew

end Papers.arxiv_2604_11212
