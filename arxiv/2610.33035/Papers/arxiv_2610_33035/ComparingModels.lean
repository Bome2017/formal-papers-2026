module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.Defs
public import Papers.arxiv_2610_33035.Generation
public import Papers.arxiv_2610_33035.MaxEntropy
public import Papers.arxiv_2610_33035.LengthTuningBase
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Comparing Generative Models: Succession, Position, and Head-to-Head

This module formalizes Section 6 (`sec:comparing`, including footnote 2 and the ballot-completion
setting of `subsec:completion` and footnote 4) of Duchin and Tapp (`arXiv:2610.33035v1`),
comparing the succession (`sarw`), positional, and head-to-head (`h2h`) generative models and their
length-`m` completion counterparts.

## Main declarations

- `successionBallotDist`, `sarwCompletionMatrix`, `sarwCompletionDist`,
  `sarwCompletion_complete`: the succession model `genBallotDist .sarw (successionMatrix P)` and
  its completion-mode variant `tunedMatrix M 0`, assigning zero probability to incomplete ballots
  under positive reachability.
- `posCandFreq`, `posStopFreq`, `posAvailMass`, `posAux`, `posBallotProb`, `posBallotDist`,
  `posStopFreq_zero`, `posStopFreq_add_sum_posCandFreq`, `sum_posBallotProb_eq_one`,
  `posCompletionAux`, `posCompletionBallotProb`, `posCompletionDist`, `posCompletion_complete`,
  `posCappedCandFreq`, `posCappedCompletionBallotProb`, `posCappedCompletionDist`,
  `posCappedCompletion_complete`: positional frequencies, sequential rank-by-rank generation,
  mass-1 normalization, and completion mode (including capped-rank fallback as in footnote 4).
- `ballotPrefers`, `h2hMatrix`, `h2hMatrix_diag`, `h2hMatrix_sum_cand`, `h2hMatrix_star_sum`,
  `h2hInsertCand`, `h2hInsertStar`, `h2hRunOrder`, `h2hRawDist`, `h2hRawDist_empty_possible`,
  `h2hBallotDist`, `h2hBallotDist_toReal`, `h2hCompletionDist`, `h2hCompletion_complete`:
  pairwise head-to-head matrix, randomized insertion sort over `Equiv.Perm (Option C)`, witness
  showing empty ballots occur with positive probability (footnote 2), conditioned distribution on
  nonempty ballots, and completion mode omitting `⋆`.

## Source correspondence

- Section 6 (`sec:comparing`, L535–567), footnote 2 (L559), and Section 6.2 (`subsec:completion`,
  L563–565, L640 fn 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped ENNReal

section LocalUtils

private instance instNonemptyBallotLocal {C : Type*} [Nonempty C] :
    Nonempty (NonemptyBallot C) :=
  ⟨bulletBallot (Classical.arbitrary C)⟩

private noncomputable def pmfOfWeights {α : Type*} [Fintype α] [Nonempty α]
    (w : α → ℝ) : PMF α :=
  let wpos : α → ℝ := fun a ↦ max 0 (w a)
  let tot : ℝ := ∑ a : α, wpos a
  if htot : tot = 0 then PMF.uniformFintype α
  else PMF.ofFintype (fun a ↦ ENNReal.ofReal (wpos a / tot)) (by
    have hnn : ∀ a : α, 0 ≤ wpos a / tot := fun a ↦
      div_nonneg (le_max_left 0 (w a)) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 (w _))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnn a), ← Finset.sum_div,
      div_self htot, ENNReal.ofReal_one])

private lemma mem_support_pmfOfWeights_of_pos {α : Type*} [Fintype α] [Nonempty α]
    {w : α → ℝ} {a : α} (ha : 0 < w a) : a ∈ (pmfOfWeights w).support := by
  unfold pmfOfWeights; dsimp only
  have ha_pos : 0 < max 0 (w a) := by simp [ha]
  have htot_pos : 0 < ∑ b : α, max 0 (w b) := lt_of_lt_of_le ha_pos
    (Finset.single_le_sum (fun b _ ↦ le_max_left 0 (w b)) (Finset.mem_univ a))
  rw [PMF.mem_support_iff]
  split_ifs with h0
  · exact absurd h0 htot_pos.ne'
  · rw [PMF.ofFintype_apply]
    exact (ENNReal.ofReal_pos.mpr (div_pos ha_pos htot_pos)).ne'

private noncomputable def mkBallotDist {C : Type*} [Fintype C] [Nonempty C]
    (p : NonemptyBallot C → ℝ) : BallotDist C := by
  classical
  exact if h : (∀ σ, 0 ≤ p σ) ∧ ∑ σ : NonemptyBallot C, p σ = 1 then
    PMF.ofFintype (fun σ ↦ ENNReal.ofReal (p σ))
      (by rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ h.1 σ), h.2, ENNReal.ofReal_one])
  else PMF.uniformFintype (NonemptyBallot C)

private lemma mkBallotDist_toReal {C : Type*} [Fintype C] [Nonempty C]
    {p : NonemptyBallot C → ℝ} (hnn : ∀ σ, 0 ≤ p σ)
    (hsum : ∑ σ : NonemptyBallot C, p σ = 1) (σ : NonemptyBallot C) :
    (mkBallotDist p σ).toReal = p σ := by
  classical
  unfold mkBallotDist
  rw [dite_eq_left_of_eq_true (eq_true ⟨hnn, hsum⟩), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (hnn σ)]

private lemma nodup_insertIdx {α : Type*} :
    ∀ {l : List α} {x : α}, l.Nodup → x ∉ l → ∀ i : ℕ, (l.insertIdx i x).Nodup
  | [], _, _, _, i => by cases i <;> simp
  | _ :: _, _, hnd, hx, 0 => by rw [List.insertIdx_zero]; exact List.nodup_cons.mpr ⟨hx, hnd⟩
  | a :: t, x, hnd, hx, i + 1 => by
    rw [List.insertIdx_succ_cons]
    have hcons := List.nodup_cons.mp hnd
    have hnot : x ∉ t ∧ x ≠ a := by simpa [List.mem_cons, not_or, and_comm] using hx
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, nodup_insertIdx hcons.2 hnot.1 i⟩
    by_cases hi : i ≤ t.length
    · rw [List.mem_insertIdx hi] at hm
      rcases hm with rfl | hm' <;> [exact hnot.2 rfl; exact hcons.1 hm']
    · rw [List.insertIdx_of_length_lt (Nat.lt_of_not_ge hi)] at hm
      exact hcons.1 hm

private lemma card_filter_cons_eq_local {α : Type*} (p : α → Prop) [DecidablePred p]
    (a : α) (Q : Multiset α) :
    (Multiset.filter p (a ::ₘ Q)).card =
      (if p a then 1 else 0) + (Multiset.filter p Q).card := by
  rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]

end LocalUtils

section SuccessionComparison

variable {C : Type*}

/-- The Succession generative ballot distribution on `C`: `Autocomplete-SARW` applied to
`successionMatrix P` (Section 6, L539–542). -/
noncomputable def successionBallotDist [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Profile C) : BallotDist C :=
  genBallotDist .sarw (successionMatrix P)

lemma successionBallotDist_def [Fintype C] [DecidableEq C] [Nonempty C] (P : Profile C) :
    successionBallotDist P = genBallotDist .sarw (successionMatrix P) := by
  unfold successionBallotDist; rfl

/-- When `P ≠ 0` and every candidate is mentioned, `(successionBallotDist P σ).toReal` equals
`sarwBallotProb (successionMatrix P) σ`. -/
lemma successionBallotDist_toReal [Fintype C] [DecidableEq C] [Nonempty C] {P : Profile C}
    (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) (σ : NonemptyBallot C) :
    (successionBallotDist P σ).toReal = sarwBallotProb (successionMatrix P) σ := by
  rw [successionBallotDist_def]
  have hstoch := isStochasticMatrix_successionMatrix hP hment
  have hstar : successionMatrix P none none = 0 := by
    rw [successionMatrix_none, pairFreq_def, pairCount_def]
    have hzero : P.filter (fun τ ↦ HasAdj τ none none) = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun τ hτ ↦
        not_hasAdj_none_none τ (Multiset.mem_filter.mp hτ).2
    simp [hzero]
  exact genBallotDist_sarw_toReal hstoch hstar σ

/-- Completion-mode succession matrix obtained by zeroing the `⋆` column of `M` (`tunedMatrix M 0`,
Section 6, L563–564). -/
noncomputable def sarwCompletionMatrix (M : Matrix (Option C) (Option C) ℝ) :
    Matrix (Option C) (Option C) ℝ :=
  tunedMatrix M 0

lemma sarwCompletionMatrix_def (M : Matrix (Option C) (Option C) ℝ) :
    sarwCompletionMatrix M = tunedMatrix M 0 := by
  unfold sarwCompletionMatrix; rfl

@[simp]
lemma sarwCompletionMatrix_none (M : Matrix (Option C) (Option C) ℝ) (y : Option C) :
    sarwCompletionMatrix M none y = M none y := by
  rw [sarwCompletionMatrix_def, tunedMatrix_none]

@[simp]
lemma sarwCompletionMatrix_some_none (M : Matrix (Option C) (Option C) ℝ) (i : C) :
    sarwCompletionMatrix M (some i) none = 0 := by
  rw [sarwCompletionMatrix_def, tunedMatrix_some_none, tunedStoppingWeight_zero]

@[simp]
lemma sarwCompletionMatrix_some_some (M : Matrix (Option C) (Option C) ℝ) (i j : C) :
    sarwCompletionMatrix M (some i) (some j) = candTransProb M i j := by
  rw [sarwCompletionMatrix_def, tunedMatrix_some_some, tunedStoppingWeight_zero, sub_zero, mul_one,
    candTransProb_def]

theorem isStochasticMatrix_sarwCompletionMatrix [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) :
    ProbabilityTheory.IsStochasticMatrix (sarwCompletionMatrix M) := by
  rw [sarwCompletionMatrix_def]; exact isStochasticMatrix_tunedMatrix hstoch hT1 le_rfl

/-- Completion-mode Succession ballot distribution (`sarw` on `sarwCompletionMatrix M`). -/
noncomputable def sarwCompletionDist [Fintype C] [DecidableEq C] [Nonempty C]
    (M : Matrix (Option C) (Option C) ℝ) : BallotDist C :=
  genBallotDist .sarw (sarwCompletionMatrix M)

lemma sarwCompletionDist_def [Fintype C] [DecidableEq C] [Nonempty C]
    (M : Matrix (Option C) (Option C) ℝ) :
    sarwCompletionDist M = genBallotDist .sarw (sarwCompletionMatrix M) := by
  unfold sarwCompletionDist; rfl

lemma sarwCompletionDist_toReal [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) (hstar : M none none = 0) (σ : NonemptyBallot C) :
    (sarwCompletionDist M σ).toReal = sarwBallotProb (sarwCompletionMatrix M) σ := by
  rw [sarwCompletionDist_def]
  exact genBallotDist_sarw_toReal (isStochasticMatrix_sarwCompletionMatrix hstoch hT1)
    (by simpa [sarwCompletionMatrix_none] using hstar) σ

/-- Stopping at `(some i, V)` under `sarwCompletionMatrix M` has zero probability whenever there is
positive candidate transition mass out of `V`. -/
lemma sarwAux_completion_nil_eq_zero [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} {V : Finset C} {i : C}
    (hpos : 0 < ∑ c ∈ Finset.univ \ V, candTransProb M i c) :
    sarwAux (sarwCompletionMatrix M) (some i) V [] = 0 := by
  rw [sarwAux_nil]
  have hm_eq : sarwAvailMass (sarwCompletionMatrix M) (some i) V =
      ∑ c ∈ Finset.univ \ V, candTransProb M i c := by
    simp [sarwAvailMass_def]
  rw [hm_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), sarwCompletionMatrix_some_none,
    zero_div]

private lemma candTransProb_pos_of_stoch {C : Type*} [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    {i j : C} (hij : 0 < M (some i) (some j)) :
    M (some i) none < 1 ∧ 0 < candTransProb M i j := by
  have hrow := hstoch.2 (some i); rw [Fintype.sum_option] at hrow
  have hj_le : M (some i) (some j) ≤ ∑ c : C, M (some i) (some c) :=
    Finset.single_le_sum (fun c _ ↦ hstoch.1 (some i) (some c)) (Finset.mem_univ j)
  have hT1 : M (some i) none < 1 := by linarith
  rw [candTransProb_def]
  exact ⟨hT1, div_pos hij (sub_pos.mpr hT1)⟩

private lemma sarwAux_completion_incomplete_eq_zero [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hreach : ∀ V : Finset C, V ≠ Finset.univ → ∀ i ∈ V, ∃ j ∉ V, 0 < M (some i) (some j)) :
    ∀ (l : List C) (V : Finset C) (i : C), i ∈ V → V.card + l.length < Fintype.card C →
      sarwAux (sarwCompletionMatrix M) (some i) V l = 0
  | [], V, i, hi, hlt => by
    have hne : V ≠ Finset.univ := fun heq ↦ by rw [heq, Finset.card_univ] at hlt; simp at hlt
    obtain ⟨j, hjV, hij⟩ := hreach V hne i hi
    obtain ⟨hT1i, hctp_pos⟩ := candTransProb_pos_of_stoch hstoch hij
    have hnonneg : ∀ c : C, 0 ≤ candTransProb M i c := fun c ↦ by
      rw [candTransProb_def]
      exact div_nonneg (hstoch.1 (some i) (some c)) (sub_pos.mpr hT1i).le
    exact sarwAux_completion_nil_eq_zero (lt_of_lt_of_le hctp_pos
      (Finset.single_le_sum (fun c _ ↦ hnonneg c) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjV⟩)))
  | y :: ys, V, i, _, hlt => by
    rw [sarwAux_cons]
    split_ifs with hy
    · rfl
    · have hcard_ins : (insert y V).card + ys.length < Fintype.card C := by
        rw [Finset.card_insert_of_notMem hy]; simp only [List.length_cons] at hlt; omega
      rw [sarwAux_completion_incomplete_eq_zero hstoch hreach ys (insert y V) y
        (Finset.mem_insert_self y V) hcard_ins, mul_zero]

/-- In completion mode (`sarwCompletionMatrix M`), every incomplete ballot gets `sarwBallotProb`
equal to `0` under positive reachability out of every proper visited set `V`. -/
theorem sarwCompletion_ballotProb_eq_zero_of_incomplete [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hreach : ∀ V : Finset C, V ≠ Finset.univ → ∀ i ∈ V, ∃ j ∉ V, 0 < M (some i) (some j))
    {σ : NonemptyBallot C} (hinc : σ.1.length < Fintype.card C) :
    sarwBallotProb (sarwCompletionMatrix M) σ = 0 := by
  rw [sarwBallotProb_def]
  obtain ⟨y₀, ys, hσ⟩ := List.exists_cons_of_ne_nil σ.2.2
  rw [hσ, sarwAux_cons]; simp only [Finset.notMem_empty, ↓reduceIte]
  have hcard : ({y₀} : Finset C).card + ys.length < Fintype.card C := by
    rw [Finset.card_singleton]
    have hlen : (y₀ :: ys).length = σ.1.length := by rw [hσ]
    simp only [List.length_cons] at hlen; omega
  rw [insert_empty_eq, sarwAux_completion_incomplete_eq_zero hstoch hreach ys {y₀} y₀
    (Finset.mem_singleton_self y₀) hcard, mul_zero]

/-- Under a row-stochastic matrix `M` with `M none none = 0` and positive unvisited reachability,
`sarwCompletionDist M` assigns `0` probability to every incomplete ballot. -/
theorem sarwCompletion_complete [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0)
    (hreach : ∀ V : Finset C, V ≠ Finset.univ → ∀ i ∈ V, ∃ j ∉ V, 0 < M (some i) (some j))
    {σ : NonemptyBallot C} (hinc : ¬ IsCompleteBallot σ) :
    sarwCompletionDist M σ = 0 := by
  rw [isCompleteBallot_iff] at hinc
  have hlt : σ.1.length < Fintype.card C := lt_of_le_of_ne σ.2.1.length_le_card hinc
  have htwo_cand : 1 < Fintype.card C := lt_of_le_of_lt (List.length_pos_iff.mpr σ.2.2) hlt
  have hT1 : ∀ i : C, M (some i) none < 1 := fun i ↦ by
    have hne : ({i} : Finset C) ≠ Finset.univ := fun heq ↦ by
      have hc := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_univ] at hc; omega
    obtain ⟨j, _, hij⟩ := hreach {i} hne i (Finset.mem_singleton_self i)
    exact (candTransProb_pos_of_stoch hstoch hij).1
  have hreal : (sarwCompletionDist M σ).toReal = 0 := by
    rw [sarwCompletionDist_toReal hstoch hT1 hstar σ]
    exact sarwCompletion_ballotProb_eq_zero_of_incomplete hstoch hreach hlt
  exact (ENNReal.toReal_eq_zero_iff (sarwCompletionDist M σ)).mp hreal |>.resolve_right
    (PMF.apply_ne_top _ _)

/-- Positive probability under `sarwCompletionDist M` implies `IsCompleteBallot σ`. -/
theorem isCompleteBallot_of_pos_sarwCompletionDist [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0)
    (hreach : ∀ V : Finset C, V ≠ Finset.univ → ∀ i ∈ V, ∃ j ∉ V, 0 < M (some i) (some j))
    {σ : NonemptyBallot C} (hpos : 0 < sarwCompletionDist M σ) :
    IsCompleteBallot σ := by
  by_contra hinc
  rw [sarwCompletion_complete hstoch hstar hreach hinc] at hpos
  exact lt_irrefl 0 hpos

end SuccessionComparison

section PositionModel

variable {C : Type*}

/-- Empirical frequency `f_{rj}` with which candidate `j` appears at 0-indexed rank `r`
(Section 6, L545). -/
noncomputable def posCandFreq [DecidableEq C] (P : Profile C) (r : ℕ) (j : C) : ℝ :=
  ((P.filter (fun σ ↦ σ.1[r]? = some j)).card : ℝ) / (Multiset.card P : ℝ)

lemma posCandFreq_def [DecidableEq C] (P : Profile C) (r : ℕ) (j : C) :
    posCandFreq P r j =
      ((P.filter (fun σ ↦ σ.1[r]? = some j)).card : ℝ) / (Multiset.card P : ℝ) := by
  unfold posCandFreq; rfl

/-- Empirical stop frequency `f_{r,⋆}` before 0-indexed slot `r`, representing the probability a
ballot in `P` ends at length `r` (Section 6, L546). -/
noncomputable def posStopFreq (P : Profile C) (r : ℕ) : ℝ :=
  ((P.filter (fun σ ↦ σ.1.length = r)).card : ℝ) / (Multiset.card P : ℝ)

lemma posStopFreq_def (P : Profile C) (r : ℕ) :
    posStopFreq P r = ((P.filter (fun σ ↦ σ.1.length = r)).card : ℝ) / (Multiset.card P : ℝ) := by
  unfold posStopFreq; rfl

lemma posCandFreq_nonneg [DecidableEq C] (P : Profile C) (r : ℕ) (j : C) :
    0 ≤ posCandFreq P r j := by
  rw [posCandFreq_def]; positivity

lemma posStopFreq_nonneg (P : Profile C) (r : ℕ) : 0 ≤ posStopFreq P r := by
  rw [posStopFreq_def]; positivity

/-- Because every ballot in `P` is nonempty, the stop frequency before rank `0` is `0`. -/
theorem posStopFreq_zero (P : Profile C) : posStopFreq P 0 = 0 := by
  rw [posStopFreq_def]
  have hzero : P.filter (fun σ : NonemptyBallot C ↦ σ.1.length = 0) = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr fun σ hσ ↦
      (List.length_pos_iff.mpr σ.2.2).ne' (Multiset.mem_filter.mp hσ).2
  rw [hzero, Multiset.card_zero, Nat.cast_zero, zero_div]

private lemma sum_posCount_eq_filter_le [Fintype C] [DecidableEq C] (P : Profile C) (r : ℕ) :
    (P.filter (fun σ ↦ σ.1.length = r)).card +
        ∑ j : C, (P.filter (fun σ ↦ σ.1[r]? = some j)).card =
      (P.filter (fun σ ↦ r ≤ σ.1.length)).card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons σ Q ih =>
    simp only [card_filter_cons_eq_local, Finset.sum_add_distrib] at ih ⊢
    have hstep : (if σ.1.length = r then 1 else 0) +
        ∑ j : C, (if σ.1[r]? = some j then 1 else 0) = if r ≤ σ.1.length then 1 else 0 := by
      rcases lt_trichotomy σ.1.length r with hlt | heq | hgt
      · simp [hlt.ne, List.getElem?_eq_none hlt.le, not_le.mpr hlt]
      · simp [heq]
      · have hget : σ.1[r]? = some (σ.1[r]'hgt) := List.getElem?_eq_getElem hgt
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'),
          ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h), zero_add, hget,
          Finset.sum_eq_single (σ.1[r]'hgt)]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    omega

/-- For any rank `r`, `posStopFreq P r + ∑ j, posCandFreq P r j` equals the fraction of ballots
in `P` of length at least `r`. -/
theorem posStopFreq_add_sum_posCandFreq [Fintype C] [DecidableEq C] (P : Profile C) (r : ℕ) :
    posStopFreq P r + ∑ j : C, posCandFreq P r j =
      ((P.filter (fun σ ↦ r ≤ σ.1.length)).card : ℝ) / (Multiset.card P : ℝ) := by
  simp only [posStopFreq_def, posCandFreq_def, ← Finset.sum_div, ← add_div]
  rw [← Nat.cast_sum, ← Nat.cast_add, sum_posCount_eq_filter_le]

/-- For any nonempty profile `P`, first-position candidate frequencies sum to `1`. -/
theorem sum_posCandFreq_zero [Fintype C] [DecidableEq C] {P : Profile C} (hP : P ≠ 0) :
    ∑ j : C, posCandFreq P 0 j = 1 := by
  have h := posStopFreq_add_sum_posCandFreq P 0
  rw [posStopFreq_zero, zero_add] at h
  have hfilt : P.filter (fun σ : NonemptyBallot C ↦ 0 ≤ σ.1.length) = P :=
    Multiset.filter_eq_self.mpr fun σ _ ↦ Nat.zero_le _
  rw [h, hfilt]
  exact div_self (Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hP).ne')

/-- Total available positional weight at rank `r` over `{⋆} ∪ (C \ V)` (Section 6, L548). -/
noncomputable def posAvailMass [Fintype C] [DecidableEq C] (P : Profile C) (r : ℕ)
    (V : Finset C) : ℝ :=
  posStopFreq P r + ∑ j ∈ Finset.univ \ V, posCandFreq P r j

lemma posAvailMass_def [Fintype C] [DecidableEq C] (P : Profile C) (r : ℕ) (V : Finset C) :
    posAvailMass P r V = posStopFreq P r + ∑ j ∈ Finset.univ \ V, posCandFreq P r j := by
  unfold posAvailMass; rfl

/-- Sequential rank-by-rank probability of suffix `l` starting at rank `r` with visited set `V`
under the Position model (Section 6, L548–549). -/
noncomputable def posAux [Fintype C] [DecidableEq C] (P : Profile C) (r : ℕ) (V : Finset C) :
    List C → ℝ
  | [] => if posAvailMass P r V = 0 then 1 else posStopFreq P r / posAvailMass P r V
  | y :: ys =>
    if y ∈ V then 0
    else (posCandFreq P r y / posAvailMass P r V) * posAux P (r + 1) (insert y V) ys

@[simp]
lemma posAux_nil [Fintype C] [DecidableEq C] (P : Profile C) (r : ℕ) (V : Finset C) :
    posAux P r V [] =
      if posAvailMass P r V = 0 then 1 else posStopFreq P r / posAvailMass P r V := by
  unfold posAux; rfl

@[simp]
lemma posAux_cons [Fintype C] [DecidableEq C] (P : Profile C) (r : ℕ) (V : Finset C)
    (y : C) (ys : List C) :
    posAux P r V (y :: ys) =
      if y ∈ V then 0
      else (posCandFreq P r y / posAvailMass P r V) * posAux P (r + 1) (insert y V) ys := by
  rw [posAux]

/-- Ballot generation probability `posBallotProb P σ` under the Position model. -/
noncomputable def posBallotProb [Fintype C] [DecidableEq C] (P : Profile C)
    (σ : NonemptyBallot C) : ℝ :=
  posAux P 0 ∅ σ.1

lemma posBallotProb_def [Fintype C] [DecidableEq C] (P : Profile C) (σ : NonemptyBallot C) :
    posBallotProb P σ = posAux P 0 ∅ σ.1 := by
  unfold posBallotProb; rfl

/-- Completion-mode positional probability along suffix `l` using rank weights `w : ℕ → C → ℝ`,
suppressing `⋆` and halting only when no positive unranked weight remains (Section 6, L563–564,
L640 fn 4). -/
noncomputable def posCompletionAux [Fintype C] [DecidableEq C] (w : ℕ → C → ℝ)
    (r : ℕ) (V : Finset C) : List C → ℝ
  | [] => if ∑ j ∈ Finset.univ \ V, w r j = 0 then 1 else 0
  | y :: ys =>
    let avail := ∑ j ∈ Finset.univ \ V, w r j
    if y ∈ V then 0 else (w r y / avail) * posCompletionAux w (r + 1) (insert y V) ys

@[simp]
lemma posCompletionAux_nil [Fintype C] [DecidableEq C] (w : ℕ → C → ℝ) (r : ℕ) (V : Finset C) :
    posCompletionAux w r V [] = if ∑ j ∈ Finset.univ \ V, w r j = 0 then 1 else 0 := by
  unfold posCompletionAux; rfl

@[simp]
lemma posCompletionAux_cons [Fintype C] [DecidableEq C] (w : ℕ → C → ℝ) (r : ℕ) (V : Finset C)
    (y : C) (ys : List C) :
    posCompletionAux w r V (y :: ys) =
      if y ∈ V then 0
      else (w r y / ∑ j ∈ Finset.univ \ V, w r j) * posCompletionAux w (r + 1) (insert y V) ys := by
  rw [posCompletionAux]

private noncomputable def seqPosAux [Fintype C] [DecidableEq C]
    (stopWt : ℕ → ℝ) (candWt : ℕ → C → ℝ) (r : ℕ) (V : Finset C) : List C → ℝ
  | [] =>
    let avail := stopWt r + ∑ j ∈ Finset.univ \ V, candWt r j
    if avail = 0 then 1 else stopWt r / avail
  | y :: ys =>
    let avail := stopWt r + ∑ j ∈ Finset.univ \ V, candWt r j
    if y ∈ V then 0
    else (candWt r y / avail) * seqPosAux stopWt candWt (r + 1) (insert y V) ys

private lemma posAux_eq_seqPosAux [Fintype C] [DecidableEq C] (P : Profile C) :
    ∀ (l : List C) (r : ℕ) (V : Finset C),
      posAux P r V l = seqPosAux (posStopFreq P) (posCandFreq P) r V l
  | [], r, V => by simp [posAux_nil, seqPosAux, posAvailMass_def]
  | y :: ys, r, V => by
    simp only [posAux_cons, seqPosAux, posAvailMass_def]
    split_ifs <;> [rfl; rw [posAux_eq_seqPosAux P ys (r + 1) (insert y V)]]

private lemma posCompletionAux_eq_seqPosAux [Fintype C] [DecidableEq C] (w : ℕ → C → ℝ) :
    ∀ (l : List C) (r : ℕ) (V : Finset C),
      posCompletionAux w r V l = seqPosAux (fun _ ↦ 0) w r V l
  | [], r, V => by simp [posCompletionAux_nil, seqPosAux]
  | y :: ys, r, V => by
    simp only [posCompletionAux_cons, seqPosAux, zero_add]
    split_ifs <;> [rfl; rw [posCompletionAux_eq_seqPosAux w ys (r + 1) (insert y V)]]

private lemma seqPosAux_nonneg [Fintype C] [DecidableEq C] {stopWt : ℕ → ℝ}
    {candWt : ℕ → C → ℝ} (hstop : ∀ r, 0 ≤ stopWt r) (hcand : ∀ r j, 0 ≤ candWt r j) :
    ∀ (l : List C) (r : ℕ) (V : Finset C), 0 ≤ seqPosAux stopWt candWt r V l
  | [], r, V => by
    simp only [seqPosAux]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (hstop r)
        (add_nonneg (hstop r) (Finset.sum_nonneg fun j _ ↦ hcand r j))
  | y :: ys, r, V => by
    simp only [seqPosAux]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (hcand r y)
        (add_nonneg (hstop r) (Finset.sum_nonneg fun j _ ↦ hcand r j)))
        (seqPosAux_nonneg hstop hcand ys (r + 1) (insert y V))

private lemma sum_ballot_cons_bij [Fintype C] [DecidableEq C] (V : Finset C) (F : List C → ℝ) :
    ∑ p ∈ ((Finset.univ \ V) ×ˢ (Finset.univ : Finset (Ballot C))).filter
        (fun p : C × Ballot C ↦ ∀ c ∈ p.2.1, c ∉ insert p.1 V), F (p.1 :: p.2.1) =
      ∑ b ∈ (Finset.univ.erase (⟨[], List.nodup_nil⟩ : Ballot C)).filter
        (fun b : Ballot C ↦ ∀ c ∈ b.1, c ∉ V), F b.1 := by
  refine Finset.sum_bij (fun p hp ↦ (⟨p.1 :: p.2.1, List.nodup_cons.mpr
    ⟨fun hm ↦ (Finset.mem_filter.mp hp).2 p.1 hm (Finset.mem_insert_self ..), p.2.2⟩⟩ : Ballot C))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨hp_mem, hp_cond⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ List.cons_ne_nil p.1 p.2.1 (congrArg Subtype.val h), Finset.mem_univ _⟩, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp_mem).1).2
    · exact fun hcV ↦ hp_cond c hc' (Finset.mem_insert_of_mem hcV)
  · intro p₁ _ p₂ _ heq
    have hl : p₁.1 :: p₁.2.1 = p₂.1 :: p₂.2.1 := congrArg Subtype.val heq
    simp only [List.cons.injEq] at hl
    exact Prod.ext hl.1 (Subtype.ext hl.2)
  · intro b hb
    obtain ⟨hb_erase, hb_cond⟩ := Finset.mem_filter.mp hb
    obtain ⟨y, ys, hy_eq⟩ := List.exists_cons_of_ne_nil
      (fun h ↦ (Finset.mem_erase.mp hb_erase).1 (Subtype.ext h))
    have hnd : (y :: ys).Nodup := hy_eq ▸ b.2
    refine ⟨(y, ⟨ys, (List.nodup_cons.mp hnd).2⟩), ?_, Subtype.ext hy_eq.symm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ y, hb_cond y (by rw [hy_eq]; simp)⟩, Finset.mem_univ _⟩, ?_⟩
    intro c hc
    exact Finset.mem_insert.not.mpr (not_or.mpr
      ⟨fun heq ↦ (List.nodup_cons.mp hnd).1 (by dsimp at heq; exact heq ▸ hc),
        hb_cond c (by rw [hy_eq]; exact List.mem_cons_of_mem y hc)⟩)

private lemma sum_seqPosAux_eq_one [Fintype C] [DecidableEq C] {stopWt : ℕ → ℝ}
    {candWt : ℕ → C → ℝ} (hstop : ∀ r, 0 ≤ stopWt r) (hcand : ∀ r j, 0 ≤ candWt r j) (n : ℕ) :
    ∀ (r : ℕ) (V : Finset C), (Finset.univ \ V).card = n →
      ∑ b : Ballot C, (if ∀ c ∈ b.1, c ∉ V then seqPosAux stopWt candWt r V b.1 else 0) = 1 := by
  induction n with
  | zero =>
    intro r V hcard
    have hemp : Finset.univ \ V = ∅ := Finset.card_eq_zero.mp hcard
    have hV : ∀ c : C, c ∈ V := fun c ↦ by
      by_contra hc
      exact Finset.notMem_empty c (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    rw [Finset.sum_eq_single b0]
    · simp only [b0, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte, seqPosAux,
        hemp, Finset.sum_empty, add_zero]
      split_ifs with h0 <;> [rfl; exact div_self h0]
    · intro b _ hbne
      obtain ⟨y, _, hy_eq⟩ := List.exists_cons_of_ne_nil (fun h ↦ hbne (Subtype.ext h))
      simp [show ¬ ∀ c ∈ b.1, c ∉ V from fun h ↦ h y (by rw [hy_eq]; simp) (hV y)]
    · intro hmem; exact absurd (Finset.mem_univ b0) hmem
  | succ n ih =>
    intro r V hcard
    let avail := stopWt r + ∑ j ∈ Finset.univ \ V, candWt r j
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0),
      show (if ∀ c ∈ b0.1, c ∉ V then seqPosAux stopWt candWt r V b0.1 else 0) =
        if avail = 0 then 1 else stopWt r / avail by simp [b0, seqPosAux, avail]]
    let F : List C → ℝ := fun l ↦ match l with
      | [] => 0
      | y :: ys => (candWt r y / avail) * seqPosAux stopWt candWt (r + 1) (insert y V) ys
    have hbij := sum_ballot_cons_bij V F
    dsimp only [F] at hbij
    have hrhs : ∑ b ∈ (Finset.univ.erase b0).filter (fun b : Ballot C ↦ ∀ c ∈ b.1, c ∉ V), F b.1 =
        ∑ b ∈ Finset.univ.erase b0,
          if ∀ c ∈ b.1, c ∉ V then seqPosAux stopWt candWt r V b.1 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      obtain ⟨hb_erase, hb_cond⟩ := Finset.mem_filter.mp hb
      obtain ⟨y, ys, hy_eq⟩ := List.exists_cons_of_ne_nil
        (fun h ↦ (Finset.mem_erase.mp hb_erase).1 (Subtype.ext h))
      have hyV : y ∉ V := hb_cond y (by rw [hy_eq]; simp)
      simp [F, hy_eq, seqPosAux, avail, hyV]
    dsimp only [F] at hrhs
    have hsum_t : (∑ p ∈ ((Finset.univ \ V) ×ˢ (Finset.univ : Finset (Ballot C))).filter
          (fun p : C × Ballot C ↦ ∀ c ∈ p.2.1, c ∉ insert p.1 V),
          (candWt r p.1 / avail) * seqPosAux stopWt candWt (r + 1) (insert p.1 V) p.2.1) =
        ∑ y ∈ Finset.univ \ V, (candWt r y / avail) *
          ∑ b' : Ballot C, if ∀ c ∈ b'.1, c ∉ insert y V then
            seqPosAux stopWt candWt (r + 1) (insert y V) b'.1 else 0 := by
      simp only [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      split_ifs <;> ring
    have hinner : ∀ y ∈ Finset.univ \ V,
        (candWt r y / avail) *
          (∑ b' : Ballot C, if ∀ c ∈ b'.1, c ∉ insert y V then
            seqPosAux stopWt candWt (r + 1) (insert y V) b'.1 else 0) =
          candWt r y / avail := fun y hy ↦ by
      have hsub : Finset.univ \ insert y V = (Finset.univ \ V).erase y := by
        ext z; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      rw [ih (r + 1) (insert y V)
        (by rw [hsub, Finset.card_erase_of_mem hy, hcard, Nat.add_sub_cancel]), mul_one]
    rw [← hrhs, ← hbij, hsum_t, Finset.sum_congr rfl hinner, ← Finset.sum_div]
    split_ifs with h0
    · have hsz : ∑ y ∈ Finset.univ \ V, candWt r y = 0 := by
        have h1 := hstop r
        have h2 : 0 ≤ ∑ y ∈ Finset.univ \ V, candWt r y :=
          Finset.sum_nonneg fun y _ ↦ hcand r y
        dsimp only [avail] at h0; linarith
      simp [hsz]
    · rw [← add_div]; exact div_self h0

private lemma sum_seqPosBallot_eq_one [Fintype C] [DecidableEq C] {stopWt : ℕ → ℝ}
    {candWt : ℕ → C → ℝ} (hstop : ∀ r, 0 ≤ stopWt r) (hcand : ∀ r j, 0 ≤ candWt r j)
    (hstop0 : stopWt 0 = 0) (hcand0 : ∑ j : C, candWt 0 j ≠ 0) :
    ∑ σ : NonemptyBallot C, seqPosAux stopWt candWt 0 ∅ σ.1 = 1 := by
  have hall := sum_seqPosAux_eq_one hstop hcand (Finset.univ \ (∅ : Finset C)).card 0 ∅ rfl
  let b0 : Ballot C := ⟨[], List.nodup_nil⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)] at hall
  have hzero : (if ∀ c ∈ b0.1, c ∉ (∅ : Finset C) then seqPosAux stopWt candWt 0 ∅ b0.1 else 0) =
      0 := by
    simp [b0, seqPosAux, hstop0, hcand0]
  rw [hzero, zero_add] at hall
  have hsum_eq : ∑ σ : NonemptyBallot C, seqPosAux stopWt candWt 0 ∅ σ.1 =
      ∑ b ∈ Finset.univ.erase b0,
        if ∀ c ∈ b.1, c ∉ (∅ : Finset C) then seqPosAux stopWt candWt 0 ∅ b.1 else 0 := by
    refine Finset.sum_bij (fun σ _ ↦ (⟨σ.1, σ.2.1⟩ : Ballot C))
      (fun σ _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ σ.2.2 (congrArg (Subtype.val : Ballot C → List C) h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Ballot C → List C) h))
      (fun b hb ↦ ⟨⟨b.1, b.2, fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h)⟩,
        Finset.mem_univ _, rfl⟩)
      (fun σ _ ↦ by simp)
  rw [hsum_eq, hall]

lemma posBallotProb_nonneg [Fintype C] [DecidableEq C] (P : Profile C) (σ : NonemptyBallot C) :
    0 ≤ posBallotProb P σ := by
  rw [posBallotProb_def, posAux_eq_seqPosAux]
  exact seqPosAux_nonneg (posStopFreq_nonneg P) (posCandFreq_nonneg P) σ.1 0 ∅

/-- For any nonempty profile `P`, the Position-model ballot probabilities sum to `1`. -/
theorem sum_posBallotProb_eq_one [Fintype C] [DecidableEq C] {P : Profile C} (hP : P ≠ 0) :
    ∑ σ : NonemptyBallot C, posBallotProb P σ = 1 := by
  simp_rw [posBallotProb_def, posAux_eq_seqPosAux]
  exact sum_seqPosBallot_eq_one (posStopFreq_nonneg P) (posCandFreq_nonneg P)
    (posStopFreq_zero P) (by rw [sum_posCandFreq_zero hP]; exact one_ne_zero)

/-- The Position-model ballot distribution `posBallotDist P : BallotDist C`. -/
noncomputable def posBallotDist [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Profile C) : BallotDist C :=
  mkBallotDist (posBallotProb P)

lemma posBallotDist_toReal [Fintype C] [DecidableEq C] [Nonempty C] {P : Profile C} (hP : P ≠ 0)
    (σ : NonemptyBallot C) : (posBallotDist P σ).toReal = posBallotProb P σ := by
  unfold posBallotDist
  exact mkBallotDist_toReal (posBallotProb_nonneg P) (sum_posBallotProb_eq_one hP) σ

/-- Completion-mode Position ballot probability using raw rank frequencies `posCandFreq P`. -/
noncomputable def posCompletionBallotProb [Fintype C] [DecidableEq C] (P : Profile C)
    (σ : NonemptyBallot C) : ℝ :=
  posCompletionAux (posCandFreq P) 0 ∅ σ.1

lemma posCompletionBallotProb_def [Fintype C] [DecidableEq C] (P : Profile C)
    (σ : NonemptyBallot C) :
    posCompletionBallotProb P σ = posCompletionAux (posCandFreq P) 0 ∅ σ.1 := by
  unfold posCompletionBallotProb; rfl

/-- Capped positional candidate frequency `posCandFreq P (min r rMax) j`, reusing rank `rMax`
frequencies for all ranks `r ≥ rMax` (Section 6.2, L640 fn 4). -/
noncomputable def posCappedCandFreq [DecidableEq C] (P : Profile C) (rMax r : ℕ) (j : C) : ℝ :=
  posCandFreq P (min r rMax) j

lemma posCappedCandFreq_def [DecidableEq C] (P : Profile C) (rMax r : ℕ) (j : C) :
    posCappedCandFreq P rMax r j = posCandFreq P (min r rMax) j := by
  unfold posCappedCandFreq; rfl

/-- Completion-mode Position ballot probability with rank cap `rMax` (reusing rank `rMax`
frequencies at deeper ranks, as in L640 fn 4 with `rMax = 3` in 0-indexed ranks). -/
noncomputable def posCappedCompletionBallotProb [Fintype C] [DecidableEq C] (P : Profile C)
    (rMax : ℕ) (σ : NonemptyBallot C) : ℝ :=
  posCompletionAux (posCappedCandFreq P rMax) 0 ∅ σ.1

lemma posCappedCompletionBallotProb_def [Fintype C] [DecidableEq C] (P : Profile C)
    (rMax : ℕ) (σ : NonemptyBallot C) :
    posCappedCompletionBallotProb P rMax σ =
      posCompletionAux (posCappedCandFreq P rMax) 0 ∅ σ.1 := by
  unfold posCappedCompletionBallotProb; rfl

theorem sum_posCompletionBallotProb_eq_one [Fintype C] [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) : ∑ σ : NonemptyBallot C, posCompletionBallotProb P σ = 1 := by
  simp_rw [posCompletionBallotProb_def, posCompletionAux_eq_seqPosAux]
  exact sum_seqPosBallot_eq_one (fun _ ↦ le_rfl) (posCandFreq_nonneg P) rfl
    (by rw [sum_posCandFreq_zero hP]; exact one_ne_zero)

theorem sum_posCappedCompletionBallotProb_eq_one [Fintype C] [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) (rMax : ℕ) :
    ∑ σ : NonemptyBallot C, posCappedCompletionBallotProb P rMax σ = 1 := by
  simp_rw [posCappedCompletionBallotProb_def, posCompletionAux_eq_seqPosAux]
  refine sum_seqPosBallot_eq_one (fun _ ↦ le_rfl)
    (fun r j ↦ posCandFreq_nonneg P (min r rMax) j) rfl ?_
  simp only [posCappedCandFreq_def, Nat.zero_min]
  rw [sum_posCandFreq_zero hP]; exact one_ne_zero

/-- Completion-mode Position ballot distribution using `posCandFreq P`. -/
noncomputable def posCompletionDist [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Profile C) : BallotDist C :=
  mkBallotDist (posCompletionBallotProb P)

lemma posCompletionDist_toReal [Fintype C] [DecidableEq C] [Nonempty C] {P : Profile C}
    (hP : P ≠ 0) (σ : NonemptyBallot C) :
    (posCompletionDist P σ).toReal = posCompletionBallotProb P σ := by
  unfold posCompletionDist
  refine mkBallotDist_toReal (fun τ ↦ ?_) (sum_posCompletionBallotProb_eq_one hP) σ
  rw [posCompletionBallotProb_def, posCompletionAux_eq_seqPosAux]
  exact seqPosAux_nonneg (fun _ ↦ le_rfl) (posCandFreq_nonneg P) τ.1 0 ∅

/-- Completion-mode Position ballot distribution with rank cap `rMax` (L640 fn 4). -/
noncomputable def posCappedCompletionDist [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Profile C) (rMax : ℕ) : BallotDist C :=
  mkBallotDist (posCappedCompletionBallotProb P rMax)

lemma posCappedCompletionDist_toReal [Fintype C] [DecidableEq C] [Nonempty C] {P : Profile C}
    (hP : P ≠ 0) (rMax : ℕ) (σ : NonemptyBallot C) :
    (posCappedCompletionDist P rMax σ).toReal = posCappedCompletionBallotProb P rMax σ := by
  unfold posCappedCompletionDist
  refine mkBallotDist_toReal (fun τ ↦ ?_) (sum_posCappedCompletionBallotProb_eq_one hP rMax) σ
  rw [posCappedCompletionBallotProb_def, posCompletionAux_eq_seqPosAux]
  exact seqPosAux_nonneg (fun _ ↦ le_rfl)
    (fun r j ↦ posCandFreq_nonneg P (min r rMax) j) τ.1 0 ∅

/-- If all ballots in `P` have length at most `K`, then `posCandFreq P r j = 0` for all `r ≥ K`,
explaining why rank-capped fallback is required in L640 fn 4 when training on short ballots. -/
theorem posCandFreq_eq_zero_of_length_le [DecidableEq C] {P : Profile C} {K : ℕ}
    (hlen : ∀ σ ∈ P, σ.1.length ≤ K) {r : ℕ} (hr : K ≤ r) (j : C) :
    posCandFreq P r j = 0 := by
  rw [posCandFreq_def]
  have hzero : P.filter (fun σ : NonemptyBallot C ↦ σ.1[r]? = some j) = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr fun σ hσ ↦ by
      have hm := Multiset.mem_filter.mp hσ
      have hle : σ.1.length ≤ r := le_trans (hlen σ hm.1) hr
      have hget := hm.2
      rw [List.getElem?_eq_none hle] at hget
      simp at hget
  simp [hzero]

private lemma posCompletionAux_incomplete_eq_zero [Fintype C] [DecidableEq C]
    {w : ℕ → C → ℝ} (hw : ∀ r j, 0 ≤ w r j)
    (hreach : ∀ V : Finset C, V ≠ Finset.univ → ∃ j ∉ V, 0 < w V.card j) :
    ∀ (l : List C) (V : Finset C), V.card + l.length < Fintype.card C →
      posCompletionAux w V.card V l = 0
  | [], V, hlt => by
    have hne : V ≠ Finset.univ := fun heq ↦ by rw [heq, Finset.card_univ] at hlt; simp at hlt
    obtain ⟨j, hjV, hjpos⟩ := hreach V hne
    have hm_pos : 0 < ∑ c ∈ Finset.univ \ V, w V.card c := lt_of_lt_of_le hjpos
      (Finset.single_le_sum (fun c _ ↦ hw V.card c)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjV⟩))
    rw [posCompletionAux_nil, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_pos.ne')]
  | y :: ys, V, hlt => by
    rw [posCompletionAux_cons]
    split_ifs with hy
    · rfl
    · have hcard : (insert y V).card = V.card + 1 := Finset.card_insert_of_notMem hy
      have hlt' : (insert y V).card + ys.length < Fintype.card C := by
        simp only [List.length_cons] at hlt; omega
      have hih := posCompletionAux_incomplete_eq_zero hw hreach ys (insert y V) hlt'
      rw [hcard] at hih; rw [hih, mul_zero]

/-- Any nonnegative rank-weight table `w` with positive weight on some unranked candidate at
every proper `V` assigns `0` probability to every incomplete ballot. -/
theorem posCompletionAux_eq_zero_of_incomplete [Fintype C] [DecidableEq C]
    {w : ℕ → C → ℝ} (hw : ∀ r j, 0 ≤ w r j)
    (hreach : ∀ V : Finset C, V ≠ Finset.univ → ∃ j ∉ V, 0 < w V.card j)
    {σ : NonemptyBallot C} (hinc : ¬ IsCompleteBallot σ) :
    posCompletionAux w 0 ∅ σ.1 = 0 := by
  rw [isCompleteBallot_iff] at hinc
  have hlt : (∅ : Finset C).card + σ.1.length < Fintype.card C := by
    rw [Finset.card_empty, zero_add]; exact lt_of_le_of_ne σ.2.1.length_le_card hinc
  simpa using posCompletionAux_incomplete_eq_zero hw hreach σ.1 ∅ hlt

theorem posCompletion_complete [Fintype C] [DecidableEq C] [Nonempty C] {P : Profile C}
    (hP : P ≠ 0)
    (hreach : ∀ V : Finset C, V ≠ Finset.univ → ∃ j ∉ V, 0 < posCandFreq P V.card j)
    {σ : NonemptyBallot C} (hinc : ¬ IsCompleteBallot σ) :
    posCompletionDist P σ = 0 := by
  have hreal : (posCompletionDist P σ).toReal = 0 := by
    rw [posCompletionDist_toReal hP σ, posCompletionBallotProb_def]
    exact posCompletionAux_eq_zero_of_incomplete (posCandFreq_nonneg P) hreach hinc
  exact (ENNReal.toReal_eq_zero_iff (posCompletionDist P σ)).mp hreal |>.resolve_right
    (PMF.apply_ne_top _ _)

theorem posCappedCompletion_complete [Fintype C] [DecidableEq C] [Nonempty C] {P : Profile C}
    (hP : P ≠ 0) (rMax : ℕ)
    (hreach : ∀ V : Finset C, V ≠ Finset.univ → ∃ j ∉ V, 0 < posCandFreq P (min V.card rMax) j)
    {σ : NonemptyBallot C} (hinc : ¬ IsCompleteBallot σ) :
    posCappedCompletionDist P rMax σ = 0 := by
  have hreal : (posCappedCompletionDist P rMax σ).toReal = 0 := by
    rw [posCappedCompletionDist_toReal hP rMax σ, posCappedCompletionBallotProb_def]
    exact posCompletionAux_eq_zero_of_incomplete
      (fun r j ↦ posCandFreq_nonneg P (min r rMax) j) hreach hinc
  exact (ENNReal.toReal_eq_zero_iff (posCappedCompletionDist P rMax σ)).mp hreal |>.resolve_right
    (PMF.apply_ne_top _ _)

end PositionModel

section H2HModel

variable {C : Type*}

/-- Ballot `σ` strictly prefers candidate `i` over `j` (`i ≻ j`), counting a ballot ranking `i`
without `j` as a win for `i` (Section 6, L551–552). -/
def ballotPrefers [DecidableEq C] (σ : NonemptyBallot C) (i j : C) : Prop :=
  (i ∈ σ.1 ∧ j ∈ σ.1 ∧ σ.1.idxOf i < σ.1.idxOf j) ∨ (i ∈ σ.1 ∧ j ∉ σ.1)

lemma ballotPrefers_iff [DecidableEq C] (σ : NonemptyBallot C) (i j : C) :
    ballotPrefers σ i j ↔
      (i ∈ σ.1 ∧ j ∈ σ.1 ∧ σ.1.idxOf i < σ.1.idxOf j) ∨ (i ∈ σ.1 ∧ j ∉ σ.1) := by
  unfold ballotPrefers; rfl

instance instDecidableBallotPrefers [DecidableEq C] (σ : NonemptyBallot C) (i j : C) :
    Decidable (ballotPrefers σ i j) :=
  inferInstanceAs
    (Decidable ((i ∈ σ.1 ∧ j ∈ σ.1 ∧ σ.1.idxOf i < σ.1.idxOf j) ∨ (i ∈ σ.1 ∧ j ∉ σ.1)))

lemma not_ballotPrefers_self [DecidableEq C] (σ : NonemptyBallot C) (i : C) :
    ¬ ballotPrefers σ i i := by
  rw [ballotPrefers_iff]
  rintro (⟨_, _, hlt⟩ | ⟨hi, hni⟩) <;> [exact lt_irrefl _ hlt; exact hni hi]

lemma not_ballotPrefers_and_symm [DecidableEq C] (σ : NonemptyBallot C) {i j : C} :
    ¬ (ballotPrefers σ i j ∧ ballotPrefers σ j i) := by
  rw [ballotPrefers_iff, ballotPrefers_iff]
  rintro ⟨(⟨hi, _, h1⟩ | ⟨hi, hnj⟩), (⟨hj, _, h2⟩ | ⟨hj, hni⟩)⟩
  · omega
  · exact hni hi
  · exact hnj hj
  · exact hnj hj

lemma ballotPrefers_or_symm_iff [DecidableEq C] (σ : NonemptyBallot C) {i j : C} (hij : i ≠ j) :
    ballotPrefers σ i j ∨ ballotPrefers σ j i ↔ i ∈ σ.1 ∨ j ∈ σ.1 := by
  rw [ballotPrefers_iff, ballotPrefers_iff]
  constructor
  · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | (⟨hj, _⟩ | ⟨hj, _⟩)) <;>
      [exact Or.inl hi; exact Or.inl hi; exact Or.inr hj; exact Or.inr hj]
  · intro hor
    by_cases hi : i ∈ σ.1
    · by_cases hj : j ∈ σ.1
      · have hne_idx : σ.1.idxOf i ≠ σ.1.idxOf j := fun heq ↦ by
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)
          apply hij; rw [← h1, ← h2]; congr 1
        rcases lt_or_gt_of_ne hne_idx with hlt | hgt
        · exact Or.inl (Or.inl ⟨hi, hj, hlt⟩)
        · exact Or.inr (Or.inl ⟨hj, hi, hgt⟩)
      · exact Or.inl (Or.inr ⟨hi, hj⟩)
    · exact Or.inr (Or.inr ⟨hor.resolve_left hi, hi⟩)

/-- The `(m + 1) × (m + 1)` head-to-head (H2H) matrix `H(P)` on `Option C` (Section 6,
L551–553), with `h_{ij}` the share of ballots preferring `i` to `j`, `h_{j⋆} = μ_j`,
`h_{⋆j} = 1 - μ_j`, and `h_{⋆⋆} = 0`. -/
noncomputable def h2hMatrix [DecidableEq C] (P : Profile C) :
    Matrix (Option C) (Option C) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | some i, some j => ((P.filter (fun σ ↦ ballotPrefers σ i j)).card : ℝ) / (Multiset.card P : ℝ)
    | some j, none => mentionFreq P j
    | none, some j => 1 - mentionFreq P j
    | none, none => 0

@[simp]
lemma h2hMatrix_some_some [DecidableEq C] (P : Profile C) (i j : C) :
    h2hMatrix P (some i) (some j) =
      ((P.filter (fun σ ↦ ballotPrefers σ i j)).card : ℝ) / (Multiset.card P : ℝ) := by
  unfold h2hMatrix; rfl

@[simp]
lemma h2hMatrix_some_none [DecidableEq C] (P : Profile C) (j : C) :
    h2hMatrix P (some j) none = mentionFreq P j := by
  unfold h2hMatrix; rfl

@[simp]
lemma h2hMatrix_none_some [DecidableEq C] (P : Profile C) (j : C) :
    h2hMatrix P none (some j) = 1 - mentionFreq P j := by
  unfold h2hMatrix; rfl

@[simp]
lemma h2hMatrix_none_none [DecidableEq C] (P : Profile C) :
    h2hMatrix P none none = 0 := by
  unfold h2hMatrix; rfl

lemma mentionFreq_le_one [DecidableEq C] (P : Profile C) (j : C) :
    mentionFreq P j ≤ 1 := by
  rw [mentionFreq_def, mentionCount_def]
  rcases Nat.eq_zero_or_pos (Multiset.card P) with hc0 | hcpos
  · simp [hc0]
  · exact (div_le_one (Nat.cast_pos.mpr hcpos)).mpr
      (Nat.cast_le.mpr (Multiset.card_le_card (Multiset.filter_le _ P)))

lemma h2hMatrix_nonneg [DecidableEq C] (P : Profile C) (x y : Option C) :
    0 ≤ h2hMatrix P x y := by
  cases x with
  | none =>
    cases y with
    | none => simp
    | some j => rw [h2hMatrix_none_some]; exact sub_nonneg.mpr (mentionFreq_le_one P j)
  | some i =>
    cases y with
    | none => rw [h2hMatrix_some_none, mentionFreq_def]; positivity
    | some j => rw [h2hMatrix_some_some]; positivity

/-- Diagonal entries of `h2hMatrix P` vanish (`h_{xx} = 0`). -/
theorem h2hMatrix_diag [DecidableEq C] (P : Profile C) (x : Option C) :
    h2hMatrix P x x = 0 := by
  cases x with
  | none => simp
  | some i =>
    rw [h2hMatrix_some_some]
    have hzero : P.filter (fun σ ↦ ballotPrefers σ i i) = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun σ hσ ↦
        not_ballotPrefers_self σ i (Multiset.mem_filter.mp hσ).2
    simp [hzero]

private lemma card_filter_disjoint_add {α : Type*} (P : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hdisj : ∀ a, ¬ (p a ∧ q a)) :
    (P.filter p).card + (P.filter q).card = (P.filter (fun a ↦ p a ∨ q a)).card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons a Q ih =>
    simp only [card_filter_cons_eq_local]
    have h1 : (if p a then 1 else 0) + (if q a then 1 else 0) =
        if p a ∨ q a then 1 else 0 := by
      by_cases hp : p a <;> by_cases hq : q a
      · exact absurd ⟨hp, hq⟩ (hdisj a)
      · simp [hp, hq]
      · simp [hp, hq]
      · simp [hp, hq]
    omega

/-- For distinct candidates `i ≠ j`, `h_{ij} + h_{ji}` equals the share of ballots in `P` that
rank at least one of `i` or `j` (Section 6, L552). -/
theorem h2hMatrix_sum_cand [DecidableEq C] (P : Profile C) {i j : C} (hij : i ≠ j) :
    h2hMatrix P (some i) (some j) + h2hMatrix P (some j) (some i) =
      ((P.filter (fun σ ↦ i ∈ σ.1 ∨ j ∈ σ.1)).card : ℝ) / (Multiset.card P : ℝ) := by
  rw [h2hMatrix_some_some, h2hMatrix_some_some, ← add_div, ← Nat.cast_add]
  have hadd := card_filter_disjoint_add P (fun σ ↦ ballotPrefers σ i j)
    (fun σ ↦ ballotPrefers σ j i) (fun σ ↦ not_ballotPrefers_and_symm σ)
  rw [hadd, Multiset.filter_congr fun σ _ ↦ ballotPrefers_or_symm_iff σ hij]

/-- When `P ≠ 0` consists solely of complete ballots, `h_{ij} + h_{ji} = 1` for `i ≠ j`. -/
theorem h2hMatrix_sum_cand_eq_one_of_complete [Fintype C] [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) (hcomp : ∀ σ ∈ P, IsCompleteBallot σ) {i j : C} (hij : i ≠ j) :
    h2hMatrix P (some i) (some j) + h2hMatrix P (some j) (some i) = 1 := by
  rw [h2hMatrix_sum_cand P hij]
  have hfilt : P.filter (fun σ : NonemptyBallot C ↦ i ∈ σ.1 ∨ j ∈ σ.1) = P :=
    Multiset.filter_eq_self.mpr fun σ hmem ↦ by
      have hlen := (isCompleteBallot_iff σ).mp (hcomp σ hmem)
      have hcard : σ.1.toFinset.card = Fintype.card C := by
        rw [List.toFinset_card_of_nodup σ.2.1, hlen]
      have huniv : σ.1.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
      exact Or.inl (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ i))
  rw [hfilt]
  exact div_self (Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hP).ne')

/-- For every candidate `j`, `h_{j⋆} + h_{⋆j} = 1` (Section 6, L553). -/
theorem h2hMatrix_star_sum [DecidableEq C] (P : Profile C) (j : C) :
    h2hMatrix P (some j) none + h2hMatrix P none (some j) = 1 := by
  rw [h2hMatrix_some_none, h2hMatrix_none_some]; ring

/-- Insertion weight `w_t(c)` for placing candidate `c` after the first `t` entries of `above`
(Section 6, L556–559). -/
def h2hCandGapWeight (H : Matrix (Option C) (Option C) ℝ) (above : List C) (starPlaced : Bool)
    (c : C) (t : Fin (above.length + 1)) : ℝ :=
  (if h0 : t.1 = 0 then 1 else H (some (above[t.1 - 1]'(by omega))) (some c)) *
  (if hlen : t.1 < above.length then H (some c) (some (above[t.1]'hlen))
   else if starPlaced then H (some c) none else 1)

lemma h2hCandGapWeight_def (H : Matrix (Option C) (Option C) ℝ) (above : List C)
    (starPlaced : Bool) (c : C) (t : Fin (above.length + 1)) :
    h2hCandGapWeight H above starPlaced c t =
      (if h0 : t.1 = 0 then 1 else H (some (above[t.1 - 1]'(by omega))) (some c)) *
      (if hlen : t.1 < above.length then H (some c) (some (above[t.1]'hlen))
       else if starPlaced then H (some c) none else 1) := by
  unfold h2hCandGapWeight; rfl

/-- Insertion weight for placing `⋆` after the first `t` entries of `above`. -/
def h2hStarGapWeight (H : Matrix (Option C) (Option C) ℝ) (above : List C)
    (t : Fin (above.length + 1)) : ℝ :=
  (if h0 : t.1 = 0 then 1 else H (some (above[t.1 - 1]'(by omega))) none) *
  (if hlen : t.1 < above.length then H none (some (above[t.1]'hlen)) else 1)

lemma h2hStarGapWeight_def (H : Matrix (Option C) (Option C) ℝ) (above : List C)
    (t : Fin (above.length + 1)) :
    h2hStarGapWeight H above t =
      (if h0 : t.1 = 0 then 1 else H (some (above[t.1 - 1]'(by omega))) none) *
      (if hlen : t.1 < above.length then H none (some (above[t.1]'hlen)) else 1) := by
  unfold h2hStarGapWeight; rfl

/-- Randomized insertion step when candidate `c : C` arrives in state `(above, starPlaced)`. -/
noncomputable def h2hInsertCand [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ)
    (st : Ballot C × Bool) (c : C) : PMF (Ballot C × Bool) :=
  if hc : c ∈ st.1.1 then PMF.pure st
  else if st.2 then
    (pmfOfWeights fun o : Option (Fin (st.1.1.length + 1)) ↦
      match o with
      | some t => h2hCandGapWeight H st.1.1 true c t
      | none => H none (some c)).map fun o ↦
      match o with
      | some t => (⟨st.1.1.insertIdx t.1 c, nodup_insertIdx st.1.2 hc t.1⟩, true)
      | none => (st.1, true)
  else
    (pmfOfWeights fun t : Fin (st.1.1.length + 1) ↦
      h2hCandGapWeight H st.1.1 false c t).map fun t ↦
      (⟨st.1.1.insertIdx t.1 c, nodup_insertIdx st.1.2 hc t.1⟩, false)

/-- Randomized insertion step when `⋆` (`none`) arrives in state `st`, truncating the ranked
segment above `⋆` and setting `starPlaced = true`. -/
noncomputable def h2hInsertStar (H : Matrix (Option C) (Option C) ℝ)
    (st : Ballot C × Bool) : PMF (Ballot C × Bool) :=
  if st.2 then PMF.pure st
  else
    (pmfOfWeights fun t : Fin (st.1.1.length + 1) ↦
      h2hStarGapWeight H st.1.1 t).map fun t ↦ (⟨st.1.1.take t.1, st.1.2.take⟩, true)

/-- Dispatch a single arrival `x : Option C` in the H2H insertion sort. -/
noncomputable def h2hStep [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ)
    (st : Ballot C × Bool) : Option C → PMF (Ballot C × Bool)
  | none => h2hInsertStar H st
  | some c => h2hInsertCand H st c

@[simp]
lemma h2hStep_none [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ) (st : Ballot C × Bool) :
    h2hStep H st none = h2hInsertStar H st := by
  unfold h2hStep; rfl

@[simp]
lemma h2hStep_some [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ) (st : Ballot C × Bool)
    (c : C) : h2hStep H st (some c) = h2hInsertCand H st c := by
  unfold h2hStep; rfl

/-- Run the H2H randomized insertion sort along an explicit arrival list `order`. -/
noncomputable def h2hRunOrder [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ)
    (st : Ballot C × Bool) : List (Option C) → PMF (Ballot C × Bool)
  | [] => PMF.pure st
  | x :: xs => (h2hStep H st x).bind fun st' ↦ h2hRunOrder H st' xs

@[simp]
lemma h2hRunOrder_nil [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ)
    (st : Ballot C × Bool) : h2hRunOrder H st [] = PMF.pure st := by
  unfold h2hRunOrder; rfl

@[simp]
lemma h2hRunOrder_cons [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ)
    (st : Ballot C × Bool) (x : Option C) (xs : List (Option C)) :
    h2hRunOrder H st (x :: xs) =
      (h2hStep H st x).bind fun st' ↦ h2hRunOrder H st' xs := by
  rw [h2hRunOrder]

/-- Canonical enumeration of `Option C` starting with `⋆` (`none`). -/
noncomputable def h2hOptionBaseOrder [Fintype C] : List (Option C) :=
  none :: (Finset.univ : Finset C).toList.map some

/-- Canonical enumeration of candidates `C`. -/
noncomputable def h2hCandBaseOrder [Fintype C] : List C :=
  (Finset.univ : Finset C).toList

private lemma h2hCandBaseOrder_nodup [Fintype C] : (h2hCandBaseOrder (C := C)).Nodup := by
  unfold h2hCandBaseOrder; exact Finset.nodup_toList Finset.univ

private lemma mem_h2hCandBaseOrder [Fintype C] (c : C) : c ∈ h2hCandBaseOrder := by
  unfold h2hCandBaseOrder; exact Finset.mem_toList.mpr (Finset.mem_univ c)

private lemma h2hCandBaseOrder_length [Fintype C] :
    (h2hCandBaseOrder (C := C)).length = Fintype.card C := by
  unfold h2hCandBaseOrder; exact Finset.length_toList Finset.univ

/-- Raw H2H ballot distribution `h2hRawDist H : PMF (Ballot C)`, averaging `h2hRunOrder` uniformly
over `Equiv.Perm (Option C)` (Section 6, L555–560 & fn 2). -/
noncomputable def h2hRawDist [Fintype C] [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ) :
    PMF (Ballot C) :=
  (PMF.uniformFintype (Equiv.Perm (Option C))).bind fun π ↦
    (h2hRunOrder H (⟨[], List.nodup_nil⟩, false) (h2hOptionBaseOrder.map π)).map Prod.fst

lemma h2hRawDist_apply [Fintype C] [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ)
    (b : Ballot C) :
    h2hRawDist H b =
      ∑' π : Equiv.Perm (Option C), (Fintype.card (Equiv.Perm (Option C)) : ℝ≥0∞)⁻¹ *
        ((h2hRunOrder H (⟨[], List.nodup_nil⟩, false) (h2hOptionBaseOrder.map π)).map Prod.fst)
          b := by
  unfold h2hRawDist
  rw [PMF.bind_apply]
  simp_rw [PMF.uniformFintype_apply]

theorem h2hRawDist_total_eq_one [Fintype C] [DecidableEq C]
    (H : Matrix (Option C) (Option C) ℝ) :
    ∑ b : Ballot C, (h2hRawDist H b).toReal = 1 :=
  sum_pmf_toReal_eq_one (h2hRawDist H)

private lemma h2hRunOrder_empty_mem_support {C : Type*} [DecidableEq C]
    {H : Matrix (Option C) (Option C) ℝ} :
    ∀ (xs : List C), (∀ c ∈ xs, 0 < H none (some c)) →
      (⟨[], List.nodup_nil⟩, true) ∈
        (h2hRunOrder H (⟨[], List.nodup_nil⟩, false) (none :: xs.map some)).support
  | [], _ => by
    rw [List.map_nil, h2hRunOrder_cons, h2hStep_none, PMF.mem_support_bind_iff]
    refine ⟨(⟨[], List.nodup_nil⟩, true), ?_, by simp⟩
    unfold h2hInsertStar
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff]
    exact ⟨0, mem_support_pmfOfWeights_of_pos (by simp [h2hStarGapWeight_def]), by simp⟩
  | c :: cs, hpos => by
    have ih :=
      h2hRunOrder_empty_mem_support (H := H) cs (fun x hx ↦ hpos x (List.mem_cons_of_mem c hx))
    rw [List.map_cons, h2hRunOrder_cons, h2hStep_none, PMF.mem_support_bind_iff]
    refine ⟨(⟨[], List.nodup_nil⟩, true), ?_, ?_⟩
    · unfold h2hInsertStar
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff]
      exact ⟨0, mem_support_pmfOfWeights_of_pos (by simp [h2hStarGapWeight_def]), by simp⟩
    · rw [h2hRunOrder_cons, h2hStep_some, PMF.mem_support_bind_iff]
      refine ⟨(⟨[], List.nodup_nil⟩, true), ?_, ?_⟩
      · unfold h2hInsertCand
        simp only [List.not_mem_nil, ↓reduceDIte, ↓reduceIte, PMF.mem_support_map_iff]
        exact ⟨none, mem_support_pmfOfWeights_of_pos (hpos c (List.mem_cons_self ..)), rfl⟩
      · rw [h2hRunOrder_cons, h2hStep_none, PMF.mem_support_bind_iff] at ih
        obtain ⟨st₁, hst₁, hrun⟩ := ih
        have hst_eq : st₁ = (⟨[], List.nodup_nil⟩, true) := by
          unfold h2hInsertStar at hst₁
          simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hst₁
          obtain ⟨t, _, rfl⟩ := hst₁; simp
        rwa [hst_eq] at hrun

/-- Whenever `0 < H none (some c)` for all `c`, `h2hRawDist H` gives positive weight to `[]`. -/
theorem h2hRawDist_empty_pos [Fintype C] [DecidableEq C]
    {H : Matrix (Option C) (Option C) ℝ} (hpos : ∀ c : C, 0 < H none (some c)) :
    0 < h2hRawDist H ⟨[], List.nodup_nil⟩ := by
  rw [PMF.apply_pos_iff]; unfold h2hRawDist; rw [PMF.mem_support_bind_iff]
  refine ⟨1, by simp, ?_⟩
  rw [PMF.mem_support_map_iff]
  refine ⟨(⟨[], List.nodup_nil⟩, true), ?_, rfl⟩
  have horder : h2hOptionBaseOrder.map (1 : Equiv.Perm (Option C)) =
      none :: (h2hCandBaseOrder (C := C)).map some := by
    simp [h2hOptionBaseOrder, h2hCandBaseOrder]
  rw [horder]
  exact h2hRunOrder_empty_mem_support h2hCandBaseOrder (fun c _ ↦ hpos c)

/-- Witness matching Section 6 footnote 2 (L559): on `2` candidates with `μ_0 = μ_1 = 1 / 2`,
the H2H model produces the empty ballot `[]` with strictly positive probability. -/
theorem h2hRawDist_empty_possible :
    ∃ P : Profile (Fin 2), P ≠ 0 ∧ (∀ i : Fin 2, mentionFreq P i = 1 / 2) ∧
      0 < h2hRawDist (h2hMatrix P) ⟨[], List.nodup_nil⟩ := by
  let P : Profile (Fin 2) := bulletBallot 0 ::ₘ bulletBallot 1 ::ₘ 0
  have hP : P ≠ 0 := Multiset.cons_ne_zero
  have hment : ∀ i : Fin 2, mentionFreq P i = 1 / 2 := fun i ↦ by
    fin_cases i
    · have h0 : mentionCount P 0 = 1 := by
        simp [P, mentionCount_def, bulletBallot_val, Multiset.filter_singleton]
      rw [mentionFreq_def]
      change (mentionCount P 0 : ℝ) / (Multiset.card P : ℝ) = 1 / 2
      rw [h0]; simp [P]
    · have h1 : mentionCount P 1 = 1 := by
        simp [P, mentionCount_def, bulletBallot_val, Multiset.filter_singleton]
      rw [mentionFreq_def]
      change (mentionCount P 1 : ℝ) / (Multiset.card P : ℝ) = 1 / 2
      rw [h1]; simp [P]
  refine ⟨P, hP, hment, h2hRawDist_empty_pos fun c ↦ ?_⟩
  rw [h2hMatrix_none_some, hment c]; norm_num

private lemma h2hInsertCand_true [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ)
    {b : Ballot C} {c : C} (hc : c ∉ b.1) :
    h2hInsertCand H (b, true) c =
      (pmfOfWeights fun o : Option (Fin (b.1.length + 1)) ↦
        match o with
        | some t => h2hCandGapWeight H b.1 true c t
        | none => H none (some c)).map fun o ↦
        match o with
        | some t => (⟨b.1.insertIdx t.1 c, nodup_insertIdx b.2 hc t.1⟩, true)
        | none => (b, true) := by
  unfold h2hInsertCand; simp only [hc, ↓reduceDIte, ↓reduceIte]
  congr 1
  · funext o; cases o <;> rfl
  · congr 1; funext o; cases o <;> rfl

private lemma h2hInsertCand_false [DecidableEq C] (H : Matrix (Option C) (Option C) ℝ)
    {b : Ballot C} {c : C} (hc : c ∉ b.1) :
    h2hInsertCand H (b, false) c =
      (pmfOfWeights fun t : Fin (b.1.length + 1) ↦
        h2hCandGapWeight H b.1 false c t).map fun t ↦
        (⟨b.1.insertIdx t.1 c, nodup_insertIdx b.2 hc t.1⟩, false) := by
  unfold h2hInsertCand; simp [hc]

private lemma h2hInsertCand_true_preserves_nonempty [DecidableEq C]
    {H : Matrix (Option C) (Option C) ℝ} {b b' : Ballot C} {sp' : Bool} {c : C}
    (hb : b.1 ≠ []) (hmem : (b', sp') ∈ (h2hInsertCand H (b, true) c).support) :
    b'.1 ≠ [] ∧ sp' = true := by
  by_cases hc : c ∈ b.1
  · unfold h2hInsertCand at hmem
    simp only [hc, ↓reduceDIte, PMF.mem_support_pure_iff] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem; exact ⟨hb, rfl⟩
  · rw [h2hInsertCand_true H hc, PMF.mem_support_map_iff] at hmem
    obtain ⟨o, _, ho⟩ := hmem
    cases o with
    | none => simp only at ho; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho; exact ⟨hb, rfl⟩
    | some t =>
      simp only at ho; obtain ⟨hb_eq, rfl⟩ := Prod.mk.inj ho
      refine ⟨fun hemp ↦ ?_, rfl⟩
      have hlen := congrArg (fun x : Ballot C ↦ x.1.length) hb_eq
      simp [hemp, List.length_insertIdx] at hlen
      split_ifs at hlen; exact hb (List.length_eq_zero_iff.mp (by omega))

private lemma h2hRunOrder_true_preserves_nonempty [DecidableEq C]
    {H : Matrix (Option C) (Option C) ℝ} :
    ∀ (zs : List C) (b : Ballot C), b.1 ≠ [] →
      ∃ b' : Ballot C, b'.1 ≠ [] ∧ (b', true) ∈ (h2hRunOrder H (b, true) (zs.map some)).support
  | [], b, hb => ⟨b, hb, by simp⟩
  | z :: zs, b, hb => by
    obtain ⟨⟨b₁, sp₁⟩, hst₁⟩ := (h2hInsertCand H (b, true) z).support_nonempty
    obtain ⟨hb₁, rfl⟩ := h2hInsertCand_true_preserves_nonempty hb hst₁
    obtain ⟨b', hb', hrun⟩ := h2hRunOrder_true_preserves_nonempty zs b₁ hb₁
    exact ⟨b', hb', by
      rw [List.map_cons, h2hRunOrder_cons, h2hStep_some, PMF.mem_support_bind_iff]
      exact ⟨(b₁, true), hst₁, hrun⟩⟩

private lemma h2hRunOrder_true_reaches_nonempty_of_mem [DecidableEq C]
    {H : Matrix (Option C) (Option C) ℝ} {c : C} (hc : 0 < H (some c) none) :
    ∀ (xs : List C) (b : Ballot C), c ∈ xs →
      ∃ b' : Ballot C, b'.1 ≠ [] ∧ (b', true) ∈ (h2hRunOrder H (b, true) (xs.map some)).support
  | [], _, hmem => absurd hmem (List.not_mem_nil)
  | y :: ys, b, hmem => by
    by_cases hb : b.1 ≠ []
    · obtain ⟨⟨b₁, sp₁⟩, hst₁⟩ := (h2hInsertCand H (b, true) y).support_nonempty
      obtain ⟨hb₁, rfl⟩ := h2hInsertCand_true_preserves_nonempty hb hst₁
      obtain ⟨b', hb', hrun⟩ := h2hRunOrder_true_preserves_nonempty (H := H) ys b₁ hb₁
      exact ⟨b', hb', by
        rw [List.map_cons, h2hRunOrder_cons, h2hStep_some, PMF.mem_support_bind_iff]
        exact ⟨(b₁, true), hst₁, hrun⟩⟩
    · have hb_nil : b.1 = [] := not_not.mp hb
      rcases List.mem_cons.mp hmem with hcy | hys
      · subst hcy
        have hcb : c ∉ b.1 := by rw [hb_nil]; simp
        have hst₁ : (⟨[c], List.nodup_singleton c⟩, true) ∈
            (h2hInsertCand H (b, true) c).support := by
          rw [h2hInsertCand_true H hcb, PMF.mem_support_map_iff]
          refine ⟨some 0, mem_support_pmfOfWeights_of_pos ?_, ?_⟩
          · simp [h2hCandGapWeight_def, hb_nil, hc]
          · ext1 <;> simp [hb_nil]
        obtain ⟨b', hb', hrun⟩ := h2hRunOrder_true_preserves_nonempty (H := H) ys
          ⟨[c], List.nodup_singleton c⟩ (List.cons_ne_nil c [])
        exact ⟨b', hb', by
          rw [List.map_cons, h2hRunOrder_cons, h2hStep_some, PMF.mem_support_bind_iff]
          exact ⟨(⟨[c], List.nodup_singleton c⟩, true), hst₁, hrun⟩⟩
      · obtain ⟨⟨b₁, sp₁⟩, hst₁⟩ := (h2hInsertCand H (b, true) y).support_nonempty
        have hsp₁ : sp₁ = true := by
          by_cases hyb : y ∈ b.1
          · unfold h2hInsertCand at hst₁
            simp only [hyb, ↓reduceDIte, PMF.mem_support_pure_iff] at hst₁
            exact (Prod.mk.inj hst₁).2
          · rw [h2hInsertCand_true H hyb, PMF.mem_support_map_iff] at hst₁
            obtain ⟨o, _, ho⟩ := hst₁
            cases o <;> simp only at ho <;> exact (Prod.mk.inj ho).2.symm
        subst hsp₁
        obtain ⟨b', hb', hrun⟩ := h2hRunOrder_true_reaches_nonempty_of_mem hc ys b₁ hys
        exact ⟨b', hb', by
          rw [List.map_cons, h2hRunOrder_cons, h2hStep_some, PMF.mem_support_bind_iff]
          exact ⟨(b₁, true), hst₁, hrun⟩⟩

theorem h2hRawDist_nonempty_pos_of_pos_stop [Fintype C] [DecidableEq C]
    {H : Matrix (Option C) (Option C) ℝ} {c : C} (hc : 0 < H (some c) none) :
    0 < ∑ τ : NonemptyBallot C, (h2hRawDist H ⟨τ.1, τ.2.1⟩).toReal := by
  obtain ⟨b', hb', hrun⟩ := h2hRunOrder_true_reaches_nonempty_of_mem hc
    (h2hCandBaseOrder (C := C)) ⟨[], List.nodup_nil⟩ (mem_h2hCandBaseOrder c)
  have hmem_raw : b' ∈ (h2hRawDist H).support := by
    unfold h2hRawDist; rw [PMF.mem_support_bind_iff]
    refine ⟨1, by simp, ?_⟩
    rw [PMF.mem_support_map_iff]
    refine ⟨(b', true), ?_, rfl⟩
    have horder : h2hOptionBaseOrder.map (1 : Equiv.Perm (Option C)) =
        none :: (h2hCandBaseOrder (C := C)).map some := by
      simp [h2hOptionBaseOrder, h2hCandBaseOrder]
    rw [horder, h2hRunOrder_cons, h2hStep_none, PMF.mem_support_bind_iff]
    refine ⟨(⟨[], List.nodup_nil⟩, true), ?_, hrun⟩
    unfold h2hInsertStar
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff]
    exact ⟨0, mem_support_pmfOfWeights_of_pos (by simp [h2hStarGapWeight_def]), by simp⟩
  let τ₀ : NonemptyBallot C := ⟨b'.1, b'.2, hb'⟩
  have hpos_τ₀ : 0 < (h2hRawDist H ⟨τ₀.1, τ₀.2.1⟩).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmem_raw) (PMF.apply_ne_top _ _)
  exact lt_of_lt_of_le hpos_τ₀
    (Finset.single_le_sum (f := fun τ : NonemptyBallot C ↦ (h2hRawDist H ⟨τ.1, τ.2.1⟩).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ τ₀))

/-- Conditioned H2H ballot distribution obtained by dropping empty ballots (`[]`) and renormalizing
(Section 6, L559 fn 2). -/
noncomputable def h2hBallotDist [Fintype C] [DecidableEq C] [Nonempty C]
    (H : Matrix (Option C) (Option C) ℝ) : BallotDist C :=
  mkBallotDist fun σ : NonemptyBallot C ↦
    (h2hRawDist H ⟨σ.1, σ.2.1⟩).toReal /
      ∑ τ : NonemptyBallot C, (h2hRawDist H ⟨τ.1, τ.2.1⟩).toReal

lemma h2hBallotDist_toReal [Fintype C] [DecidableEq C] [Nonempty C]
    {H : Matrix (Option C) (Option C) ℝ}
    (hpos : 0 < ∑ τ : NonemptyBallot C, (h2hRawDist H ⟨τ.1, τ.2.1⟩).toReal)
    (σ : NonemptyBallot C) :
    (h2hBallotDist H σ).toReal =
      (h2hRawDist H ⟨σ.1, σ.2.1⟩).toReal /
        ∑ τ : NonemptyBallot C, (h2hRawDist H ⟨τ.1, τ.2.1⟩).toReal := by
  unfold h2hBallotDist
  refine mkBallotDist_toReal (fun τ ↦ div_nonneg ENNReal.toReal_nonneg hpos.le) ?_ σ
  rw [← Finset.sum_div]; exact div_self hpos.ne'

theorem h2hBallotDist_profile_toReal [Fintype C] [DecidableEq C] [Nonempty C] {P : Profile C}
    (hP : P ≠ 0) (σ : NonemptyBallot C) :
    (h2hBallotDist (h2hMatrix P) σ).toReal =
      (h2hRawDist (h2hMatrix P) ⟨σ.1, σ.2.1⟩).toReal /
        ∑ τ : NonemptyBallot C, (h2hRawDist (h2hMatrix P) ⟨τ.1, τ.2.1⟩).toReal := by
  obtain ⟨τ₀, hτ₀⟩ :=
    Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Multiset.card_pos.mpr hP))
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil τ₀.1 τ₀.2.2
  have hment_pos : 0 < h2hMatrix P (some c) none := by
    rw [h2hMatrix_some_none, mentionFreq_def]
    exact div_pos (Nat.cast_pos.mpr (mentionCount_pos_of_mem hτ₀ hc))
      (Nat.cast_pos.mpr (Multiset.card_pos.mpr hP))
  exact h2hBallotDist_toReal (h2hRawDist_nonempty_pos_of_pos_stop hment_pos) σ

/-- Raw completion-mode H2H distribution omitting `⋆` from `Equiv.Perm C` (Section 6, L564). -/
noncomputable def h2hCompletionRawDist [Fintype C] [DecidableEq C]
    (H : Matrix (Option C) (Option C) ℝ) : PMF (Ballot C) :=
  (PMF.uniformFintype (Equiv.Perm C)).bind fun π ↦
    (h2hRunOrder H (⟨[], List.nodup_nil⟩, false) ((h2hCandBaseOrder.map π).map some)).map Prod.fst

private noncomputable def toNonemptyBallotFallback {C : Type*} [Nonempty C]
    (b : Ballot C) : NonemptyBallot C :=
  if h : b.1 ≠ [] then ⟨b.1, b.2, h⟩ else bulletBallot (Classical.arbitrary C)

/-- Completion-mode H2H ballot distribution `h2hCompletionDist H : BallotDist C` (omitting `⋆`
from the arrival order, supported strictly on complete ballots). -/
noncomputable def h2hCompletionDist [Fintype C] [DecidableEq C] [Nonempty C]
    (H : Matrix (Option C) (Option C) ℝ) : BallotDist C :=
  (h2hCompletionRawDist H).map toNonemptyBallotFallback

private lemma h2hRunOrder_candOnly_support [DecidableEq C] {H : Matrix (Option C) (Option C) ℝ} :
    ∀ (l : List C) (b : Ballot C), l.Nodup → (∀ c ∈ l, c ∉ b.1) →
      ∀ (b' : Ballot C) (sp' : Bool),
        (b', sp') ∈ (h2hRunOrder H (b, false) (l.map some)).support →
          sp' = false ∧ b'.1.length = b.1.length + l.length
  | [], b, _, _, b', sp', hmem => by
    rw [List.map_nil, h2hRunOrder_nil, PMF.mem_support_pure_iff] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem; exact ⟨rfl, by simp⟩
  | c :: cs, b, hnd, hdisj, b', sp', hmem => by
    rw [List.map_cons, h2hRunOrder_cons, h2hStep_some, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨b₁, sp₁⟩, hst₁, hrun⟩ := hmem
    have hnd' := List.nodup_cons.mp hnd
    have hcb : c ∉ b.1 := hdisj c (List.mem_cons_self ..)
    rw [h2hInsertCand_false H hcb, PMF.mem_support_map_iff] at hst₁
    obtain ⟨t, _, ht⟩ := hst₁
    obtain ⟨hb₁_eq, rfl⟩ := Prod.mk.inj ht
    have hlen₁ : b₁.1.length = b.1.length + 1 := by
      have ht_le : t.1 ≤ b.1.length := Nat.lt_succ_iff.mp t.isLt
      rw [← hb₁_eq, List.length_insertIdx, ite_eq_left_iff.mpr (fun h ↦ absurd ht_le h)]
    have hdisj₁ : ∀ x ∈ cs, x ∉ b₁.1 := fun x hx hmem₁ ↦ by
      have ht_le : t.1 ≤ b.1.length := Nat.lt_succ_iff.mp t.isLt
      rw [← hb₁_eq, List.mem_insertIdx ht_le] at hmem₁
      rcases hmem₁ with rfl | hmem_b
      · exact hnd'.1 hx
      · exact hdisj x (List.mem_cons_of_mem c hx) hmem_b
    obtain ⟨rfl, hlen'⟩ := h2hRunOrder_candOnly_support cs b₁ hnd'.2 hdisj₁ b' sp' hrun
    refine ⟨rfl, ?_⟩
    rw [hlen', hlen₁]; simp only [List.length_cons]; omega

private lemma h2hCompletionRawDist_support_length [Fintype C] [DecidableEq C] [Nonempty C]
    {H : Matrix (Option C) (Option C) ℝ} {b : Ballot C}
    (hb : b ∈ (h2hCompletionRawDist H).support) :
    b.1.length = Fintype.card C ∧ b.1 ≠ [] := by
  unfold h2hCompletionRawDist at hb; rw [PMF.mem_support_bind_iff] at hb
  obtain ⟨π, _, hrun⟩ := hb; rw [PMF.mem_support_map_iff] at hrun
  obtain ⟨⟨b', sp'⟩, hsup, hb'_eq⟩ := hrun; simp only at hb'_eq; subst hb'_eq
  have hnd_map : (h2hCandBaseOrder.map π).Nodup := h2hCandBaseOrder_nodup.map π.injective
  obtain ⟨_, hlen⟩ := h2hRunOrder_candOnly_support (h2hCandBaseOrder.map π)
    ⟨[], List.nodup_nil⟩ hnd_map (by simp) b' sp' hsup
  have hfull : b'.1.length = Fintype.card C := by rw [hlen]; simp [h2hCandBaseOrder_length]
  refine ⟨hfull, fun hemp ↦ ?_⟩
  rw [hemp, List.length_nil] at hfull; exact Fintype.card_ne_zero hfull.symm

/-- In H2H completion mode (omitting `⋆`), every incomplete ballot gets `0` probability. -/
theorem h2hCompletion_complete [Fintype C] [DecidableEq C] [Nonempty C]
    (H : Matrix (Option C) (Option C) ℝ) {σ : NonemptyBallot C}
    (hinc : ¬ IsCompleteBallot σ) :
    h2hCompletionDist H σ = 0 := by
  by_contra hne
  have hmem : σ ∈ (h2hCompletionDist H).support := (PMF.mem_support_iff _ _).mpr hne
  unfold h2hCompletionDist at hmem; rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨b, hb_raw, hσ_eq⟩ := hmem
  obtain ⟨hfull, hb_ne⟩ := h2hCompletionRawDist_support_length hb_raw
  have hfb : toNonemptyBallotFallback b = ⟨b.1, b.2, hb_ne⟩ := by
    unfold toNonemptyBallotFallback; split_ifs; rfl
  rw [hfb] at hσ_eq
  exact hinc ((isCompleteBallot_iff σ).mpr (by rw [← hσ_eq]; exact hfull))

theorem isCompleteBallot_of_pos_h2hCompletionDist [Fintype C] [DecidableEq C] [Nonempty C]
    (H : Matrix (Option C) (Option C) ℝ) {σ : NonemptyBallot C}
    (hpos : 0 < h2hCompletionDist H σ) :
    IsCompleteBallot σ := by
  by_contra hinc
  rw [h2hCompletion_complete H hinc] at hpos
  exact lt_irrefl 0 hpos

/-- Explicit characterization of `h2hCompletionDist H σ`: equal to `h2hCompletionRawDist H` on
complete ballots and `0` on incomplete ballots. -/
lemma h2hCompletionDist_apply [Fintype C] [DecidableEq C] [Nonempty C]
    (H : Matrix (Option C) (Option C) ℝ) (σ : NonemptyBallot C) :
    h2hCompletionDist H σ =
      if σ.1.length = Fintype.card C then h2hCompletionRawDist H ⟨σ.1, σ.2.1⟩ else 0 := by
  split_ifs with hcomp
  · unfold h2hCompletionDist
    rw [PMF.map_apply, tsum_eq_single ⟨σ.1, σ.2.1⟩]
    · have hfb : toNonemptyBallotFallback ⟨σ.1, σ.2.1⟩ = σ := by
        unfold toNonemptyBallotFallback; split_ifs with h
        · rfl
        · exact absurd σ.2.2 h
      simp [hfb]
    · intro b hbne
      by_cases hmem : b ∈ (h2hCompletionRawDist H).support
      · obtain ⟨_, hb_ne⟩ := h2hCompletionRawDist_support_length hmem
        have hfb : toNonemptyBallotFallback b = ⟨b.1, b.2, hb_ne⟩ := by
          unfold toNonemptyBallotFallback; split_ifs; rfl
        split_ifs with hσ_eq
        · exfalso; apply hbne; rw [hσ_eq, hfb]
        · rfl
      · have h0 : h2hCompletionRawDist H b = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp hmem)
        simp [h0]
  · exact h2hCompletion_complete H (by rw [isCompleteBallot_iff]; exact hcomp)

end H2HModel

end Papers.arxiv_2610_33035

end
