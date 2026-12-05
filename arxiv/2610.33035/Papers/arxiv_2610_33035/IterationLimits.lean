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

public import Papers.arxiv_2610_33035.IterationDynamics
public import Papers.arxiv_2610_33035.StoppingWeights
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Iteration Orbit Invariants, Fixed Points, Limit Points, and Convergence

Formalizes Section 8 (`thm:iteration`) and Appendix D (`P:invariants`, `prop:fixed`, `Ex:delay`,
`prop:limits-acyclic`, `C:cyclicity`, `prop:reject-limits`) of Duchin and Tapp
(`arXiv:2610.33035v1`).

## Main declarations

- `iteration_invariants_and_monotonicity`, `full_circulation_iteration_strict_stopping`:
  `none`-row invariance, two-sidedness, and stopping-weight monotonicity (`P:invariants`).
- `iterateSuccession_eq_self_iff_isAcyclic`, `isFixedDist_gen_of_isOrderedDist`: fixed points iff
  acyclic (`prop:fixed`) and one-step fixation of ordered distributions.
- `delayBallotDist`, `delayBallotDist_toReal`, `orderedDist_delay_example`: 5-candidate delayed
  fixation example (`Ex:delay`).
- `stoppingLowerSet`, `continuousOn_iterateSuccession`,
  `iterateSuccession_terminate_some_some_le`: continuity on uniform positive stopping-weight sets
  and `terminate` entrywise monotonicity.
- `IsOrbitLimitPoint`, `iterateSuccession_terminate_orbit_monotone`,
  `iteration_limitPoints_acyclic_and_terminate_unique`, `tendsto_cyclicity_orbit_zero`,
  `iteration_dynamics_main`: orbit limit-point acyclicity, unique `terminate` limit, vanishing
  `α`-cyclicity, and Theorem `thm:iteration`.
- `reject_limitPoints_no_reachable_cycle`: no reachable candidate cycle at `.reject` orbit limits
  (`prop:reject-limits`).

## Source correspondence

- Section 8 (`sec:iteration`, Theorem `thm:iteration`) and Appendix D (`sec:iteration-details`,
  `sec:iteration-reject`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped ENNReal

private lemma ite_nonneg_le_sum {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) {a : ι} (ha : P a) :
    f a ≤ ∑ x, if P x then f x else 0 := by
  simpa [ha] using Finset.single_le_sum (f := fun x ↦ if P x then f x else 0)
    (fun x _ ↦ by split_ifs <;> [exact hf x; exact le_rfl]) (Finset.mem_univ a)

section InvariantsAndFixedPoints

variable {C : Type*}

/-- **Proposition `P:invariants`** (Appendix D): for any walk rule `R`, any row-stochastic
two-sided matrix `M` with `M none none = 0`, `M' := iterateSuccession R M` is row-stochastic and
two-sided, satisfies `M' none none = 0`, preserves the `none` (`⋆`) row, weakly increases
stopping weights, and strictly increases the stopping weight of any candidate on a positive cycle
in `M`. -/
theorem iteration_invariants_and_monotonicity [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R) {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hstar : M none none = 0) :
    let M' := iterateSuccession R M
    ProbabilityTheory.IsStochasticMatrix M' ∧ IsTwoSided M' ∧ M' none none = 0 ∧
    (∀ y : Option C, M' none y = M none y) ∧
    (∀ i : C, stoppingWeight M i ≤ stoppingWeight M' i) ∧
    (∀ i : C, HasCandidateCycleThrough M i → stoppingWeight M i < stoppingWeight M' i) := by
  have hne := isWalkRule_ne_maxEntropy hR
  have hstoch' : ProbabilityTheory.IsStochasticMatrix (iterateSuccession R M) := by
    rw [iterateSuccession_def]; exact isStochasticMatrix_distSuccessionMatrix
      (hasPositiveMentions_genBallotDist hne hstoch htwo hstar)
  have hstar' := iterateSuccession_diag R M none
  have htot := tsum_rawWalkWeight_eq_one hstoch htwo hstar
  have hment := (hasPositiveMentions_iff _).mp
    (hasPositiveMentions_genBallotDist hne hstoch htwo hstar)
  have hrow : ∀ y : Option C, iterateSuccession R M none y = M none y
    | none => hstar'.trans hstar.symm
    | some i => iterateSuccession_none_some ((isWalkRule_iff R).mp hR) hstoch hstar htot i
  have hle (i : C) := stoppingWeight_iterateSuccession_le hne hstoch hstar htot (hment i)
  have hM := (isTwoSided_iff M).mp htwo
  exact ⟨hstoch', (isTwoSided_iff _).mpr ⟨fun i ↦ by rw [hrow (some i)]; exact hM.1 i,
    fun i ↦ lt_of_lt_of_le (hM.2 i) (by simpa [stoppingWeight_eq] using hle i)⟩,
    hstar', hrow, hle,
    fun _ hcyc ↦ stoppingWeight_iterateSuccession_lt hne hstoch htwo hstar hcyc⟩

/-- **Strict stopping-weight increase for full-circulation profiles** (Appendix D): for any
nonempty full-circulation profile `P` and walk rule `R`, every candidate's stopping weight
strictly increases under one step of `iterateSuccession R`. -/
theorem full_circulation_iteration_strict_stopping [Fintype C] [DecidableEq C] [Nonempty C]
    {P : Profile C} (hP : P ≠ 0) (hfull : IsFullCirculation P)
    {R : GenerationRule} (hR : IsWalkRule R) (i : C) :
    stoppingWeight (successionMatrix P) i <
      stoppingWeight (iterateSuccession R (successionMatrix P)) i := by
  have hfull' := (isFullCirculation_iff P).mp hfull
  refine stoppingWeight_iterateSuccession_lt (isWalkRule_ne_maxEntropy hR)
    (isStochasticMatrix_successionMatrix hP fun j ↦ ?_) (isTwoSided_of_isFullCirculation hfull)
    (successionMatrix_none_none P) (hfull'.2.2 i)
  have hpos := hfull'.2.1 j; rw [successionMatrix_some] at hpos
  exact (mentionCount_pos_iff P j).mp (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos)

private lemma hasCandidateCycle_of_walk_dup {M : Matrix (Option C) (Option C) ℝ} {n : ℕ}
    (w : Fin (n + 1) → C) (hw : ∀ t : Fin n, 0 < M (some (w t.castSucc)) (some (w t.succ)))
    {a b : Fin (n + 1)} (hab : a < b) (hwab : w a = w b) : HasCandidateCycle M := by
  let d : ℕ := b.1 - a.1 - 1
  rw [hasCandidateCycle_iff]; refine ⟨w a, (hasCandidateCycleThrough_iff M (w a)).mpr
    ⟨d, fun t ↦ w ⟨a.1 + t.1, by omega⟩, rfl, fun t ↦ hw ⟨a.1 + t.1, by omega⟩, ?_⟩⟩
  have hstep := hw ⟨a.1 + d, by omega⟩
  rwa [show (⟨a.1 + d, by omega⟩ : Fin n).succ = b from Fin.ext (by dsimp [Fin.succ]; omega),
    ← hwab] at hstep

private lemma nodup_ofFn_of_steps_pos_of_isAcyclic {M : Matrix (Option C) (Option C) ℝ}
    (hacyc : IsAcyclicMatrix M) {n : ℕ} (f : Fin (n + 1) → C)
    (hstep : ∀ t : Fin n, 0 < M (some (f t.castSucc)) (some (f t.succ))) :
    (List.ofFn f).Nodup := by
  rw [isAcyclicMatrix_iff] at hacyc; rw [List.nodup_ofFn]; intro a b hab; by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hacyc (hasCandidateCycle_of_walk_dup f hstep h hab)
  · exact hacyc (hasCandidateCycle_of_walk_dup f hstep h hab.symm)

private lemma sum_suffixWeight_eq_one_of_isAcyclic [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hacyc : IsAcyclicMatrix M) (c : C) :
    ∑ s : Fin (Fintype.card C), ∑ g : Fin s.1 → C, suffixWeight M s.1 c g = 1 := by
  let T : ℕ → ℝ := fun s ↦ ∑ g : Fin s → C, openSuffixWeight M s c g
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ ∑ g : Fin s → C, suffixWeight M s c g)]
  simp_rw [show ∀ s, (∑ g : Fin s → C, suffixWeight M s c g) = T s - T (s + 1) from
    fun s ↦ by linarith [sum_openSuffixWeight_succ hstoch s c]]
  rw [Finset.sum_range_sub' T (Fintype.card C), show T 0 = 1 by simp [T, openSuffixWeight_def],
    show T (Fintype.card C) = 0 from Finset.sum_eq_zero fun g _ ↦ by
      by_contra hne
      have hpos := lt_of_le_of_ne (openSuffixWeight_nonneg hstoch.1 _ c g) (Ne.symm hne)
      have hnd := nodup_ofFn_of_steps_pos_of_isAcyclic hacyc (Fin.cons c g) fun t ↦ by
        by_contra! hle; rw [openSuffixWeight_def, Finset.prod_eq_zero (Finset.mem_univ t)
          (le_antisymm hle (hstoch.1 _ _))] at hpos; exact lt_irrefl 0 hpos
      have hlen := hnd.length_le_card; simp only [List.length_ofFn] at hlen; omega,
    sub_zero]

private lemma suffixWeight_cons (M : Matrix (Option C) (Option C) ℝ) (s : ℕ) (i j : C)
    (g : Fin s → C) :
    suffixWeight M (s + 1) i (Fin.cons j g) = M (some i) (some j) * suffixWeight M s j g := by
  rw [suffixWeight_def, suffixWeight_def, openSuffixWeight_def, openSuffixWeight_def,
    Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one,
    Fin.castSucc_succ, Fin.cons_succ, mul_assoc]; rfl

private def appendFinEquiv (r s : ℕ) :
    (Fin (r + 1) → C) × (Fin s → C) ≃ (Fin (r + s + 1) → C) where
  toFun p j := Fin.append p.1 p.2 (j.cast (Nat.add_right_comm r 1 s).symm)
  invFun f := (fun t ↦ f ⟨t.1, by omega⟩, fun u ↦ f ⟨r + 1 + u.1, by omega⟩)
  left_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
    (funext fun t ↦ (congrArg (Fin.append f₁ f₂) (Fin.ext rfl)).trans (Fin.append_left f₁ f₂ t))
    (funext fun u ↦ (congrArg (Fin.append f₁ f₂) (Fin.ext rfl)).trans (Fin.append_right f₁ f₂ u))
  right_inv f := funext fun j ↦ by
    dsimp only; by_cases hj : j.1 < r + 1
    · exact Fin.append_left _ _ (⟨j.1, hj⟩ : Fin (r + 1))
    · rw [show j.cast (Nat.add_right_comm r 1 s).symm = Fin.natAdd (r + 1)
        ⟨j.1 - (r + 1), by omega⟩ from Fin.ext (by simp; omega), Fin.append_right]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma sum_ballots_eq_sum_range_walks [Fintype C]
    (H : ∀ k : ℕ, (Fin (k + 1) → C) → ℝ) (hH0 : ∀ k f, ¬ (List.ofFn f).Nodup → H k f = 0) :
    (∑ σ : NonemptyBallot C, H (rawWalkOfBallot σ).1 (rawWalkOfBallot σ).2) =
      ∑ k : Fin (Fintype.card C), ∑ f : Fin (k.1 + 1) → C, H k.1 f := by
  classical
  let S : Finset (RawWalk C) := (Finset.range (Fintype.card C)).sigma fun _ ↦ Finset.univ
  let B : Finset (RawWalk C) := Finset.univ.image rawWalkOfBallot
  have hsub : B ⊆ S := fun w hw ↦ by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hw
    have hnd := σ.2.1.length_le_card; have hpos := List.length_pos_iff.mpr σ.2.2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by rw [rawWalkOfBallot_fst]; omega),
      Finset.mem_univ _⟩
  have hB : (∑ σ : NonemptyBallot C, H (rawWalkOfBallot σ).1 (rawWalkOfBallot σ).2) =
      ∑ w ∈ B, H w.1 w.2 := (Finset.sum_image (f := fun w : RawWalk C ↦ H w.1 w.2)
    (g := @rawWalkOfBallot C) fun σ₁ _ σ₂ _ heq ↦ Subtype.ext (by
      simpa [toList_rawWalkOfBallot] using congrArg RawWalk.toList heq)).symm
  rw [hB, Finset.sum_subset hsub (fun w _ hwB ↦ hH0 w.1 w.2 fun hnd ↦ hwB (Finset.mem_image.mpr
    ⟨⟨w.toList, by rwa [RawWalk.toList_def], w.toList_ne_nil⟩, Finset.mem_univ _,
      rawWalkOfBallot_toList_of_nodup w (by rwa [RawWalk.toList_def])⟩)),
    Finset.sum_sigma, Fin.sum_univ_eq_sum_range (fun k ↦ ∑ f : Fin (k + 1) → C, H k f)]

private lemma indicator_mem_of_nodup {k : ℕ} {f : Fin (k + 1) → C}
    (hnd : (List.ofFn f).Nodup) (i : C) [DecidableEq C] :
    (if i ∈ List.ofFn f then (1 : ℝ) else 0) = ∑ t : Fin (k + 1), if f t = i then 1 else 0 := by
  have hinj := List.nodup_ofFn.mp hnd; rw [Finset.sum_boole]
  by_cases hi : i ∈ List.ofFn f
  · obtain ⟨t₀, rfl⟩ := List.mem_ofFn.mp hi
    simp only [hi, ↓reduceIte, show Finset.univ.filter (fun t : Fin (k + 1) ↦ f t = f t₀) = {t₀}
      from Finset.ext fun t ↦ by simp [hinj.eq_iff], Finset.card_singleton, Nat.cast_one]
  · simp only [hi, ↓reduceIte, show Finset.univ.filter (fun t : Fin (k + 1) ↦ f t = i) = ∅
      from Finset.eq_empty_of_forall_notMem fun t ht ↦ hi (List.mem_ofFn.mpr
        ⟨t, (Finset.mem_filter.mp ht).2⟩), Finset.card_empty, Nat.cast_zero]

private lemma indicator_adj_of_nodup [DecidableEq C] (σ : NonemptyBallot C) (i j : C) :
    (if HasAdj σ (some i) (some j) then (1 : ℝ) else 0) =
      ∑ t : Fin (rawWalkOfBallot σ).1,
        if (rawWalkOfBallot σ).2 t.castSucc = i ∧ (rawWalkOfBallot σ).2 t.succ = j
        then 1 else 0 := by
  set f := (rawWalkOfBallot σ).2
  have hinj : Function.Injective f := List.nodup_ofFn.mp
    (by rw [← RawWalk.toList_def, toList_rawWalkOfBallot]; exact σ.2.1)
  rw [Finset.sum_boole]; by_cases hadj : HasAdj σ (some i) (some j)
  · obtain ⟨l₁, l₂, hl⟩ := (hasAdj_some_some_iff σ i j).mp hadj
    let t₀ : Fin (rawWalkOfBallot σ).1 := ⟨l₁.length, by rw [rawWalkOfBallot_fst, hl]; simp⟩
    have ht₀ : f t₀.castSucc = i ∧ f t₀.succ = j :=
      ⟨by simp [f, t₀, rawWalkOfBallot_snd, hl], by simp [f, t₀, rawWalkOfBallot_snd, hl]⟩
    have hfilt : Finset.univ.filter (fun t : Fin (rawWalkOfBallot σ).1 ↦
        f t.castSucc = i ∧ f t.succ = j) = {t₀} := Finset.ext fun t ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hi, _⟩ ↦ Fin.ext (congrArg (Fin.val ∘ Fin.castSucc)
        (hinj (hi.trans ht₀.1.symm))), fun h ↦ h ▸ ht₀⟩
    simp [hadj, hfilt]
  · have hfilt : Finset.univ.filter (fun t : Fin (rawWalkOfBallot σ).1 ↦
        f t.castSucc = i ∧ f t.succ = j) = ∅ := Finset.eq_empty_of_forall_notMem fun t ht ↦ by
      obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2; apply hadj; rw [hasAdj_some_some_iff]
      have hfst := rawWalkOfBallot_fst σ; have ht_lt : t.1 + 1 < σ.1.length := by omega
      have h1 := List.take_append_drop (t.1 + 2) σ.1
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt,
        show σ.1[t.1 + 1]'ht_lt = j from by simpa [f, rawWalkOfBallot_snd] using ht2,
        Option.toList_some, List.take_add_one, List.getElem?_eq_getElem (by omega),
        show σ.1[t.1]'(by omega) = i from by simpa [f, rawWalkOfBallot_snd] using ht1,
        Option.toList_some] at h1
      exact ⟨σ.1.take t.1, σ.1.drop (t.1 + 2), by simpa [List.append_assoc] using h1.symm⟩
    simp [hadj, hfilt]

private lemma sum_fin_pair_split (N : ℕ) (G : ℕ → ℕ → ℝ) (hG0 : ∀ r s, N ≤ r + s → G r s = 0) :
    (∑ k : Fin N, ∑ t : Fin (k.1 + 1), G t.1 (k.1 - t.1)) =
      ∑ r : Fin N, ∑ s : Fin N, G r.1 s.1 := by
  rw [← Fintype.sum_sigma' (f := fun (k : Fin N) (t : Fin (k.1 + 1)) ↦ G t.1 (k.1 - t.1)),
    ← Fintype.sum_prod_type']
  have hsub : (∑ x : Σ k : Fin N, Fin (k.1 + 1), G x.2.1 (x.1.1 - x.2.1)) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 < N),
        G p.1.1 p.2.1 := by
    refine Finset.sum_bij (fun x _ ↦ (⟨x.2.1, by have := x.1.isLt; have := x.2.isLt; omega⟩,
        ⟨x.1.1 - x.2.1, by have := x.1.isLt; have := x.2.isLt; omega⟩))
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := x.1.isLt; have := x.2.isLt; dsimp; omega⟩)
      (fun ⟨k₁, t₁⟩ _ ⟨k₂, t₂⟩ _ heq ↦ ?_) (fun p hp ↦
        ⟨⟨⟨p.1.1 + p.2.1, (Finset.mem_filter.mp hp).2⟩,
          ⟨p.1.1, Nat.lt_succ_of_le (Nat.le_add_right p.1.1 p.2.1)⟩⟩,
          Finset.mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext (by simp))⟩) (fun _ _ ↦ rfl)
    have h1 := congrArg (fun p : Fin N × Fin N ↦ p.1.1) heq
    have h2 := congrArg (fun p : Fin N × Fin N ↦ p.2.1) heq
    obtain rfl : k₁ = k₂ := Fin.ext (by have := t₁.isLt; have := t₂.isLt; dsimp at h1 h2; omega)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h1))
  rw [hsub, Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ ↦ by
    split_ifs with hp <;> [rfl; exact (hG0 _ _ (by omega)).symm]

private lemma sum_fin_succ_eq_sum_fin {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hfN : f N = 0) : (∑ s : Fin N, f s.1) = ∑ s : Fin N, f (s.1 + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [hf0, Fin.val_succ, Fin.val_castSucc, Fin.val_last, hfN]

private lemma sum_fin_at_eq {k r s : ℕ} (hrs : r + s = k) (t : Fin (k + 1)) (ht : t.1 = r)
    (Φ : ∀ n, Fin (n + 1) → ℝ) : Φ k t = Φ (r + s) ⟨r, by omega⟩ := by
  subst hrs; congr 1; exact Fin.ext ht

private lemma sum_fin_step_eq {k r s : ℕ} (hrs : r + (s + 1) = k) (t : Fin k) (ht : t.1 = r)
    (Φ : ∀ n, Fin n → ℝ) : Φ k t = Φ (r + (s + 1)) ⟨r, by omega⟩ := by
  subst hrs; congr 1; exact Fin.ext ht

private lemma distPairFreq_genBallotDist_eq_of_isAcyclic [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R) {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hstar : M none none = 0)
    (hacyc : IsAcyclicMatrix M) :
    (∀ y : Option C, distPairFreq (genBallotDist R M) none y = M none y) ∧
    (∀ (i : C) (y : Option C), distPairFreq (genBallotDist R M) (some i) y =
      distMentionFreq (genBallotDist R M) i * M (some i) y) := by
  classical
  let N := Fintype.card C; have hν := genBallotDist_eq_of_isAcyclic hR hstoch hstar hacyc
  have hzero k (f : Fin (k + 1) → C) (hnd : ¬ (List.ofFn f).Nodup) :
      rawWalkWeight M ⟨k, f⟩ = 0 := by
    by_contra hne; have hw := lt_of_le_of_ne (rawWalkWeight_nonneg hstoch.1 ⟨k, f⟩) (Ne.symm hne)
    apply hnd; refine nodup_ofFn_of_steps_pos_of_isAcyclic hacyc f fun t ↦ ?_
    by_contra! hle; rw [rawWalkWeight_def, Finset.prod_eq_zero (Finset.mem_univ t)
      (le_antisymm hle (hstoch.1 _ _)), mul_zero, zero_mul] at hw; exact lt_irrefl 0 hw
  have hzero_len {r s : ℕ} (hrs : N ≤ r + s) (f₁ : Fin (r + 1) → C) (f₂ : Fin s → C) :
      openWalkWeight M r f₁ * suffixWeight M s (f₁ ⟨r, Nat.lt_succ_self r⟩) f₂ = 0 := by
    rw [← rawWalkWeight_split M _ _ f₁ f₂]
    exact hzero _ _ fun hnd ↦ by have := hnd.length_le_card; simp at this; omega
  let F1 : C → ℕ → ℝ := fun i r ↦ ∑ f₁ : Fin (r + 1) → C,
    if f₁ ⟨r, Nat.lt_succ_self r⟩ = i then openWalkWeight M r f₁ else 0
  let S2 : C → ℕ → ℝ := fun c s ↦ ∑ g : Fin s → C, suffixWeight M s c g
  have hment_eq (i : C) : distMentionFreq (genBallotDist R M) i = ∑ r : Fin N, F1 i r.1 := by
    rw [distMentionFreq_def]
    simp_rw [show ∀ σ : NonemptyBallot C, (if i ∈ σ.1 then (genBallotDist R M σ).toReal else 0) =
        (∑ t : Fin ((rawWalkOfBallot σ).1 + 1), if (rawWalkOfBallot σ).2 t = i then 1 else 0) *
          rawWalkWeight M (rawWalkOfBallot σ) from fun σ ↦ by
      have h1 := indicator_mem_of_nodup (k := (rawWalkOfBallot σ).1)
        (by rw [← RawWalk.toList_def, toList_rawWalkOfBallot]; exact σ.2.1) i
      rw [← RawWalk.toList_def, toList_rawWalkOfBallot] at h1; rw [hν, ← h1]; split_ifs <;> simp]
    rw [sum_ballots_eq_sum_range_walks (fun k f ↦ (∑ t : Fin (k + 1), if f t = i then 1 else 0) *
        rawWalkWeight M ⟨k, f⟩) (fun k f hnd ↦ by rw [hzero k f hnd, mul_zero])]
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    have hfac1 (r s : ℕ) : (∑ f : Fin (r + s + 1) → C,
          if f ⟨r, by omega⟩ = i then rawWalkWeight M ⟨r + s, f⟩ else 0) = F1 i r * S2 i s := by
      rw [← Equiv.sum_comp (appendFinEquiv r s), Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
      have ha (f₂ : Fin s → C) : appendFinEquiv r s (f₁, f₂) ⟨r, by omega⟩ =
          f₁ ⟨r, Nat.lt_succ_self r⟩ := Fin.append_left f₁ f₂ ⟨r, Nat.lt_succ_self r⟩
      by_cases hf₁ : f₁ ⟨r, Nat.lt_succ_self r⟩ = i
      · simp only [hf₁, ↓reduceIte, S2, Finset.mul_sum]; refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
        simp only [ha f₂, hf₁, ↓reduceIte]
        exact (rawWalkWeight_split M r s f₁ f₂).trans (by rw [hf₁])
      · simp [hf₁, ha]
    let Φ₁ : ∀ n : ℕ, Fin (n + 1) → ℝ := fun n t ↦
      ∑ f : Fin (n + 1) → C, if f t = i then rawWalkWeight M ⟨n, f⟩ else 0
    rw [show (∑ k : Fin N, ∑ t : Fin (k.1 + 1), Φ₁ k.1 t) =
        ∑ k : Fin N, ∑ t : Fin (k.1 + 1), F1 i t.1 * S2 i (k.1 - t.1) from
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        rw [sum_fin_at_eq (Nat.add_sub_cancel' (Nat.le_of_lt_succ t.isLt)) t rfl Φ₁]
        exact hfac1 t.1 (k.1 - t.1),
      sum_fin_pair_split N (fun r s ↦ F1 i r * S2 i s) fun r s hrs ↦ by
        dsimp only [F1, S2]; rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun f₁ _ ↦ ?_
        split_ifs with hf₁
        · rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun f₂ _ ↦ ?_
          simpa [hf₁] using hzero_len hrs f₁ f₂
        · exact zero_mul _]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_suffixWeight_eq_one_of_isAcyclic hstoch hacyc i, mul_one]
  refine ⟨fun y ↦ ?_, fun i y ↦ ?_⟩
  · cases y with
    | none => simp [hstar, distPairFreq_def, not_hasAdj_none_none]
    | some j =>
      rw [distPairFreq_def]; simp_rw [hasAdj_none_some_iff, hν, show ∀ σ : NonemptyBallot C,
        (σ.1.head? = some j) ↔ (rawWalkOfBallot σ).2 0 = j from fun σ ↦ by
          have hpos := List.length_pos_iff.mpr σ.2.2
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, rawWalkOfBallot_snd]; simp]
      rw [sum_ballots_eq_sum_range_walks (fun k f ↦ if f 0 = j then rawWalkWeight M ⟨k, f⟩ else 0)
        (fun k f hnd ↦ by simp [hzero k f hnd])]
      have hk_eq (k : Fin N) : (∑ f : Fin (k.1 + 1) → C, if f 0 = j then
          rawWalkWeight M ⟨k.1, f⟩ else 0) = M none (some j) * S2 j k.1 := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k.1 + 1) ↦ C)), Fintype.sum_prod_type,
          Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · simp only [Fin.consEquiv_apply, Fin.cons_zero, ↓reduceIte, rawWalkWeight_cons,
            ← Finset.mul_sum]; rfl
        · intro c _ hcj; exact Finset.sum_eq_zero fun g _ ↦ by simp [hcj]
      simp_rw [hk_eq, ← Finset.mul_sum]
      rw [sum_suffixWeight_eq_one_of_isAcyclic hstoch hacyc j, mul_one]
  · rw [hment_eq i]; cases y with
    | none =>
      rw [distPairFreq_def]; simp_rw [hasAdj_some_none_iff, hν, show ∀ σ : NonemptyBallot C,
        (σ.1.getLast? = some i) ↔
          (rawWalkOfBallot σ).2 ⟨(rawWalkOfBallot σ).1, Nat.lt_succ_self _⟩ = i from fun σ ↦ by
            have hpos := List.length_pos_iff.mpr σ.2.2
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
            simp [rawWalkOfBallot_snd, rawWalkOfBallot_fst]]
      rw [sum_ballots_eq_sum_range_walks (fun k f ↦ if f ⟨k, Nat.lt_succ_self k⟩ = i then
          rawWalkWeight M ⟨k, f⟩ else 0) (fun k f hnd ↦ by simp [hzero k f hnd])]
      simp only [F1, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun f₁ _ ↦ by
          split_ifs with hf₁ <;> simp [rawWalkWeight_def, openWalkWeight_def, hf₁]
    | some j =>
      rw [distPairFreq_def]
      simp_rw [show ∀ σ : NonemptyBallot C,
          (if HasAdj σ (some i) (some j) then (genBallotDist R M σ).toReal else 0) =
            (∑ t : Fin (rawWalkOfBallot σ).1,
              if (rawWalkOfBallot σ).2 t.castSucc = i ∧ (rawWalkOfBallot σ).2 t.succ = j
              then 1 else 0) * rawWalkWeight M (rawWalkOfBallot σ) from fun σ ↦ by
        rw [hν σ, ← indicator_adj_of_nodup σ i j]; split_ifs <;> simp]
      rw [sum_ballots_eq_sum_range_walks (fun k f ↦
          (∑ t : Fin k, if f t.castSucc = i ∧ f t.succ = j then 1 else 0) *
            rawWalkWeight M ⟨k, f⟩) (fun k f hnd ↦ by rw [hzero k f hnd, mul_zero])]
      simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      conv_lhs => enter [2, k]; rw [Finset.sum_comm]
      have hfac2 (r s : ℕ) : (∑ f : Fin (r + (s + 1) + 1) → C,
            if f ⟨r, by omega⟩ = i ∧ f ⟨r + 1, by omega⟩ = j
            then rawWalkWeight M ⟨r + (s + 1), f⟩ else 0) =
          F1 i r * M (some i) (some j) * S2 j s := by
        rw [← Equiv.sum_comp (appendFinEquiv r (s + 1)), Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) ↦ C)),
          Fintype.sum_prod_type]
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
        have hr1 (f₂ : Fin (s + 1) → C) : appendFinEquiv r (s + 1) (f₁, f₂) ⟨r, by omega⟩ =
            f₁ ⟨r, Nat.lt_succ_self r⟩ := Fin.append_left f₁ f₂ ⟨r, Nat.lt_succ_self r⟩
        have hr2 (c : C) (g : Fin s → C) :
            appendFinEquiv r (s + 1) (f₁, Fin.cons c g) ⟨r + 1, by omega⟩ = c :=
          (congrArg (Fin.append f₁ (Fin.cons c g)) (Fin.ext rfl)).trans
            (Fin.append_right f₁ (Fin.cons c g) 0)
        by_cases hf₁ : f₁ ⟨r, Nat.lt_succ_self r⟩ = i
        · simp only [hf₁, ↓reduceIte]; rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · dsimp only [S2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
            simp only [Fin.consEquiv_apply, hr1, hr2, hf₁, and_self, ↓reduceIte]
            exact (rawWalkWeight_split M r (s + 1) f₁ (Fin.cons j g)).trans
              (by rw [hf₁, suffixWeight_cons, mul_assoc])
          · intro c _ hcj; exact Finset.sum_eq_zero fun g _ ↦ by simp [hr2, hcj]
        · simp [hf₁, hr1]
      let G2 : ℕ → ℕ → ℝ := fun r s ↦ match s with
        | 0 => 0 | s' + 1 => F1 i r * M (some i) (some j) * S2 j s'
      have hG2_zero (r s' : ℕ) (hrs : N ≤ r + (s' + 1)) :
          F1 i r * M (some i) (some j) * S2 j s' = 0 := by
        dsimp only [F1, S2]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_eq_zero fun f₁ _ ↦ ?_; split_ifs with hf₁
        · rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun g _ ↦ ?_
          have h0 := hzero_len hrs f₁ (Fin.cons j g); rw [hf₁, suffixWeight_cons] at h0; linarith
        · simp
      let Φ₂ : ∀ n : ℕ, Fin n → ℝ := fun n t ↦ ∑ f : Fin (n + 1) → C,
        if f t.castSucc = i ∧ f t.succ = j then rawWalkWeight M ⟨n, f⟩ else 0
      rw [show (∑ k : Fin N, ∑ t : Fin k.1, Φ₂ k.1 t) =
          ∑ k : Fin N, ∑ t : Fin (k.1 + 1), G2 t.1 (k.1 - t.1) from
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, Nat.sub_self, Fin.val_castSucc]
          rw [show G2 k.1 0 = 0 from rfl, add_zero]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [sum_fin_step_eq (by omega : t.1 + (k.1 - t.1 - 1 + 1) = k.1) t rfl Φ₂]
          dsimp only [Φ₂]; simp only [Fin.castSucc_mk, Fin.succ_mk, hfac2 t.1 (k.1 - t.1 - 1)]
          cases hsub : k.1 - t.1 with | zero => omega | succ s' => simp [G2],
        sum_fin_pair_split N G2 fun r s hrs ↦ by
          cases s with | zero => rfl | succ s' => exact hG2_zero r s' hrs]
      have hG2_sum (r : Fin N) : (∑ s : Fin N, G2 r.1 s.1) =
          F1 i r.1 * M (some i) (some j) * ∑ s' : Fin N, S2 j s'.1 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := C)).ne'
        rw [sum_fin_succ_eq_sum_fin Fintype.card_pos (G2 r.1) rfl
          (by rw [hm]; exact hG2_zero r.1 m (by omega))]
        dsimp only [G2]; simp_rw [← Finset.mul_sum]; rfl
      simp_rw [hG2_sum, ← Finset.sum_mul]; dsimp only [S2]
      rw [sum_suffixWeight_eq_one_of_isAcyclic hstoch hacyc j, mul_one]

private lemma distSuccessionMatrix_genBallotDist_eq_of_isAcyclic
    [Fintype C] [DecidableEq C] [Nonempty C] {R : GenerationRule} (hR : IsWalkRule R)
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (hacyc : IsAcyclicMatrix M)
    (hment : HasPositiveMentions (genBallotDist R M)) :
    distSuccessionMatrix (genBallotDist R M) = M := by
  have hpairs := distPairFreq_genBallotDist_eq_of_isAcyclic hR hstoch hstar hacyc
  have hment' := (hasPositiveMentions_iff _).mp hment
  ext x y; rw [distSuccessionMatrix_apply]; cases x with
  | none => rw [distExtMentionFreq_none, div_one, hpairs.1 y]
  | some i => rw [distExtMentionFreq_some, hpairs.2 i y, mul_div_cancel_left₀ _ (hment' i).ne']

/-- **Proposition `prop:fixed`** (Appendix D): for any walk rule `R` and any row-stochastic
two-sided matrix `M` with `M none none = 0`, `iterateSuccession R M = M` iff `M` is acyclic. -/
theorem iterateSuccession_eq_self_iff_isAcyclic [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R) {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hstar : M none none = 0) :
    iterateSuccession R M = M ↔ IsAcyclicMatrix M := by
  refine ⟨fun hfix ↦ ?_, fun hacyc ↦ ?_⟩
  · rw [isAcyclicMatrix_iff, hasCandidateCycle_iff]; rintro ⟨i, hcyci⟩
    have hlt := (iteration_invariants_and_monotonicity hR hstoch htwo hstar).2.2.2.2.2 i hcyci
    rw [hfix] at hlt; exact lt_irrefl _ hlt
  · rw [iterateSuccession_def]
    exact distSuccessionMatrix_genBallotDist_eq_of_isAcyclic hR hstoch hstar hacyc
      (hasPositiveMentions_genBallotDist (isWalkRule_ne_maxEntropy hR) hstoch htwo hstar)

private def walkProd (M : Matrix (Option C) (Option C) ℝ) (x : Option C) : List C → ℝ
  | [] => M x none
  | y :: ys => M x (some y) * walkProd M (some y) ys

private lemma walkProd_ofFn (M : Matrix (Option C) (Option C) ℝ) :
    ∀ (x : Option C) (k : ℕ) (f : Fin (k + 1) → C), walkProd M x (List.ofFn f) =
      M x (some (f 0)) * (∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ))) *
        M (some (f ⟨k, Nat.lt_succ_self k⟩)) none
  | _, 0, _ => by simp [walkProd]
  | x, k + 1, f => by
    rw [List.ofFn_succ, walkProd, walkProd_ofFn M (some (f 0)) k (fun i ↦ f i.succ),
      Fin.prod_univ_succ]
    simp only [Fin.castSucc_succ, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
        (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) from Fin.ext rfl]; ring

private lemma walkProd_eq_rawWalkWeight (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) : walkProd M none σ.1 = rawWalkWeight M (rawWalkOfBallot σ) := by
  rw [← toList_rawWalkOfBallot σ, RawWalk.toList_def, walkProd_ofFn, rawWalkWeight_def]

private lemma walkProd_pos_of_adj {M : Matrix (Option C) (Option C) ℝ} (x : Option C) :
    ∀ (l : List C), l ≠ [] →
      (∀ p ∈ (x :: l.map some ++ [none]).zip (l.map some ++ [none]), 0 < M p.1 p.2) →
      0 < walkProd M x l
  | [], h, _ => absurd rfl h
  | [a], _, h => mul_pos (h (x, some a) (by simp)) (h (some a, none) (by simp))
  | a :: b :: t, _, h => mul_pos (h (x, some a) (by simp)) (walkProd_pos_of_adj (some a) (b :: t)
      (List.cons_ne_nil b t) fun p hp ↦ h p (List.mem_cons_of_mem _ hp))

private lemma walkProd_ne_zero_props {M : Matrix (Option C) (Option C) ℝ} {x : Option C} :
    ∀ {l : List C}, l ≠ [] → walkProd M x l ≠ 0 →
      (∃ a, l.head? = some a ∧ M x (some a) ≠ 0) ∧
      l.IsChain (fun a b ↦ M (some a) (some b) ≠ 0) ∧
      (∃ b, l.getLast? = some b ∧ M (some b) none ≠ 0)
  | [], h, _ => absurd rfl h
  | [a], _, hw => by
    simp only [walkProd, mul_ne_zero_iff] at hw
    exact ⟨⟨a, rfl, hw.1⟩, List.isChain_singleton a, ⟨a, rfl, hw.2⟩⟩
  | a :: b :: t, _, hw => by
    rw [walkProd, mul_ne_zero_iff] at hw
    obtain ⟨⟨_, hhd, h2⟩, hc, hlt⟩ := walkProd_ne_zero_props (List.cons_ne_nil b t) hw.2
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    exact ⟨⟨a, rfl, hw.1⟩, List.isChain_cons_cons.mpr ⟨h2, hc⟩, hlt⟩

private lemma hasPositiveMentions_genBallotDist_of_distSuccessionMatrix
    [Fintype C] [DecidableEq C] [Nonempty C] {R : GenerationRule} (hR : IsWalkRule R)
    {ν : BallotDist C} (hment : HasPositiveMentions ν)
    (hacyc : IsAcyclicMatrix (distSuccessionMatrix ν)) :
    HasPositiveMentions (genBallotDist R (distSuccessionMatrix ν)) := by
  let M := distSuccessionMatrix ν; have hstoch := isStochasticMatrix_distSuccessionMatrix hment
  have hstar : M none none = 0 := distSuccessionMatrix_diag ν none
  have hment' := (hasPositiveMentions_iff ν).mp hment; rw [hasPositiveMentions_iff]; intro i
  obtain ⟨σ, hi, hσ_pos⟩ : ∃ σ : NonemptyBallot C, i ∈ σ.1 ∧ 0 < (ν σ).toReal := by
    by_contra hall; push Not at hall; linarith [hment' i, show distMentionFreq ν i = 0 from
      distMentionFreq_def ν i ▸ Finset.sum_eq_zero fun σ _ ↦ by
        by_cases hm : i ∈ σ.1
        · simp [hm, le_antisymm (hall σ hm) ENNReal.toReal_nonneg]
        · simp [hm]]
  have hM_pos (x y : Option C) (hadj : HasAdj σ x y) : 0 < M x y := by
    have hp : 0 < distPairFreq ν x y := lt_of_lt_of_le hσ_pos (by
      rw [distPairFreq_def]; exact ite_nonneg_le_sum (fun τ : NonemptyBallot C ↦ HasAdj τ x y)
        (fun τ ↦ (ν τ).toReal) (fun _ ↦ ENNReal.toReal_nonneg) hadj)
    dsimp only [M]; rw [distSuccessionMatrix_apply]; cases x with
    | none => rw [distExtMentionFreq_none, div_one]; exact hp
    | some a => rw [distExtMentionFreq_some]; exact div_pos hp (hment' a)
  have hgen_pos : 0 < (genBallotDist R M σ).toReal := by
    rw [genBallotDist_eq_of_isAcyclic hR hstoch hstar hacyc σ, ← walkProd_eq_rawWalkWeight]
    exact walkProd_pos_of_adj none σ.1 σ.2.2 fun p hp ↦
      hM_pos p.1 p.2 (by rwa [hasAdj_iff, extendedWalk_def])
  rw [distMentionFreq_def]
  exact lt_of_lt_of_le hgen_pos (ite_nonneg_le_sum (fun τ : NonemptyBallot C ↦ i ∈ τ.1)
    (fun τ ↦ (genBallotDist R M τ).toReal) (fun _ ↦ ENNReal.toReal_nonneg) hi)

/-- **One-step fixation of ordered distributions** (Appendix D): if `ν` is an ordered ballot
distribution with positive mentions, then `genBallotDist R (distSuccessionMatrix ν)` is fixed
under iteration (`IsFixedDist R`). -/
theorem isFixedDist_gen_of_isOrderedDist [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R)
    {ν : BallotDist C} (hment : HasPositiveMentions ν) (hord : IsOrderedDist ν) :
    IsFixedDist R (genBallotDist R (distSuccessionMatrix ν)) := by
  have hacyc := (isOrderedDist_iff_isAcyclicMatrix_distSuccession hment).mp hord
  rw [isFixedDist_iff, distSuccessionMatrix_genBallotDist_eq_of_isAcyclic hR
    (isStochasticMatrix_distSuccessionMatrix hment) (distSuccessionMatrix_diag ν none) hacyc
    (hasPositiveMentions_genBallotDist_of_distSuccessionMatrix hR hment hacyc)]

end InvariantsAndFixedPoints

section DelayExample

private def b5_2 : NonemptyBallot (Fin 5) := ⟨[2], by decide, by decide⟩
private def b5_012 : NonemptyBallot (Fin 5) := ⟨[0, 1, 2], by decide, by decide⟩
private def b5_01234 : NonemptyBallot (Fin 5) := ⟨[0, 1, 2, 3, 4], by decide, by decide⟩

/-- The 5-candidate ordered ballot distribution assigning probability `1/2` to the bullet vote
`(2)` and `1/2` to the complete ballot `(0, 1, 2, 3, 4)` (Example `Ex:delay`). -/
noncomputable def delayBallotDist : BallotDist (Fin 5) :=
  PMF.ofFintype (fun σ : NonemptyBallot (Fin 5) ↦
    if σ = b5_2 ∨ σ = b5_01234 then (1 / 2 : ℝ≥0∞) else 0) (by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b5_2),
        Finset.sum_eq_single_of_mem b5_01234 (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)
          fun σ hm h0 ↦ by simp [(Finset.mem_erase.mp hm).1, h0]]
      simp only [true_or, or_true, ↓reduceIte]; exact ENNReal.add_halves 1)

/-- Explicit real-valued probability formula for `delayBallotDist`. -/
lemma delayBallotDist_toReal (σ : NonemptyBallot (Fin 5)) :
    (delayBallotDist σ).toReal =
      if σ.1 = [2] ∨ σ.1 = [0, 1, 2, 3, 4] then (1 / 2 : ℝ) else 0 := by
  simp only [delayBallotDist, PMF.ofFintype_apply, show (σ = b5_2 ∨ σ = b5_01234) ↔
    (σ.1 = [2] ∨ σ.1 = [0, 1, 2, 3, 4]) from by simp [Subtype.ext_iff, b5_2, b5_01234]]
  split_ifs <;> norm_num

private lemma sum_delayBallotDist_if (P : NonemptyBallot (Fin 5) → Prop) [DecidablePred P] :
    (∑ σ : NonemptyBallot (Fin 5), if P σ then (delayBallotDist σ).toReal else 0) =
      (if P b5_2 then (1 / 2 : ℝ) else 0) + (if P b5_01234 then (1 / 2 : ℝ) else 0) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b5_2)]; congr 1
  · simp [delayBallotDist_toReal, b5_2]
  · rw [Finset.sum_eq_single_of_mem b5_01234 (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)
      fun σ hm h0 ↦ by simp [delayBallotDist_toReal,
        show σ.1 ≠ [2] from fun h ↦ (Finset.mem_erase.mp hm).1 (Subtype.ext h),
        show σ.1 ≠ [0, 1, 2, 3, 4] from fun h ↦ h0 (Subtype.ext h)]]
    simp [delayBallotDist_toReal, b5_01234]

private lemma delay_distSuccessionMatrix_entries :
    let M := distSuccessionMatrix delayBallotDist
    M none (some 0) = 1 / 2 ∧ M none (some 2) = 1 / 2 ∧
    M (some 0) (some 1) = 1 ∧ M (some 1) (some 2) = 1 ∧
    M (some 2) none = 1 / 2 ∧ M (some 2) (some 3) = 1 / 2 ∧
    M (some 3) (some 4) = 1 ∧ M (some 4) none = 1 ∧
    (∀ x : Fin 5, M none (some x) ≠ 0 → x = 0 ∨ x = 2) ∧
    (∀ x : Fin 5, M (some x) none ≠ 0 → x = 2 ∨ x = 4) ∧
    (∀ i j : Fin 5, M (some i) (some j) ≠ 0 → j.1 = i.1 + 1) := by
  have hm : distMentionFreq delayBallotDist 0 = 1 / 2 ∧
      distMentionFreq delayBallotDist 1 = 1 / 2 ∧ distMentionFreq delayBallotDist 2 = 1 ∧
      distMentionFreq delayBallotDist 3 = 1 / 2 ∧ distMentionFreq delayBallotDist 4 = 1 / 2 := by
    simp only [distMentionFreq_def, sum_delayBallotDist_if, b5_2, b5_01234]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hpair (x y : Option (Fin 5)) : distPairFreq delayBallotDist x y =
      (if (x, y) ∈ (extendedWalk b5_2).zip (extendedWalk b5_2).tail then (1 / 2 : ℝ) else 0) +
      (if (x, y) ∈ (extendedWalk b5_01234).zip (extendedWalk b5_01234).tail
        then (1 / 2 : ℝ) else 0) := by
    rw [distPairFreq_def, sum_delayBallotDist_if]; simp only [hasAdj_iff]
  simp only [distSuccessionMatrix_apply, distExtMentionFreq_none, distExtMentionFreq_some,
    div_one, hpair, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, extendedWalk_def, b5_2,
    b5_01234]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun x hx ↦ by fin_cases x <;> simp_all,
    fun x hx ↦ by fin_cases x <;> simp_all,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

private lemma list_step_succ_classify (l : List (Fin 5)) (hne : l ≠ [])
    (hhd : l.head? = some 0 ∨ l.head? = some 2) (hlt : l.getLast? = some 2 ∨ l.getLast? = some 4)
    (hc : l.IsChain (fun a b : Fin 5 ↦ b.1 = a.1 + 1)) :
    l = [2] ∨ l = [0, 1, 2] ∨ l = [2, 3, 4] ∨ l = [0, 1, 2, 3, 4] := by
  have hpos := List.length_pos_iff.mpr hne
  have hidx : ∀ k (hk : k < l.length), (l[k]).1 = (l[0]).1 + k := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have := (List.isChain_iff_getElem.mp hc) k hk; have := ih (by omega); omega
  have h0 : l[0] = 0 ∨ l[0] = 2 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hhd; simpa using hhd
  have hl : l[l.length - 1] = 2 ∨ l[l.length - 1] = 4 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlt; simpa using hlt
  have hlast := hidx (l.length - 1) (by omega)
  have mk (v : List (Fin 5)) (hv : v.length = l.length)
      (hvs : ∀ k : Fin v.length, (v[k.1]).1 = (l[0]).1 + k.1) : l = v :=
    List.ext_getElem hv.symm fun k hk _ ↦ Fin.ext ((hidx k hk).trans (hvs ⟨k, hv.symm ▸ hk⟩).symm)
  rcases h0 with ha | ha <;> rcases hl with hb | hb <;> simp [ha, hb] at hlast
  · exact Or.inr (Or.inl (mk [0, 1, 2] (by simp; omega) fun k ↦ by fin_cases k <;> simp [ha]))
  · exact Or.inr (Or.inr (Or.inr (mk [0, 1, 2, 3, 4] (by simp; omega) fun k ↦ by
      fin_cases k <;> simp [ha])))
  · exact Or.inl (mk [2] (by simp; omega) fun k ↦ by fin_cases k; simp [ha])
  · exact Or.inr (Or.inr (Or.inl (mk [2, 3, 4] (by simp; omega) fun k ↦ by
      fin_cases k <;> simp [ha])))

/-- **Example `Ex:delay`** (Appendix D): `delayBallotDist` has positive mentions and is ordered,
yet for every walk rule `R`, `genBallotDist R (distSuccessionMatrix delayBallotDist)` differs from
`delayBallotDist` (taking weight `1/4` on `[2]`, `[0, 1, 2]`, `[2, 3, 4]`, `[0, 1, 2, 3, 4]` and
`0` elsewhere) and is fixed under iteration. -/
theorem orderedDist_delay_example :
    HasPositiveMentions delayBallotDist ∧
    IsOrderedDist delayBallotDist ∧
    ∀ {R : GenerationRule}, IsWalkRule R →
      genBallotDist R (distSuccessionMatrix delayBallotDist) ≠ delayBallotDist ∧
      ¬ IsFixedDist R delayBallotDist ∧
      (∀ σ : NonemptyBallot (Fin 5),
        (genBallotDist R (distSuccessionMatrix delayBallotDist) σ).toReal =
          if σ.1 = [2] ∨ σ.1 = [0, 1, 2] ∨ σ.1 = [2, 3, 4] ∨ σ.1 = [0, 1, 2, 3, 4]
          then (1 / 4 : ℝ) else 0) ∧
      IsFixedDist R (genBallotDist R (distSuccessionMatrix delayBallotDist)) := by
  have hment : HasPositiveMentions delayBallotDist := by
    rw [hasPositiveMentions_iff]; intro i; rw [distMentionFreq_def, sum_delayBallotDist_if]
    have hi : i ∈ b5_01234.1 := by fin_cases i <;> decide
    simp only [hi, ↓reduceIte]
    linarith [show (0 : ℝ) ≤ if i ∈ b5_2.1 then 1 / 2 else 0 by split_ifs <;> norm_num]
  have hord : IsOrderedDist delayBallotDist := by
    rw [isOrderedDist_iff]; refine ⟨(· < ·), inferInstance, fun σ hσ ↦ ?_⟩
    have hpos := ENNReal.toReal_pos hσ.ne' (PMF.apply_ne_top _ _)
    rw [delayBallotDist_toReal] at hpos; split_ifs at hpos with hmem
    · rcases hmem with h | h <;> rw [h] <;> decide
    · simp at hpos
  have hstoch := isStochasticMatrix_distSuccessionMatrix hment
  have hstar := distSuccessionMatrix_diag delayBallotDist none
  have hacyc := (isOrderedDist_iff_isAcyclicMatrix_distSuccession hment).mp hord
  refine ⟨hment, hord, fun {R} hR ↦ ?_⟩
  have hval (σ : NonemptyBallot (Fin 5)) :
      (genBallotDist R (distSuccessionMatrix delayBallotDist) σ).toReal =
        if σ.1 = [2] ∨ σ.1 = [0, 1, 2] ∨ σ.1 = [2, 3, 4] ∨ σ.1 = [0, 1, 2, 3, 4]
        then (1 / 4 : ℝ) else 0 := by
    rw [genBallotDist_eq_of_isAcyclic hR hstoch hstar hacyc σ, ← walkProd_eq_rawWalkWeight]
    obtain ⟨hm0, hm2, hs01, hs12, hs2, hs23, hs34, hs4, ha, hb, hstep⟩ :=
      delay_distSuccessionMatrix_entries
    by_cases hcase : σ.1 = [2] ∨ σ.1 = [0, 1, 2] ∨ σ.1 = [2, 3, 4] ∨ σ.1 = [0, 1, 2, 3, 4]
    · simp only [hcase, ↓reduceIte]; rcases hcase with h | h | h | h <;> rw [h] <;>
        simp only [walkProd, hm0, hm2, hs01, hs12, hs2, hs23, hs34, hs4] <;> norm_num
    · simp only [hcase, ↓reduceIte]; by_contra hne
      obtain ⟨⟨a, hhd, ha0⟩, hc, ⟨b, hlt, hb0⟩⟩ := walkProd_ne_zero_props σ.2.2 hne
      exact hcase (list_step_succ_classify σ.1 σ.2.2
        (by rcases ha a ha0 with rfl | rfl <;> simp [hhd])
        (by rcases hb b hb0 with rfl | rfl <;> simp [hlt]) (hc.imp fun _ _ h ↦ hstep _ _ h))
  have hneq : genBallotDist R (distSuccessionMatrix delayBallotDist) ≠ delayBallotDist := by
    intro heq; have h1 := congrArg (fun ν : BallotDist (Fin 5) ↦ (ν b5_012).toReal) heq
    rw [hval b5_012, delayBallotDist_toReal] at h1; simp [b5_012] at h1
  exact ⟨hneq, by rwa [isFixedDist_iff], hval, isFixedDist_gen_of_isOrderedDist hR hment hord⟩

end DelayExample

section ContinuityAndTerminateMonotone

variable {C : Type*}

/-- Uniform positive stopping-weight region `M̃_ε` of two-sided row-stochastic matrices with
`M none none = 0` and `M (some i) none ≥ ε` for every candidate `i` (Appendix D). -/
def stoppingLowerSet (C : Type*) [Fintype C] (ε : ℝ) :
    Set (Matrix (Option C) (Option C) ℝ) :=
  {M | ProbabilityTheory.IsStochasticMatrix M ∧ IsTwoSided M ∧ M none none = 0 ∧
    ∀ i : C, ε ≤ M (some i) none}

/-- Membership characterization for `stoppingLowerSet`. -/
@[simp]
lemma mem_stoppingLowerSet_iff [Fintype C] {ε : ℝ} {M : Matrix (Option C) (Option C) ℝ} :
    M ∈ stoppingLowerSet C ε ↔
      ProbabilityTheory.IsStochasticMatrix M ∧ IsTwoSided M ∧ M none none = 0 ∧
        ∀ i : C, ε ≤ M (some i) none :=
  Iff.rfl

private lemma continuous_matElem (x y : Option C) :
    Continuous (fun M : Matrix (Option C) (Option C) ℝ ↦ M x y) :=
  continuous_id.matrix_elem x y

private lemma continuous_rawWalkWeight (w : RawWalk C) :
    Continuous (fun M : Matrix (Option C) (Option C) ℝ ↦ rawWalkWeight M w) := by
  simp_rw [rawWalkWeight_def]; exact ((continuous_matElem _ _).mul
    (continuous_finsetProd _ fun _ _ ↦ continuous_matElem _ _)).mul (continuous_matElem _ _)

private lemma continuousOn_fiberProb [Fintype C] [DecidableEq C] [Nonempty C]
    {ε : ℝ} (hε : 0 < ε) (φ : RawWalk C → NonemptyBallot C) (σ : NonemptyBallot C) :
    ContinuousOn (fun M : Matrix (Option C) (Option C) ℝ ↦
        ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0) (stoppingLowerSet C ε) := by
  rcases Set.eq_empty_or_nonempty (stoppingLowerSet C ε) with hemp | ⟨M₀, hstoch₀, _, _, hε₀⟩
  · rw [hemp]; exact continuousOn_empty _
  · obtain ⟨i₀⟩ := ‹Nonempty C›
    have hε1 : ε ≤ 1 := by
      have hrow := hstoch₀.2 (some i₀); rw [Fintype.sum_option] at hrow
      linarith [hε₀ i₀, Fintype.sum_nonneg fun c ↦ hstoch₀.1 (some i₀) (some c)]
    let g : ℕ → Matrix (Option C) (Option C) ℝ → ℝ := fun k M ↦
      ∑ f : Fin (k + 1) → C, if φ ⟨k, f⟩ = σ then rawWalkWeight M ⟨k, f⟩ else 0
    refine (continuousOn_tsum (f := g) (fun k ↦ Continuous.continuousOn
        (continuous_finsetSum _ fun f _ ↦ by
          by_cases h : φ ⟨k, f⟩ = σ <;> simp [h, continuous_rawWalkWeight, continuous_const]))
      (summable_geometric_of_lt_one (sub_nonneg.mpr hε1) (by linarith)) fun k M hM ↦ by
        dsimp only [g]; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun f _ ↦ by
          split_ifs <;> [exact rawWalkWeight_nonneg hM.1.1 _; exact le_rfl])]
        exact (Finset.sum_le_sum fun f _ ↦ by
          split_ifs <;> [exact le_rfl; exact rawWalkWeight_nonneg hM.1.1 _]).trans
          (sum_rawWalkWeight_fixedLen_le hM.1 hM.2.2.2 k)).congr fun M hM ↦
      ((summable_rawWalkWeight_fiber hM.1 hM.2.1 φ σ).tsum_sigma'
        fun _ ↦ (hasSum_fintype _).summable).trans (tsum_congr fun k ↦ tsum_fintype _)

private lemma continuous_sarwAvailMass [Fintype C] [DecidableEq C] (x : Option C) (V : Finset C) :
    Continuous (fun M : Matrix (Option C) (Option C) ℝ ↦ sarwAvailMass M x V) := by
  simp_rw [sarwAvailMass_def]
  exact (continuous_matElem _ _).add (continuous_finsetSum _ fun _ _ ↦ continuous_matElem _ _)

private lemma sarwAvailMass_pos_on_lowerSet [Fintype C] [DecidableEq C] {ε : ℝ} (hε : 0 < ε)
    {M : Matrix (Option C) (Option C) ℝ} (hM : M ∈ stoppingLowerSet C ε)
    (x : Option C) (V : Finset C) (hx : (x = none ∧ V = ∅) ∨ ∃ i : C, x = some i) :
    0 < sarwAvailMass M x V := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨i, rfl⟩
  · have hrow := hM.1.2 none; rw [Fintype.sum_option, hM.2.2.1, zero_add] at hrow
    simp [sarwAvailMass_def, hM.2.2.1, hrow]
  · rw [sarwAvailMass_def]; linarith [hM.2.2.2 i,
      Finset.sum_nonneg (s := Finset.univ \ V) fun c _ ↦ hM.1.1 (some i) (some c)]

private lemma continuousOn_sarwAux [Fintype C] [DecidableEq C] {ε : ℝ} (hε : 0 < ε) :
    ∀ (l : List C) (x : Option C) (V : Finset C), ((x = none ∧ V = ∅) ∨ ∃ i : C, x = some i) →
      ContinuousOn (fun M : Matrix (Option C) (Option C) ℝ ↦ sarwAux M x V l)
        (stoppingLowerSet C ε)
  | [], x, V, hx => ((continuous_matElem x none).continuousOn.div
      (continuous_sarwAvailMass x V).continuousOn
      fun M hM ↦ (sarwAvailMass_pos_on_lowerSet hε hM x V hx).ne').congr fun M hM ↦ by
        simp [sarwAux_nil, (sarwAvailMass_pos_on_lowerSet hε hM x V hx).ne']
  | y :: ys, x, V, hx => by
    by_cases hy : y ∈ V
    · simp_rw [sarwAux_cons, ite_eq_left_iff.mpr fun h ↦ absurd hy h]; exact continuousOn_const
    · simp_rw [sarwAux_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      exact ((continuous_matElem x (some y)).continuousOn.div
        (continuous_sarwAvailMass x V).continuousOn
        fun M hM ↦ (sarwAvailMass_pos_on_lowerSet hε hM x V hx).ne').mul
        (continuousOn_sarwAux hε ys (some y) (insert y V) (Or.inr ⟨y, rfl⟩))

/-- **Continuity of `Φ_R` on uniform positive stopping-weight sets** (Appendix D): for every
walk rule `R` and every `ε > 0`, `iterateSuccession R` is continuous on `stoppingLowerSet C ε`. -/
theorem continuousOn_iterateSuccession [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (iterateSuccession R) (stoppingLowerSet C ε) := by
  have hprob (σ : NonemptyBallot C) : ContinuousOn
      (fun M : Matrix (Option C) (Option C) ℝ ↦ (genBallotDist R M σ).toReal)
      (stoppingLowerSet C ε) := by
    rcases (isWalkRule_iff R).mp hR with rfl | rfl | rfl | rfl
    · exact (continuousOn_fiberProb hε terminateWalk σ).congr fun M hM ↦ by
        rw [genBallotDist_terminate_toReal hM.1 hM.2.1 hM.2.2.1, terminateBallotProb_def]
    · exact (continuousOn_fiberProb hε keepFirstWalk σ).congr fun M hM ↦ by
        rw [genBallotDist_keepFirst_toReal hM.1 hM.2.1 hM.2.2.1, keepFirstBallotProb_def]
    · exact (continuousOn_fiberProb hε lerwWalk σ).congr fun M hM ↦ by
        rw [genBallotDist_lerw_toReal hM.1 hM.2.1 hM.2.2.1, lerwBallotProb_def]
    · exact (continuousOn_sarwAux hε σ.1 none ∅ (Or.inl ⟨rfl, rfl⟩)).congr fun M hM ↦ by
        rw [genBallotDist_sarw_toReal hM.1 hM.2.2.1, sarwBallotProb_def]
  rw [continuousOn_iff_continuous_domRestrict]; refine continuous_matrix fun x y ↦ ?_
  change Continuous ((stoppingLowerSet C ε).domRestrict (fun M ↦ iterateSuccession R M x y))
  rw [← continuousOn_iff_continuous_domRestrict]
  have hpair : ContinuousOn (fun M ↦ distPairFreq (genBallotDist R M) x y)
      (stoppingLowerSet C ε) := by
    simp_rw [distPairFreq_def]; exact continuousOn_finsetSum _ fun σ _ ↦ by
      split_ifs <;> [exact hprob σ; exact continuousOn_const]
  cases x with
  | none =>
    exact hpair.congr fun M _ ↦ by
      rw [iterateSuccession_def, distSuccessionMatrix_apply, distExtMentionFreq_none, div_one]
  | some i =>
    have hden : ContinuousOn (fun M ↦ distMentionFreq (genBallotDist R M) i)
        (stoppingLowerSet C ε) := by
      simp_rw [distMentionFreq_def]; exact continuousOn_finsetSum _ fun σ _ ↦ by
        split_ifs <;> [exact hprob σ; exact continuousOn_const]
    exact (hpair.div hden fun M hM ↦ ((hasPositiveMentions_iff _).mp
      (hasPositiveMentions_genBallotDist (isWalkRule_ne_maxEntropy hR) hM.1 hM.2.1
        hM.2.2.1) i).ne').congr fun M _ ↦ by
      simp only [Pi.div_apply, iterateSuccession_def, distSuccessionMatrix_apply,
        distExtMentionFreq_some]

private def listToRawWalk (l : List C) (hl : l ≠ []) : RawWalk C :=
  ⟨l.length - 1, fun t ↦ l[t.1]'(by have := List.length_pos_iff.mpr hl; omega)⟩

private lemma toList_listToRawWalk (l : List C) (hl : l ≠ []) : (listToRawWalk l hl).toList = l :=
  have := List.length_pos_iff.mpr hl
  RawWalk.toList_def _ ▸ List.ext_getElem (by simp [listToRawWalk]; omega)
    fun _ _ _ ↦ by rw [List.getElem_ofFn]; rfl

private lemma list_first_split_unique {α : Type*} {i : α} :
    ∀ {l₁ l₂ r₁ r₂ : List α}, i ∉ l₁ → i ∉ l₂ → l₁ ++ i :: r₁ = l₂ ++ i :: r₂ → l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => by simpa using h
  | [], _ :: _, _, _, _, h₂, h => by cases h; exact (h₂ (List.mem_cons_self ..)).elim
  | _ :: _, [], _, _, h₁, _, h => by cases h; exact (h₁ (List.mem_cons_self ..)).elim
  | a :: _, _ :: _, _, _, h₁, h₂, h => by
    rcases List.cons.inj h with ⟨rfl, ht⟩
    obtain ⟨hl, hr⟩ := list_first_split_unique (fun m ↦ h₁ (by simp [m]))
      (fun m ↦ h₂ (by simp [m])) ht; exact ⟨congrArg (a :: ·) hl, hr⟩

private lemma nodup_getLast?_eq_split {α : Type*} {q : List α} {i : α}
    (hnd : q.Nodup) (hq : q.getLast? = some i) : ∃ l, q = l ++ [i] ∧ i ∉ l ∧ q ≠ [] := by
  have hne : q ≠ [] := fun h ↦ by simp [h] at hq
  obtain ⟨l, a, hl⟩ := (List.eq_nil_or_concat q).resolve_left hne
  rw [List.concat_eq_append] at hl
  have hlast : q.getLast? = some a := by rw [hl, List.getLast?_append_of_ne_nil _ (by simp)]; simp
  rw [hq, Option.some.injEq] at hlast; subst hlast; rw [hl, List.nodup_append] at hnd
  exact ⟨l, hl, fun hm ↦ hnd.2.2 i hm i (List.mem_singleton_self i) rfl, hne⟩

private lemma terminatePrefixAux_seen_congr [DecidableEq C] {s₁ s₂ : List C}
    (hs : ∀ x : C, x ∈ s₁ ↔ x ∈ s₂) : ∀ l, terminatePrefixAux s₁ l = terminatePrefixAux s₂ l
  | [] => by simp
  | a :: t => by simp only [terminatePrefixAux_cons, hs a]; split_ifs <;> [rfl;
      exact congrArg (a :: ·) (terminatePrefixAux_seen_congr (fun x ↦ by simp [hs x]) t)]

private lemma terminatePrefixAux_append_of_nodup [DecidableEq C] :
    ∀ {q rest : List C}, q.Nodup → ∀ seen : List C, (∀ c ∈ q, c ∉ seen) →
      terminatePrefixAux seen (q ++ rest) = q ++ terminatePrefixAux (q ++ seen) rest
  | [], _, _, _, _ => by simp
  | x :: xs, rest, hq, seen, hdisj => by
    have hnd := List.nodup_cons.mp hq
    simp only [List.cons_append, terminatePrefixAux_cons, hdisj x (by simp), ↓reduceIte]
    rw [terminatePrefixAux_append_of_nodup hnd.2 (x :: seen) fun c hc hm ↦
      (List.mem_cons.mp hm).elim (fun h ↦ hnd.1 (h ▸ hc)) (hdisj c (by simp [hc]))]
    exact congrArg (x :: xs ++ ·) (terminatePrefixAux_seen_congr
      (fun y ↦ by simp only [List.mem_append, List.mem_cons]; tauto) rest)

private lemma terminatePrefixAux_isPrefix [DecidableEq C] (seen : List C) :
    ∀ l : List C, ∃ tail : List C, l = terminatePrefixAux seen l ++ tail
  | [] => ⟨[], by simp⟩
  | x :: xs => by
    simp only [terminatePrefixAux_cons]; split_ifs
    · exact ⟨x :: xs, by simp⟩
    · exact (terminatePrefixAux_isPrefix (x :: seen) xs).imp fun _ h ↦ by
        simpa [List.cons_append] using congrArg (x :: ·) h

private def splitAtFirst [DecidableEq C] (i : C) : List C → List C × List C
  | [] => ([], [])
  | x :: xs => if x = i then ([], xs) else let p := splitAtFirst i xs; (x :: p.1, p.2)

private lemma splitAtFirst_spec [DecidableEq C] (i : C) : ∀ l : List C, i ∈ l →
    l = (splitAtFirst i l).1 ++ i :: (splitAtFirst i l).2 ∧ i ∉ (splitAtFirst i l).1
  | [], hi => by simp at hi
  | x :: xs, hi => by
    simp only [splitAtFirst]; by_cases hx : x = i; · subst hx; simp
    simp only [hx, ↓reduceIte]
    obtain ⟨h1, h2⟩ := splitAtFirst_spec i xs ((List.mem_cons.mp hi).resolve_left (Ne.symm hx))
    exact ⟨by simpa [List.cons_append] using congrArg (x :: ·) h1, by simp [Ne.symm hx, h2]⟩

private lemma terminate_fiber_tsum_eq [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0)
    (P : NonemptyBallot C → Prop) [DecidablePred P] (Q : RawWalk C → Prop)
    (himp : ∀ w, P (terminateWalk w) → Q w) :
    (∑ σ : NonemptyBallot C, if P σ then (genBallotDist .terminate M σ).toReal else 0) =
      ∑' w : {w : RawWalk C // Q w},
        if P (terminateWalk w.1) then rawWalkWeight M w.1 else 0 := by
  classical
  simp_rw [genBallotDist_terminate_toReal hstoch htwo hstar, terminateBallotProb_def,
    show ∀ σ : NonemptyBallot C, (if P σ then ∑' w : RawWalk C, if terminateWalk w = σ then
      rawWalkWeight M w else 0 else 0) = ∑' w : RawWalk C, if P σ ∧ terminateWalk w = σ then
      rawWalkWeight M w else 0 from fun σ ↦ by by_cases hP : P σ <;> simp [hP]]
  rw [← Summable.tsum_finsetSum fun σ _ ↦ summable_ite_of_nonneg
    (summable_rawWalkWeight hstoch htwo) (rawWalkWeight_nonneg hstoch.1) _]
  refine (tsum_congr fun w ↦ ?_).trans (tsum_subtype {w : RawWalk C | Q w}
    (fun w ↦ if P (terminateWalk w) then rawWalkWeight M w else 0)).symm
  rw [Finset.sum_eq_single_of_mem (terminateWalk w) (Finset.mem_univ _)
    fun _ _ hne ↦ by simp [Ne.symm hne]]
  by_cases hQ : Q w
  · simp [hQ]
  · simp [hQ, show ¬ P (terminateWalk w) from fun hp ↦ hQ (himp w hp)]

private lemma summable_suffixWeight_sigma [Fintype C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (c : C) :
    Summable fun sg : Σ s : ℕ, Fin s → C ↦ suffixWeight M sg.1 c sg.2 := by
  have hsum_s : Summable fun s : ℕ ↦ ∑ g : Fin s → C, suffixWeight M s c g := by
    by_contra hnot; have h1 := tsum_sum_suffixWeight_eq_one hstoch htwo c
    rw [tsum_eq_zero_of_not_summable hnot] at h1; norm_num at h1
  exact (summable_sigma_of_nonneg (f := fun sg : Σ s : ℕ, Fin s → C ↦
    suffixWeight M sg.1 c sg.2) fun sg ↦ suffixWeight_nonneg hstoch.1 sg.1 c sg.2).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hsum_s⟩

/-- **Entrywise monotonicity of candidate transitions under `terminate`** (Appendix D): for any
row-stochastic two-sided matrix `M` with `M none none = 0` and any candidates `i, j`,
`iterateSuccession .terminate M (some i) (some j) ≤ M (some i) (some j)`. -/
theorem iterateSuccession_terminate_some_some_le [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hstar : M none none = 0) (i j : C) :
    iterateSuccession .terminate M (some i) (some j) ≤ M (some i) (some j) := by
  classical
  let ν := genBallotDist .terminate M; have htwo' := (isTwoSided_iff M).mp htwo
  have hment_pos : 0 < distMentionFreq ν i := (hasPositiveMentions_iff ν).mp
    (hasPositiveMentions_genBallotDist (by decide) hstoch htwo hstar) i
  have hmem_toList {w : RawWalk C} (hw : i ∈ (terminateWalk w).1) : i ∈ w.toList := by
    obtain ⟨tail, htail⟩ := terminatePrefixAux_isPrefix [] w.toList
    rw [htail, ← terminatePrefix_def, ← coe_terminateWalk w]; exact List.mem_append_left _ hw
  let P : RawWalk C → Prop := fun p ↦ p.toList.Nodup ∧ p.2 ⟨p.1, Nat.lt_succ_self p.1⟩ = i
  let e : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C) ≃
      {w : RawWalk C // i ∈ (terminateWalk w).1} :=
    { toFun := fun ⟨p, sg⟩ ↦ ⟨appendRawWalk p.1.1 sg.1 p.1.2 sg.2, by
        rw [coe_terminateWalk, appendRawWalk_toList, terminatePrefix_def, ← RawWalk.toList_def,
          terminatePrefixAux_append_of_nodup p.2.1 [] (by simp)]
        exact List.mem_append_left _ (List.mem_of_getLast? (toList_getLast?_eq_some p.2.2))⟩
      invFun := fun ⟨w, hw⟩ ↦
        let sp := splitAtFirst i w.toList
        have hP : P (listToRawWalk (sp.1 ++ [i]) (by simp)) := by
          obtain ⟨tail, htail⟩ := terminatePrefixAux_isPrefix [] w.toList
          have hsp := splitAtFirst_spec i w.toList (hmem_toList hw)
          have hnd := (terminateWalk w).2.1; rw [coe_terminateWalk, terminatePrefix_def] at hnd
          obtain ⟨a, b, hab⟩ := List.append_of_mem
            (by simpa [coe_terminateWalk, terminatePrefix_def] using hw)
          have heq : a ++ i :: (b ++ tail) = sp.1 ++ i :: sp.2 := by
            rw [← List.cons_append, ← List.append_assoc, ← hab, ← htail, hsp.1]
          have ha := (list_first_split_unique (fun hm ↦ (List.nodup_append.mp
            (hab ▸ hnd)).2.2 i hm i (List.mem_cons_self ..) rfl) hsp.2 heq).1
          rw [hab, ha, ← List.singleton_append, ← List.append_assoc] at hnd
          exact ⟨by simpa [toList_listToRawWalk] using (List.nodup_append.mp hnd).1,
            by simp [listToRawWalk]⟩
        (⟨listToRawWalk (sp.1 ++ [i]) (by simp), hP⟩, ⟨sp.2.length, fun t ↦ sp.2[t.1]⟩)
      left_inv := fun ⟨⟨p, hp⟩, ⟨s, g⟩⟩ ↦ by
        obtain ⟨pl, hpl, hpi, _⟩ := nodup_getLast?_eq_split hp.1 (toList_getLast?_eq_some hp.2)
        have hw0 : (appendRawWalk p.1 s p.2 g).toList = pl ++ i :: List.ofFn g := by
          rw [appendRawWalk_toList, ← RawWalk.toList_def, hpl, List.append_assoc]; rfl
        have hsp := splitAtFirst_spec i (appendRawWalk p.1 s p.2 g).toList (by rw [hw0]; simp)
        obtain ⟨h1, h2⟩ := list_first_split_unique hsp.2 hpi (hsp.1.symm.trans hw0)
        refine Prod.ext (Subtype.ext (rawWalk_eq_of_toList_eq (by
          rw [toList_listToRawWalk, h1, ← hpl])))
          (sigma_fin_eq (by rw [h2, List.length_ofFn]) fun n hn1 hn2 ↦ ?_)
        have hg := (List.ext_getElem_iff.mp h2).2 n hn1 (by simpa using hn2)
        rwa [List.getElem_ofFn] at hg
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (rawWalk_eq_of_toList_eq (by
        have hsp := splitAtFirst_spec i w.toList (hmem_toList hw)
        rw [appendRawWalk_toList, ← RawWalk.toList_def, toList_listToRawWalk,
          show List.ofFn (fun t : Fin _ ↦ (splitAtFirst i w.toList).2[t.1]) =
            (splitAtFirst i w.toList).2 from List.ext_getElem (by simp) fun _ _ _ ↦ by simp,
          List.append_assoc, List.singleton_append, ← hsp.1])) }
  have hsuff_sum := summable_suffixWeight_sigma hstoch htwo i
  have hsuff_one : (∑' sg : Σ s : ℕ, Fin s → C, suffixWeight M sg.1 i sg.2) = 1 := by
    rw [hsuff_sum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    simp only [tsum_fintype, tsum_sum_suffixWeight_eq_one hstoch htwo i]
  have he_w (x : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C)) : rawWalkWeight M (e x).1 =
      openWalkWeight M x.1.1.1 x.1.1.2 * suffixWeight M x.2.1 i x.2.2 := by
    rw [show (e x).1 = appendRawWalk x.1.1.1 x.2.1 x.1.1.2 x.2.2 from rfl,
      rawWalkWeight_appendRawWalk, x.1.2.2]
  have hsum_e : Summable fun x : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C) ↦
      rawWalkWeight M (e x).1 := (Equiv.summable_iff e).mpr
    ((summable_rawWalkWeight hstoch htwo).comp_injective Subtype.val_injective)
  have hsum_prod : Summable fun x : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C) ↦
      openWalkWeight M x.1.1.1 x.1.1.2 * suffixWeight M x.2.1 i x.2.2 := by
    simpa only [← he_w] using hsum_e
  let sg0 : Σ s : ℕ, Fin s → C := ⟨0, Fin.elim0⟩
  have hsum_open : Summable fun p : {p : RawWalk C // P p} ↦ openWalkWeight M p.1.1 p.1.2 := by
    simpa [Function.comp_def, sg0, suffixWeight_def, openSuffixWeight_def, (htwo'.2 i).ne'] using
      (hsum_prod.comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).1 :
        Function.Injective (·, sg0))).mul_right (M (some i) none)⁻¹
  have hden_eq : distMentionFreq ν i =
      ∑' p : {p : RawWalk C // P p}, openWalkWeight M p.1.1 p.1.2 := by
    rw [distMentionFreq_def, terminate_fiber_tsum_eq hstoch htwo hstar (fun σ ↦ i ∈ σ.1)
      (fun w : RawWalk C ↦ i ∈ (terminateWalk w).1) (fun _ h ↦ h), ← Equiv.tsum_eq e _]
    have hmem : ∀ c : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C),
        i ∈ (terminateWalk (e c).1).1 := fun c ↦ (e c).2
    simp only [hmem, ↓reduceIte, he_w]; rw [hsum_prod.tsum_prod]
    exact tsum_congr fun _ ↦ by dsimp only; rw [hsuff_sum.tsum_mul_left, hsuff_one, mul_one]
  let Q : (Σ s : ℕ, Fin s → C) → Prop := fun sg ↦ ∃ h : 0 < sg.1, sg.2 ⟨0, h⟩ = j
  have hsum_rhs : Summable fun x : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C) ↦
      if Q x.2 then openWalkWeight M x.1.1.1 x.1.1.2 * suffixWeight M x.2.1 i x.2.2 else 0 := by
    simp_rw [← he_w]
    exact summable_ite_of_nonneg hsum_e (fun x ↦ rawWalkWeight_nonneg hstoch.1 _) _
  have hnum_le : distPairFreq ν (some i) (some j) ≤
      ∑' x : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C),
        if Q x.2 then openWalkWeight M x.1.1.1 x.1.1.2 * suffixWeight M x.2.1 i x.2.2 else 0 := by
    rw [distPairFreq_def, terminate_fiber_tsum_eq hstoch htwo hstar
      (fun σ ↦ HasAdj σ (some i) (some j)) (fun w : RawWalk C ↦ i ∈ (terminateWalk w).1)
      (fun w hw ↦ by
        obtain ⟨_, _, h_eq⟩ := (hasAdj_some_some_iff (terminateWalk w) i j).mp hw
        rw [h_eq]; simp), ← Equiv.tsum_eq e _]
    refine (summable_ite_of_nonneg hsum_e
      (fun x ↦ rawWalkWeight_nonneg hstoch.1 _) _).tsum_le_tsum (fun ⟨p, sg⟩ ↦ ?_) hsum_rhs
    rw [← he_w (p, sg)]
    by_cases hadj : HasAdj (terminateWalk (e (p, sg)).1) (some i) (some j)
    · have hQ : Q sg := by
        obtain ⟨pl, hpl, hpi, _⟩ := nodup_getLast?_eq_split p.2.1 (toList_getLast?_eq_some p.2.2)
        have hwalk : (terminateWalk (e (p, sg)).1).1 =
            pl ++ i :: terminatePrefixAux p.1.toList (List.ofFn sg.2) := by
          change (terminateWalk (appendRawWalk p.1.1 sg.1 p.1.2 sg.2)).1 = _
          rw [coe_terminateWalk, appendRawWalk_toList, terminatePrefix_def, ← RawWalk.toList_def,
            terminatePrefixAux_append_of_nodup p.2.1 [] (by simp), List.append_nil, hpl,
            List.append_assoc]; rfl
        obtain ⟨l₁, l₂, hl⟩ := (hasAdj_some_some_iff _ i j).mp hadj
        have hnd := (terminateWalk (e (p, sg)).1).2.1; rw [hl, List.nodup_append] at hnd
        have hsp := (list_first_split_unique hpi (fun hm ↦ hnd.2.2 i hm i (List.mem_cons_self ..)
          rfl) (hwalk.symm.trans hl)).2
        rcases sg with ⟨_ | s', g⟩
        · rw [List.ofFn_zero, terminatePrefixAux_nil] at hsp; cases hsp
        · rw [List.ofFn_succ, terminatePrefixAux_cons] at hsp
          split_ifs at hsp; exact ⟨Nat.succ_pos s', (List.cons.inj hsp).1⟩
      simp [hadj, hQ]
    · by_cases hQ : Q sg <;> simp [hadj, hQ, rawWalkWeight_nonneg hstoch.1]
  have hQ_sum : Summable fun sg : Σ s : ℕ, Fin s → C ↦
      if Q sg then suffixWeight M sg.1 i sg.2 else 0 :=
    summable_ite_of_nonneg hsuff_sum (fun sg ↦ suffixWeight_nonneg hstoch.1 _ _ _) Q
  have hQ_tsum : (∑' sg : Σ s : ℕ, Fin s → C, if Q sg then suffixWeight M sg.1 i sg.2 else 0) =
      M (some i) (some j) := by
    let G : ℕ → ℝ := fun s ↦ ∑ g : Fin s → C, if Q ⟨s, g⟩ then suffixWeight M s i g else 0
    have hG_sum : Summable G := by simpa only [G, tsum_fintype] using hQ_sum.sigma
    rw [hQ_sum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    simp_rw [tsum_fintype]; change ∑' s : ℕ, G s = _
    rw [hG_sum.tsum_eq_zero_add, show G 0 = 0 by simp [G, Q], zero_add]
    have hG_succ (s' : ℕ) : G (s' + 1) =
        M (some i) (some j) * ∑ g' : Fin s' → C, suffixWeight M s' j g' := by
      dsimp only [G]; rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s' + 1) ↦ C)),
        Fintype.sum_prod_type, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp only [Fin.consEquiv_apply, Q, Nat.succ_pos, exists_true_left, Fin.zero_eta,
          Fin.cons_zero, ↓reduceIte, suffixWeight_cons, ← Finset.mul_sum]
      · intro c _ hcj; exact Finset.sum_eq_zero fun g' _ ↦ by
          simp [Q, Fin.consEquiv_apply, Fin.zero_eta, hcj]
    simp_rw [hG_succ]
    rw [((by simpa only [tsum_fintype] using (summable_suffixWeight_sigma hstoch htwo j).sigma :
      Summable fun s' : ℕ ↦ ∑ g' : Fin s' → C, suffixWeight M s' j g')).tsum_mul_left,
      tsum_sum_suffixWeight_eq_one hstoch htwo j, mul_one]
  rw [hsum_rhs.tsum_prod] at hnum_le
  have hinner (p : {p : RawWalk C // P p}) : (∑' sg : Σ s : ℕ, Fin s → C,
        if Q sg then openWalkWeight M p.1.1 p.1.2 * suffixWeight M sg.1 i sg.2 else 0) =
      openWalkWeight M p.1.1 p.1.2 * M (some i) (some j) := by
    rw [← hQ_tsum, ← hQ_sum.tsum_mul_left]; refine tsum_congr fun sg ↦ by split_ifs <;> simp
  simp_rw [hinner] at hnum_le; rw [hsum_open.tsum_mul_right, ← hden_eq] at hnum_le
  rw [iterateSuccession_def, distSuccessionMatrix_apply, distExtMentionFreq_some,
    div_le_iff₀ hment_pos]; linarith

end ContinuityAndTerminateMonotone

section OrbitLimitsAndMainTheorem

variable {C : Type*}

/-- A transition matrix `M` is a limit point of `u : ℕ → Matrix ...` if `M` is a cluster point
of `u` along `Filter.atTop` (`MapClusterPt`). -/
def IsOrbitLimitPoint (u : ℕ → Matrix (Option C) (Option C) ℝ)
    (M : Matrix (Option C) (Option C) ℝ) : Prop :=
  MapClusterPt M Filter.atTop u

/-- Characterization of `IsOrbitLimitPoint` in terms of `MapClusterPt`. -/
@[simp]
lemma isOrbitLimitPoint_def (u : ℕ → Matrix (Option C) (Option C) ℝ)
    (M : Matrix (Option C) (Option C) ℝ) :
    IsOrbitLimitPoint u M ↔ MapClusterPt M Filter.atTop u :=
  Iff.rfl

private lemma isOrbitLimitPoint_of_tendsto_comp {u : ℕ → Matrix (Option C) (Option C) ℝ}
    {φ : ℕ → ℕ} {M : Matrix (Option C) (Option C) ℝ}
    (hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds M)) : IsOrbitLimitPoint u M := by
  rw [isOrbitLimitPoint_def, mapClusterPt_iff_frequently]; intro s hs
  rw [Filter.frequently_atTop]; intro N; obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hlim hs)
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp (hφ_top (Filter.eventually_ge_atTop N))
  exact ⟨φ (max k₀ k₁), hk₁ _ (le_max_right _ _), hk₀ _ (le_max_left _ _)⟩

/-- Sequential characterization of `IsOrbitLimitPoint` for finite candidate sets. -/
lemma isOrbitLimitPoint_iff_exists_subseq [Finite C]
    (u : ℕ → Matrix (Option C) (Option C) ℝ) (M : Matrix (Option C) (Option C) ℝ) :
    IsOrbitLimitPoint u M ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds M) :=
  ⟨fun h ↦ let _ : FirstCountableTopology (Matrix (Option C) (Option C) ℝ) :=
      inferInstanceAs (FirstCountableTopology (Option C → Option C → ℝ))
    MapClusterPt.tendsto_subseq h,
    fun ⟨_, hφ_mono, hφ_lim⟩ ↦ isOrbitLimitPoint_of_tendsto_comp hφ_mono.tendsto_atTop hφ_lim⟩

private lemma isCompact_stochasticMatrixSet [Fintype C] :
    IsCompact {M : Matrix (Option C) (Option C) ℝ | ProbabilityTheory.IsStochasticMatrix M} :=
  IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := 1)).matrix (by
    rw [show {M : Matrix (Option C) (Option C) ℝ | ProbabilityTheory.IsStochasticMatrix M} =
        (⋂ x, ⋂ y, {M | 0 ≤ M x y}) ∩ (⋂ x, {M | ∑ y, M x y = 1}) by
      ext M; simp [ProbabilityTheory.isStochasticMatrix_iff]]
    exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le continuous_const
      (continuous_matElem x y)).inter (isClosed_iInter fun x ↦ isClosed_eq
        (continuous_finsetSum _ fun y _ ↦ continuous_matElem x y) continuous_const))
    fun M hM ↦ Set.mem_matrix.mpr fun x y ↦ ⟨hM.1 x y, by
      rw [← hM.2 x]; exact Finset.single_le_sum (fun z _ ↦ hM.1 x z) (Finset.mem_univ y)⟩

private lemma exists_orbitLimitPoint [Fintype C] {u : ℕ → Matrix (Option C) (Option C) ℝ}
    (hu : ∀ n, ProbabilityTheory.IsStochasticMatrix (u n)) : ∃ M, IsOrbitLimitPoint u M :=
  ⟨_, (isCompact_stochasticMatrixSet.exists_mapClusterPt
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hu))).choose_spec.2⟩

private lemma stochastic_limit_of_subseq [Fintype C]
    {u : ℕ → Matrix (Option C) (Option C) ℝ} {φ : ℕ → ℕ} {M_star : Matrix (Option C) (Option C) ℝ}
    (hφ_lim : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds M_star))
    (hstoch : ∀ n, ProbabilityTheory.IsStochasticMatrix (u n)) (hstar : ∀ n, u n none none = 0) :
    ProbabilityTheory.IsStochasticMatrix M_star ∧ M_star none none = 0 := by
  have helem (x y : Option C) : Filter.Tendsto (fun k ↦ u (φ k) x y) Filter.atTop
      (nhds (M_star x y)) := (continuous_matElem x y).continuousAt.tendsto.comp hφ_lim
  refine ⟨⟨fun x y ↦ ge_of_tendsto (helem x y) (Filter.Eventually.of_forall
      fun k ↦ (hstoch (φ k)).1 x y), fun x ↦ tendsto_nhds_unique ((tendsto_finsetSum _
        fun y _ ↦ helem x y).congr fun k ↦ (hstoch (φ k)).2 x) tendsto_const_nhds⟩,
    tendsto_nhds_unique ((helem none none).congr fun k ↦ hstar (φ k)) tendsto_const_nhds⟩

private lemma tendsto_comp_succ_of_monotone {f : ℕ → ℝ} (hmono : Monotone f)
    (hbdd : BddAbove (Set.range f)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℝ}
    (hlim : Filter.Tendsto (f ∘ φ) Filter.atTop (nhds a)) :
    Filter.Tendsto (fun k ↦ f (φ k + 1)) Filter.atTop (nhds a) := by
  have ht := tendsto_atTop_ciSup hmono hbdd
  rw [tendsto_nhds_unique hlim (ht.comp hφ.tendsto_atTop)]
  exact ht.comp ((Filter.tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)

private lemma stochastic_entry_le_one [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (x y : Option C) : M x y ≤ 1 := by
  rw [← hstoch.2 x]; exact Finset.single_le_sum (fun z _ ↦ hstoch.1 x z) (Finset.mem_univ y)

private lemma iterateSuccession_orbit_invariants [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R) {M₀ : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M₀) (htwo : IsTwoSided M₀)
    (hstar : M₀ none none = 0) (n : ℕ) :
    let M_seq : ℕ → Matrix (Option C) (Option C) ℝ := fun k ↦ (iterateSuccession R)^[k] M₀
    ProbabilityTheory.IsStochasticMatrix (M_seq n) ∧ IsTwoSided (M_seq n) ∧
    M_seq n none none = 0 ∧ (∀ y : Option C, M_seq n none y = M₀ none y) ∧
    (∀ i : C, stoppingWeight M₀ i ≤ stoppingWeight (M_seq n) i) := by
  induction n with
  | zero => exact ⟨hstoch, htwo, hstar, fun _ ↦ rfl, fun _ ↦ le_rfl⟩
  | succ n ih =>
    have hinv := iteration_invariants_and_monotonicity hR ih.1 ih.2.1 ih.2.2.1
    simp only [Function.iterate_succ_apply']
    exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun y ↦ (hinv.2.2.2.1 y).trans (ih.2.2.2.1 y),
      fun i ↦ (ih.2.2.2.2 i).trans (hinv.2.2.2.2.1 i)⟩

/-- **Entrywise monotonicity along `terminate` orbits** (Appendix D): along the orbit
`M_seq k := (iterateSuccession .terminate)^[k] M₀`, the `none` row is constant, stopping weights
`M_seq k (some i) none` are non-decreasing, and candidate-to-candidate transitions
`M_seq k (some i) (some j)` are non-increasing. -/
theorem iterateSuccession_terminate_orbit_monotone [Fintype C] [DecidableEq C] [Nonempty C]
    {M₀ : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M₀)
    (htwo : IsTwoSided M₀) (hstar : M₀ none none = 0) (n : ℕ) :
    let M_seq : ℕ → Matrix (Option C) (Option C) ℝ :=
      fun k ↦ (iterateSuccession .terminate)^[k] M₀
    (∀ y : Option C, M_seq (n + 1) none y = M_seq n none y) ∧
    (∀ i : C, M_seq n (some i) none ≤ M_seq (n + 1) (some i) none) ∧
    (∀ i j : C, M_seq (n + 1) (some i) (some j) ≤ M_seq n (some i) (some j)) := by
  have hterm : IsWalkRule .terminate := (isWalkRule_iff .terminate).mpr (Or.inl rfl)
  have hn := iterateSuccession_orbit_invariants hterm hstoch htwo hstar n
  have hinv := iteration_invariants_and_monotonicity hterm hn.1 hn.2.1 hn.2.2.1
  intro M_seq; dsimp only [M_seq]; rw [Function.iterate_succ_apply']
  exact ⟨hinv.2.2.2.1, fun i ↦ by simpa [stoppingWeight_eq] using hinv.2.2.2.2.1 i,
    iterateSuccession_terminate_some_some_le hn.1 hn.2.1 hn.2.2.1⟩

/-- **Proposition `prop:limits-acyclic`** (Appendix D): starting from any row-stochastic
two-sided matrix `M₀` with `M₀ none none = 0` under a walk rule `R`, the orbit remains two-sided,
row-stochastic, and zero-`none`-diagonal with constant `none` row and weakly increasing stopping
weights; it has a limit point; every limit point is two-sided, row-stochastic, acyclic, fixed by
`iterateSuccession R`, and induces an ordered distribution (so every supported profile is
ordered); and for `R = .terminate`, the full orbit converges to a unique limit. -/
theorem iteration_limitPoints_acyclic_and_terminate_unique
    [Fintype C] [DecidableEq C] [Nonempty C] {R : GenerationRule} (hR : IsWalkRule R)
    {M₀ : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M₀)
    (htwo : IsTwoSided M₀) (hstar : M₀ none none = 0) :
    let M_seq : ℕ → Matrix (Option C) (Option C) ℝ := fun n ↦ (iterateSuccession R)^[n] M₀
    (∀ n : ℕ, ProbabilityTheory.IsStochasticMatrix (M_seq n) ∧ IsTwoSided (M_seq n) ∧
      M_seq n none none = 0 ∧ (∀ y : Option C, M_seq n none y = M₀ none y) ∧
      (∀ i : C, stoppingWeight M₀ i ≤ stoppingWeight (M_seq n) i)) ∧
    (∃ M_star : Matrix (Option C) (Option C) ℝ, IsOrbitLimitPoint M_seq M_star) ∧
    (∀ M_star : Matrix (Option C) (Option C) ℝ, IsOrbitLimitPoint M_seq M_star →
      ProbabilityTheory.IsStochasticMatrix M_star ∧ IsTwoSided M_star ∧ M_star none none = 0 ∧
      (∀ y : Option C, M_star none y = M₀ none y) ∧ IsAcyclicMatrix M_star ∧
      iterateSuccession R M_star = M_star ∧ IsOrderedDist (genBallotDist R M_star) ∧
      (∀ P : Profile C, (∀ σ ∈ P, 0 < genBallotDist R M_star σ) → IsOrderedProfile P)) ∧
    (R = .terminate → ∃! M_star : Matrix (Option C) (Option C) ℝ,
      Filter.Tendsto M_seq Filter.atTop (nhds M_star)) := by
  let M_seq : ℕ → Matrix (Option C) (Option C) ℝ := fun n ↦ (iterateSuccession R)^[n] M₀
  have hstep := iterateSuccession_orbit_invariants hR hstoch htwo hstar
  have hsucc (n : ℕ) (i : C) : stoppingWeight (M_seq n) i ≤ stoppingWeight (M_seq (n + 1)) i := by
    simpa only [M_seq, Function.iterate_succ_apply'] using (iteration_invariants_and_monotonicity
      hR (hstep n).1 (hstep n).2.1 (hstep n).2.2.1).2.2.2.2.1 i
  obtain ⟨ε, hε0, _, hε_le⟩ := min_stopping_pos hstoch htwo
  have hmem_lower (n : ℕ) : M_seq n ∈ stoppingLowerSet C ε :=
    ⟨(hstep n).1, (hstep n).2.1, (hstep n).2.2.1,
      fun i ↦ (hε_le i).trans (by simpa [stoppingWeight_eq] using (hstep n).2.2.2.2 i)⟩
  refine ⟨hstep, exists_orbitLimitPoint fun n ↦ (hstep n).1, fun M_star hcl ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ_mono, hφ_lim⟩ := (isOrbitLimitPoint_iff_exists_subseq M_seq M_star).mp hcl
    obtain ⟨hstoch_star, hstar_star⟩ := stochastic_limit_of_subseq hφ_lim
      (fun n ↦ (hstep n).1) (fun n ↦ (hstep n).2.2.1)
    have hrow_star (y : Option C) : M_star none y = M₀ none y := tendsto_nhds_unique
      (((continuous_matElem none y).continuousAt.tendsto.comp hφ_lim).congr
        fun k ↦ (hstep (φ k)).2.2.2.1 y) tendsto_const_nhds
    have hstop_ge (i : C) : stoppingWeight M₀ i ≤ stoppingWeight M_star i := by
      simpa [stoppingWeight_eq] using ge_of_tendsto ((continuous_matElem (some i)
        none).continuousAt.tendsto.comp hφ_lim) (Filter.Eventually.of_forall fun k ↦ by
        simpa [stoppingWeight_eq] using (hstep (φ k)).2.2.2.2 i)
    have htwo_star : IsTwoSided M_star := by
      rw [isTwoSided_iff]; have hM₀ := (isTwoSided_iff M₀).mp htwo
      exact ⟨fun i ↦ by rw [hrow_star (some i)]; exact hM₀.1 i, fun i ↦
        lt_of_lt_of_le (hM₀.2 i) (by simpa [stoppingWeight_eq] using hstop_ge i)⟩
    have hstar_lower : M_star ∈ stoppingLowerSet C ε := ⟨hstoch_star, htwo_star, hstar_star,
      fun i ↦ (hε_le i).trans (by simpa [stoppingWeight_eq] using hstop_ge i)⟩
    have hacyc_star : IsAcyclicMatrix M_star := by
      by_contra hnot; rw [isAcyclicMatrix_iff, not_not, hasCandidateCycle_iff] at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      let S : Matrix (Option C) (Option C) ℝ → ℝ := fun M ↦ ∑ i : C, stoppingWeight M i
      have hS_cont : Continuous S := by
        simp_rw [S, stoppingWeight_eq]
        exact continuous_finsetSum _ fun i _ ↦ continuous_matElem (some i) none
      have hnext_lim : Filter.Tendsto (fun k ↦ M_seq (φ k + 1)) Filter.atTop
          (nhds (iterateSuccession R M_star)) := by
        simpa only [Function.comp_def, M_seq, Function.iterate_succ_apply'] using
          (continuousOn_iterateSuccession hR hε0 M_star hstar_lower).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
              (Filter.Eventually.of_forall fun k ↦ hmem_lower (φ k)))
      have hS_eq_next : S (iterateSuccession R M_star) = S M_star := tendsto_nhds_unique
        (hS_cont.continuousAt.tendsto.comp hnext_lim) (tendsto_comp_succ_of_monotone
          (monotone_nat_of_le_succ fun n ↦ Finset.sum_le_sum fun i _ ↦ hsucc n i)
          ⟨Fintype.card C, by
            rintro _ ⟨n, rfl⟩
            exact (Finset.sum_le_sum fun i _ ↦ (by
              simpa [stoppingWeight_eq] using stochastic_entry_le_one (hstep n).1 (some i) none :
                stoppingWeight (M_seq n) i ≤ 1)).trans (by simp)⟩
          hφ_mono (hS_cont.continuousAt.tendsto.comp hφ_lim))
      have hinv_star := iteration_invariants_and_monotonicity hR hstoch_star htwo_star hstar_star
      linarith [Finset.sum_lt_sum (fun i _ ↦ hinv_star.2.2.2.2.1 i)
        ⟨i₀, Finset.mem_univ i₀, hinv_star.2.2.2.2.2 i₀ hi₀⟩]
    have hdiag_star : ∀ x : Option C, M_star x x = 0
      | none => hstar_star
      | some c => le_antisymm (by
          by_contra! hpos; exact (isAcyclicMatrix_iff M_star).mp hacyc_star
            ((hasCandidateCycle_iff M_star).mpr ⟨c, (hasCandidateCycleThrough_iff M_star c).mpr
              ⟨0, fun _ ↦ c, rfl, fun t ↦ Fin.elim0 t, hpos⟩⟩)) (hstoch_star.1 _ _)
    have hord_star := (isAcyclicMatrix_iff_isOrderedDist_gen hR hstoch_star htwo_star
      hdiag_star).mp hacyc_star
    refine ⟨hstoch_star, htwo_star, hstar_star, hrow_star, hacyc_star,
      (iterateSuccession_eq_self_iff_isAcyclic hR hstoch_star htwo_star hstar_star).mpr
        hacyc_star, hord_star, fun P hP ↦ ?_⟩
    obtain ⟨r, hr_sto, hr_bal⟩ := (isOrderedDist_iff _).mp hord_star
    exact (isOrderedProfile_iff P).mpr ⟨r, hr_sto, fun σ hσ ↦ hr_bal σ (hP σ hσ)⟩
  · rintro rfl
    have hconv_entry : ∀ x y : Option C,
        ∃ a : ℝ, Filter.Tendsto (fun n ↦ M_seq n x y) Filter.atTop (nhds a)
      | none, y => ⟨M₀ none y, tendsto_const_nhds.congr fun n ↦ ((hstep n).2.2.2.1 y).symm⟩
      | some i, none => ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦
          (iterateSuccession_terminate_orbit_monotone hstoch htwo hstar n).2.1 i)
          ⟨1, by rintro _ ⟨n, rfl⟩; exact stochastic_entry_le_one (hstep n).1 (some i) none⟩⟩
      | some i, some j => ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦
          (iterateSuccession_terminate_orbit_monotone hstoch htwo hstar n).2.2 i j)
          ⟨0, by rintro _ ⟨n, rfl⟩; exact (hstep n).1.1 (some i) (some j)⟩⟩
    choose L hL using hconv_entry
    refine ⟨Matrix.of L, ?_, fun M' hM' ↦ tendsto_nhds_unique hM' ?_⟩
    all_goals exact tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ hL x y

/-- **Corollary `C:cyclicity`** (Appendix D): for any walk rule `R`, any row-stochastic two-sided
matrix `M₀` with `M₀ none none = 0`, and any `0 < α < 1`, the `α`-cyclicity along the orbit
converges to `0`. -/
theorem tendsto_cyclicity_orbit_zero [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R) {M₀ : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M₀) (htwo : IsTwoSided M₀)
    (hstar : M₀ none none = 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun n ↦ cyclicity ((iterateSuccession R)^[n] M₀) α)
      Filter.atTop (nhds 0) := by
  have hcyc_cont : ContinuousOn (fun M : Matrix (Option C) (Option C) ℝ ↦ cyclicity M α)
      {M | ProbabilityTheory.IsStochasticMatrix M} := by
    have hdet_cont : Continuous
        (fun M : Matrix (Option C) (Option C) ℝ ↦ Matrix.det (1 - α • candidateSubmatrix M)) :=
      Continuous.matrix_det (continuous_matrix fun i j ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, candidateSubmatrix_apply]
        exact continuous_const.sub (continuous_const.mul (continuous_matElem _ _)))
    exact (ContinuousOn.neg fun M hM ↦ (hdet_cont.continuousAt.log
      (det_one_sub_smul_candidateSubmatrix_pos hM hα0.le hα1).ne').continuousWithinAt).congr
      fun M hM ↦ cyclicity_eq_neg_log_det hM hα0.le hα1
  have horb := iteration_limitPoints_acyclic_and_terminate_unique hR hstoch htwo hstar
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let _ : FirstCountableTopology (Matrix (Option C) (Option C) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Option C → Option C → ℝ))
  obtain ⟨M_star, hM_mem, ms, hms_mono, hms_lim⟩ :=
    isCompact_stochasticMatrixSet.tendsto_subseq (fun k ↦ (horb.1 (ns k)).1)
  have hcl := isOrbitLimitPoint_of_tendsto_comp (hns.comp hms_mono.tendsto_atTop) hms_lim
  rw [← (cyclicity_eq_zero_iff_isAcyclic hM_mem hα0 hα1).mpr (horb.2.2.1 M_star hcl).2.2.2.2.1]
  exact ⟨ms, (hcyc_cont M_star hM_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hms_lim
      (Filter.Eventually.of_forall fun k ↦ (horb.1 (ns (ms k))).1))⟩

/-- **Theorem `thm:iteration`**: bundled main theorem for iteration dynamics under any walk rule
`R ∈ {.terminate, .keepFirst, .lerw, .sarw}` starting from a row-stochastic two-sided matrix `M`
with `M none none = 0`. -/
theorem iteration_dynamics_main [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : IsWalkRule R) {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hstar : M none none = 0) :
    (∀ y : Option C, iterateSuccession R M none y = M none y) ∧
    (∀ i : C, stoppingWeight M i ≤ stoppingWeight (iterateSuccession R M) i) ∧
    (∀ i : C, HasCandidateCycleThrough M i →
      stoppingWeight M i < stoppingWeight (iterateSuccession R M) i) ∧
    (iterateSuccession R M = M ↔ IsAcyclicMatrix M) ∧
    (∃ M_star : Matrix (Option C) (Option C) ℝ,
      IsOrbitLimitPoint (fun n ↦ (iterateSuccession R)^[n] M) M_star) ∧
    (∀ M_star : Matrix (Option C) (Option C) ℝ,
      IsOrbitLimitPoint (fun n ↦ (iterateSuccession R)^[n] M) M_star →
        IsAcyclicMatrix M_star ∧ iterateSuccession R M_star = M_star ∧
        IsOrderedDist (genBallotDist R M_star) ∧
        (∀ P : Profile C, (∀ σ ∈ P, 0 < genBallotDist R M_star σ) → IsOrderedProfile P)) ∧
    (R = .terminate → ∃! M_star : Matrix (Option C) (Option C) ℝ,
      Filter.Tendsto (fun n ↦ (iterateSuccession R)^[n] M) Filter.atTop (nhds M_star)) :=
  let hinv := iteration_invariants_and_monotonicity hR hstoch htwo hstar
  let horb := iteration_limitPoints_acyclic_and_terminate_unique hR hstoch htwo hstar
  ⟨hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2,
    iterateSuccession_eq_self_iff_isAcyclic hR hstoch htwo hstar, horb.2.1, fun M_star hcl ↦
      let h := horb.2.2.1 M_star hcl
      ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, horb.2.2.2⟩

end OrbitLimitsAndMainTheorem

section RejectLimits

variable {C : Type*}

private lemma reject_step_invariants [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) :
    let M' := iterateSuccession .reject M
    ProbabilityTheory.IsStochasticMatrix M' ∧ IsTwoSided M' ∧ M' none none = 0 ∧
    (∀ j : C, stoppingWeight M j ≤ stoppingWeight M' j) := by
  have hment := hasPositiveMentions_genBallotDist (R := .reject) (by decide) hstoch htwo hstar
  have htot := tsum_rawWalkWeight_eq_one hstoch htwo hstar
  have hle (j : C) := stoppingWeight_iterateSuccession_le (R := .reject) (by decide) hstoch hstar
    htot ((hasPositiveMentions_iff _).mp hment j)
  have hM := (isTwoSided_iff M).mp htwo
  refine ⟨by rw [iterateSuccession_def]; exact isStochasticMatrix_distSuccessionMatrix hment,
    (isTwoSided_iff _).mpr ⟨fun j ↦ ?_, fun j ↦ lt_of_lt_of_le (hM.2 j)
      (by simpa only [stoppingWeight_eq] using hle j)⟩,
    iterateSuccession_diag .reject M none, hle⟩
  rw [iterateSuccession_def, distSuccessionMatrix_apply, distExtMentionFreq_none, div_one,
    distPairFreq_def]
  have hbul : 0 < (genBallotDist .reject M (bulletBallot j)).toReal := by
    rw [genBallotDist_reject_toReal hstoch.1 htwo, rejectBallotProb_def,
      rawWalkWeight_bulletBallot]
    exact div_pos (mul_pos (hM.1 j) (hM.2 j)) (validBallotSum_pos hstoch.1 htwo)
  exact lt_of_lt_of_le hbul (ite_nonneg_le_sum (fun σ ↦ HasAdj σ none (some j)) _
    (fun _ ↦ ENNReal.toReal_nonneg) (by rw [hasAdj_none_some_iff]; simp [bulletBallot_val]))

/-- **Proposition `prop:reject-limits`** (Appendix D): starting from any row-stochastic two-sided
matrix `M₀` with `M₀ none none = 0`, along the `.reject` orbit every iterate is row-stochastic,
two-sided, and zero-`none`-diagonal with weakly increasing stopping weights; the orbit has a limit
point; and for every limit point `M_star`, `M_star` is row-stochastic with `M_star none none = 0`
and positive stopping weights, and no candidate reachable from `none` in `M_star` lies on a
positive-weight candidate cycle in `M_star`. -/
theorem reject_limitPoints_no_reachable_cycle [Fintype C] [DecidableEq C] [Nonempty C]
    {M₀ : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M₀)
    (htwo : IsTwoSided M₀) (hstar : M₀ none none = 0) :
    let M_seq : ℕ → Matrix (Option C) (Option C) ℝ := fun n ↦ (iterateSuccession .reject)^[n] M₀
    (∀ n : ℕ, ProbabilityTheory.IsStochasticMatrix (M_seq n) ∧ IsTwoSided (M_seq n) ∧
      M_seq n none none = 0 ∧ (∀ j : C, stoppingWeight M₀ j ≤ stoppingWeight (M_seq n) j) ∧
      (∀ j : C, stoppingWeight (M_seq n) j ≤ stoppingWeight (M_seq (n + 1)) j)) ∧
    (∃ M_star : Matrix (Option C) (Option C) ℝ, IsOrbitLimitPoint M_seq M_star) ∧
    (∀ M_star : Matrix (Option C) (Option C) ℝ, IsOrbitLimitPoint M_seq M_star →
      ProbabilityTheory.IsStochasticMatrix M_star ∧ M_star none none = 0 ∧
      (∀ j : C, 0 < M_star (some j) none) ∧
      (∀ i : C, CanReachFromStar M_star i → ¬ HasCandidateCycleThrough M_star i)) := by
  let M_seq : ℕ → Matrix (Option C) (Option C) ℝ := fun n ↦ (iterateSuccession .reject)^[n] M₀
  have hstep : ∀ n : ℕ, ProbabilityTheory.IsStochasticMatrix (M_seq n) ∧ IsTwoSided (M_seq n) ∧
      M_seq n none none = 0 ∧ (∀ j : C, stoppingWeight M₀ j ≤ stoppingWeight (M_seq n) j) ∧
      (∀ j : C, stoppingWeight (M_seq n) j ≤ stoppingWeight (M_seq (n + 1)) j) := by
    intro n; induction n with
    | zero => exact ⟨hstoch, htwo, hstar, fun _ ↦ le_rfl,
        (reject_step_invariants hstoch htwo hstar).2.2.2⟩
    | succ n ih =>
      have h1 := reject_step_invariants ih.1 ih.2.1 ih.2.2.1
      have h2 := reject_step_invariants h1.1 h1.2.1 h1.2.2.1
      simp only [M_seq, Function.iterate_succ_apply'] at h1 h2 ⊢
      exact ⟨h1.1, h1.2.1, h1.2.2.1, fun j ↦ (ih.2.2.2.1 j).trans (h1.2.2.2 j), h2.2.2.2⟩
  refine ⟨hstep, exists_orbitLimitPoint fun n ↦ (hstep n).1, fun M_star hcl ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (isOrbitLimitPoint_iff_exists_subseq M_seq M_star).mp hcl
  obtain ⟨hstoch_star, hstar_star⟩ := stochastic_limit_of_subseq hφ_lim
    (fun n ↦ (hstep n).1) (fun n ↦ (hstep n).2.2.1)
  have hstop_star : ∀ j : C, 0 < M_star (some j) none := fun j ↦ lt_of_lt_of_le
    (((isTwoSided_iff M₀).mp htwo).2 j) (ge_of_tendsto ((continuous_matElem (some j)
      none).continuousAt.tendsto.comp hφ_lim) (Filter.Eventually.of_forall fun k ↦ by
      simpa [stoppingWeight_eq] using (hstep (φ k)).2.2.2.1 j))
  refine ⟨hstoch_star, hstar_star, hstop_star, fun i hreach hcyc ↦ ?_⟩
  obtain ⟨_, hD_pos, hlt⟩ :=
    stoppingWeight_reject_lt_of_reachable_cycle hstoch_star hstop_star hreach hcyc
  let N_i : Matrix (Option C) (Option C) ℝ → ℝ := fun M ↦ ∑ σ : NonemptyBallot C,
    if σ.1.getLast? = some i then rawWalkWeight M (rawWalkOfBallot σ) else 0
  let D_i : Matrix (Option C) (Option C) ℝ → ℝ := fun M ↦
    ∑ σ : NonemptyBallot C, if i ∈ σ.1 then rawWalkWeight M (rawWalkOfBallot σ) else 0
  have hN_cont : Continuous N_i := continuous_finsetSum _ fun σ _ ↦ by
    split_ifs <;> [exact continuous_rawWalkWeight _; exact continuous_const]
  have hD_cont : Continuous D_i := continuous_finsetSum _ fun σ _ ↦ by
    split_ifs <;> [exact continuous_rawWalkWeight _; exact continuous_const]
  have hratio_eq : ∀ n : ℕ, M_seq (n + 1) (some i) none = N_i (M_seq n) / D_i (M_seq n) := by
    intro n; have hn := hstep n
    let Z : ℝ := ∑ τ : NonemptyBallot C, rawWalkWeight (M_seq n) (rawWalkOfBallot τ)
    have hsum_div (P : NonemptyBallot C → Prop) [DecidablePred P] :
        (∑ σ : NonemptyBallot C, if P σ then (genBallotDist .reject (M_seq n) σ).toReal else 0) =
          (∑ σ, if P σ then rawWalkWeight (M_seq n) (rawWalkOfBallot σ) else 0) / Z := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [genBallotDist_reject_toReal hn.1.1 hn.2.1, rejectBallotProb_def]; split_ifs <;> simp [Z]
    have hden_eq := (distMentionFreq_def (genBallotDist .reject (M_seq n)) i).trans
      (hsum_div fun σ ↦ i ∈ σ.1)
    have hnum_eq := (distPairFreq_def (genBallotDist .reject (M_seq n)) (some i) none).trans
      (by simp_rw [hasAdj_some_none_iff]; exact hsum_div fun σ ↦ σ.1.getLast? = some i)
    dsimp only [M_seq]; rw [Function.iterate_succ_apply', iterateSuccession_def,
      distSuccessionMatrix_apply, distExtMentionFreq_some, hnum_eq, hden_eq,
      div_div_div_cancel_right₀ (validBallotSum_pos hn.1.1 hn.2.1).ne']
  have htend_1 := tendsto_comp_succ_of_monotone
    (monotone_nat_of_le_succ fun n ↦ by simpa [stoppingWeight_eq] using (hstep n).2.2.2.2 i)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact stochastic_entry_le_one (hstep n).1 (some i) none⟩
    hφ_mono ((continuous_matElem (some i) none).continuousAt.tendsto.comp hφ_lim)
  have htend_2 : Filter.Tendsto (fun k ↦ M_seq (φ k + 1) (some i) none) Filter.atTop
      (nhds (N_i M_star / D_i M_star)) := by
    simp_rw [hratio_eq]
    exact (hN_cont.continuousAt.tendsto.comp hφ_lim).div
      (hD_cont.continuousAt.tendsto.comp hφ_lim) hD_pos.ne'
  linarith [tendsto_nhds_unique htend_1 htend_2]

end RejectLimits

end Papers.arxiv_2610_33035

end
