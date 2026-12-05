module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Deng, Samuel McCauley, Aidin
   Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg,
   "Incremental Strongly Connected Components with Predictions", arXiv:2604.26062,
   https://arxiv.org/abs/2604.26062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26062.Algorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Runtime Bound (Theorem 1.1) and Joint Non-Vacuity Witness

This module combines the prediction-error bounds (`Predictions`), the offline subproblem
characterizations (`OfflineTree`), the small-to-large doubling potential (`NodeLabel`),
and the online algorithm correctness and per-step work accounting (`Algorithm`) to prove
**Theorem 1.1** (`thm:runtime`) of *Incremental Strongly Connected Components with
Predictions* (`arXiv:2604.26062`):

- `runtime_general`: for any finite vertex type `V`, positive edge count `m > 0`, edge
  stream `σ : Fin m → V × V`, and initial prediction `π₀` with error `η`,
  `LearnedIncSCC` answers every SCC query at every step `t ≤ m` correctly in `O(1)` time
  (`queryCost = 1`) and incurs total work at most
  `|V| · (⌊log₂ |V|⌋ + 1) + 65 · m · (⌈log₂ m⌉ + 1) · max(η, 1)`.
- `runtime` (**Theorem 1.1**): under the paper's no-isolated-vertices assumption
  (`∀ v : V, ∃ e : Fin m, (σ e).1 = v ∨ (σ e).2 = v`, so `|V| ≤ 2 m`), total work is at
  most `69 · m · (⌈log₂ m⌉ + 1) · max(η, 1)`.
- `runtime_of_two_le`: for `2 ≤ m` (where `⌈log₂ m⌉ ≥ 1`), total work is at most
  `138 · m · ⌈log₂ m⌉ · max(η, 1) = O(m log m · max(η, 1))`.
- `learnedIncSCC_nonvacuity_witness`: unconditional joint witness on `V = Fin 4`, `m = 4`,
  with a non-identity prediction (`η = 1`), exercising all hypotheses of Theorem 1.1 and
  verifying exact query answers across edge arrivals.
-/

public section

namespace Papers.arxiv_2604_26062

/-! ### Auxiliary combinatorial and summation lemmas -/

private theorem sum_range_dite_eq_sum_fin {m : ℕ} (f : Fin m → ℕ) :
    (∑ i ∈ Finset.range m, if hi : i < m then f ⟨i, hi⟩ else 0) = ∑ t : Fin m, f t := by
  symm
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then f ⟨i, hi⟩ else 0
  have h1 : (∑ t : Fin m, f t) = ∑ t : Fin m, g t.val := by
    apply Finset.sum_congr rfl
    intro t _
    simp [g, t.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range g]

private theorem nodup_list_length_eq_sum {m : ℕ} {l : List (Fin m)} (hnd : l.Nodup) :
    l.length = ∑ e : Fin m, if e ∈ l then 1 else 0 := by
  classical
  have hcard : l.length = (Finset.univ.filter (fun e : Fin m ↦ e ∈ l)).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext e
    simp
  rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem nodup_list_length_le_m {m : ℕ} {l : List (Fin m)} (hnd : l.Nodup) :
    l.length ≤ m := by
  rw [nodup_list_length_eq_sum hnd]
  calc
    (∑ e : Fin m, if e ∈ l then 1 else 0) ≤ ∑ _e : Fin m, 1 := by
      apply Finset.sum_le_sum
      intro e _
      split_ifs <;> omega
    _ = m := by simp

private theorem combiningTime_eq_none_indep_perm {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π₁ π₂ : Equiv.Perm (Fin m)) (u v : V) :
    combiningTime σ π₁ u v = none ↔ combiningTime σ π₂ u v = none := by
  have h := combiningTime_isSome_indep_perm σ π₁ π₂ u v
  cases h1 : combiningTime σ π₁ u v <;> cases h2 : combiningTime σ π₂ u v <;> simp_all

private theorem offlineNode_buildWork_le_of_inTree {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (π : Equiv.Perm (Fin m)) {d : ℕ} {I : Subproblem}
    (hI : InTree m d I) {target : ℕ} (htp : 1 ≤ target) (htin : I.inInterval target) :
    (offlineNode σ π d target).buildWork ≤ 3 * (offlineNode σ π d target).edges.length + 1 ∧
      (offlineNode σ π d target).edges.Nodup := by
  obtain ⟨_, hEqBuild, hVal, hCon⟩ := offlineNode_valid σ π hI
  have heq : offlineNode σ π d target = offlineNode σ π d I.r := hCon target htp htin
  rw [heq]
  constructor
  · conv_lhs => rw [hEqBuild]
    exact buildNode_buildWork_le σ π I _ _
  · exact hVal.edges_nodup

/-! ### Telescoping work sum across all `m` edge insertions -/

private theorem telescoping_run_totalWork {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    ∀ k (_ : k ≤ m),
      (LearnedIncSCC.run σ π₀ k).totalWork ≤
        (LearnedIncSCC.run σ π₀ 0).totalWork + (LearnedIncSCC.run σ π₀ k).labels.potential +
          ∑ i ∈ Finset.range k,
            if hi : i < m then
              (predictedArrival π₀ ⟨i, hi⟩ - (i + 1) + 1) +
              (Nat.clog 2 m + 1) +
              (∑ d ∈ Finset.Ico (buildStartDepth π₀ ⟨i, hi⟩) (pathTo m (i + 1)).length,
                (offlineNode σ (updatedPred π₀ (i + 1)) d (i + 1)).buildWork) +
              2 * (offlineNode σ (updatedPred π₀ (i + 1))
                ((pathTo m (i + 1)).length - 1) (i + 1)).edges.length
            else 0
  | 0, _ => by simp
  | k + 1, hk => by
    have hkm : k < m := by omega
    have ih := telescoping_run_totalWork σ π₀ k (by omega)
    have hstep := LearnedIncSCC.run_totalWork_step_le σ π₀ hkm
    rw [Finset.sum_range_succ]
    simp only [hkm, ↓reduceDIte]
    omega

/-! ### Double-counting online subproblem builds per edge and depth -/

/-- At any depth `d`, for any fixed edge `e : Fin m`, the number of online steps `t : Fin m`
at which the depth-`d` subproblem on `pathTo m (truePos t)` is built AND contains edge `e`
is at most `15 * max η 1`. -/
theorem card_online_builds_edge_depth_le {V : Type*} {m η : ℕ} [DecidableEq V]
    (hm : 0 < m) (σ : Fin m → V × V) {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η)
    (e : Fin m) (d : ℕ) (T : Finset (Fin m))
    (hT : ∀ t ∈ T, isBuiltAtStep π₀ t d ∧
      e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges) :
    T.card ≤ 15 * max η 1 := by
  classical
  have hmem_T : ∀ t ∈ T, ∃ (hb : isBuiltAtStep π₀ t d),
      let I := (pathTo m (truePos t))[d]'hb.lt_length
      InTree m d I ∧
      ((I.r = m ∧ combiningTime σ (updatedPred π₀ (t.val + 1)) (σ e).1 (σ e).2 = none) ∨
        ∃ c, combiningTime σ (updatedPred π₀ (t.val + 1)) (σ e).1 (σ e).2 = some c ∧
          I.inInterval c) := by
    intro t ht
    obtain ⟨hb, he⟩ := hT t ht
    have htr : InTree m d ((pathTo m (truePos t))[d]'hb.lt_length) :=
      pathTo_getElem_inTree hm hb.lt_length
    have hin : ((pathTo m (truePos t))[d]'hb.lt_length).inInterval (truePos t) :=
      pathTo_mem_inInterval (truePos_le t) (List.getElem_mem hb.lt_length)
    have hcon := (offlineNode_valid σ (updatedPred π₀ (t.val + 1)) htr).2.2.2
      (truePos t) (truePos_pos t) hin
    rw [hcon] at he
    exact ⟨hb, htr, (edges_in_subproblem σ π₀ (t.val + 1) htr e).1 he⟩
  cases hc₀ : combiningTime σ π₀ (σ e).1 (σ e).2 with
  | none =>
    by_cases hemp : T = ∅
    · simp [hemp]
    · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      obtain ⟨hb₀, htr₀, hcases₀⟩ := hmem_T t₀ ht₀
      set I₀ := (pathTo m (truePos t₀))[d]'hb₀.lt_length
      have hnone₀ : combiningTime σ (updatedPred π₀ (t₀.val + 1)) (σ e).1 (σ e).2 = none :=
        (combiningTime_eq_none_indep_perm σ π₀ _ _ _).1 hc₀
      have hr₀ : I₀.r = m := by
        rcases hcases₀ with ⟨hrm, _⟩ | ⟨c, hc, _⟩
        · exact hrm
        · simp [hnone₀] at hc
      have hall_eq : ∀ t ∈ T, ∃ d', ∃ (hb : isBuiltAtStep π₀ t d'),
          (pathTo m (truePos t))[d']'hb.lt_length = I₀ := by
        intro t ht
        obtain ⟨hb, htr, hcases⟩ := hmem_T t ht
        have hnone_t : combiningTime σ (updatedPred π₀ (t.val + 1)) (σ e).1 (σ e).2 = none :=
          (combiningTime_eq_none_indep_perm σ π₀ _ _ _).1 hc₀
        have hr_t : ((pathTo m (truePos t))[d]'hb.lt_length).r = m := by
          rcases hcases with ⟨hrm, _⟩ | ⟨c, hc, _⟩
          · exact hrm
          · simp [hnone_t] at hc
        exact ⟨d, hb, InTree.eq_of_r_eq htr htr₀ hr_t hr₀⟩
      have hcard := card_builds_le_of_r_eq hη hr₀ T hall_eq
      have : η ≤ max η 1 := le_max_left η 1
      have : 1 ≤ max η 1 := le_max_right η 1
      omega
  | some c₀ =>
    have hnear : ∀ t ∈ T, ∃ (hb : isBuiltAtStep π₀ t d),
        let I := (pathTo m (truePos t))[d]'hb.lt_length
        InTree m d I ∧ ∃ c, I.inInterval c ∧ c₀ ≤ c + 2 * η ∧ c ≤ c₀ + 2 * η := by
      intro t ht
      obtain ⟨hb, htr, hcases⟩ := hmem_T t ht
      have hsome_t : combiningTime σ (updatedPred π₀ (t.val + 1)) (σ e).1 (σ e).2 ≠ none := by
        intro hnone
        have := (combiningTime_eq_none_indep_perm σ π₀ _ _ _).2 hnone
        simp [hc₀] at this
      rcases hcases with ⟨_, hnone⟩ | ⟨c, hc, hin⟩
      · exact absurd hnone hsome_t
      · obtain ⟨hlo, hhi⟩ := combining_time_changing_nat σ hη (σ e).1 (σ e).2 (t.val + 1) hc₀ hc
        exact ⟨hb, htr, c, hin, hlo, hhi⟩
    by_cases hη0 : η = 0
    · by_cases hemp : T = ∅
      · simp [hemp]
      · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
        obtain ⟨hb₀, htr₀, c₁, hin₀, hlo₀, hhi₀⟩ := hnear t₀ ht₀
        have hc₁ : c₁ = c₀ := by omega
        rw [hc₁] at hin₀
        set I₀ := (pathTo m (truePos t₀))[d]'hb₀.lt_length
        have hall_eq : ∀ t ∈ T, ∃ d', ∃ (hb : isBuiltAtStep π₀ t d'),
            (pathTo m (truePos t))[d']'hb.lt_length = I₀ := by
          intro t ht
          obtain ⟨hb, htr, c, hin, hlo, hhi⟩ := hnear t ht
          have hc_eq : c = c₀ := by omega
          rw [hc_eq] at hin
          exact ⟨d, hb, InTree.eq_of_inInterval htr htr₀ hin hin₀⟩
        have hcard := card_builds_le hη I₀ T hall_eq
        have : 1 ≤ max η 1 := le_max_right η 1
        omega
    · have hmax_eq : max η 1 = η := by omega
      rw [hmax_eq]
      by_cases hwide : η ≤ m / 2 ^ d
      · let f : Fin m → Subproblem := fun t ↦ (pathTo m (truePos t)).getD d ⟨0, m⟩
        set S := T.image f
        have hS_spec : ∀ I ∈ S, InTree m d I ∧
            ∃ c, I.inInterval c ∧ c₀ ≤ c + 2 * η ∧ c ≤ c₀ + 2 * η := by
          intro I hI
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hI
          obtain ⟨hb, htr, c, hin, hlo, hhi⟩ := hnear t ht
          have hf_eq : f t = (pathTo m (truePos t))[d]'hb.lt_length := by
            simp [f, List.getD_eq_getElem?_getD, hb.lt_length]
          rw [hf_eq]
          exact ⟨htr, c, hin, hlo, hhi⟩
        have hS_card : S.card ≤ 5 := card_subproblems_near_combiningTime hwide S hS_spec
        have hfib : T.card = ∑ I ∈ S, (T.filter fun t ↦ f t = I).card :=
          Finset.card_eq_sum_card_fiberwise (fun t ht ↦ Finset.mem_image_of_mem f ht)
        have hper_I : ∀ I ∈ S, (T.filter fun t ↦ f t = I).card ≤ 3 * η := by
          intro I _
          have hcard := card_builds_le hη I (T.filter fun t ↦ f t = I) (by
            intro t ht
            obtain ⟨htT, hft⟩ := Finset.mem_filter.1 ht
            obtain ⟨hb, _, _⟩ := hnear t htT
            have hf_eq : f t = (pathTo m (truePos t))[d]'hb.lt_length := by
              simp [f, List.getD_eq_getElem?_getD, hb.lt_length]
            exact ⟨d, hb, hf_eq.symm.trans hft⟩)
          omega
        calc
          T.card = ∑ I ∈ S, (T.filter fun t ↦ f t = I).card := hfib
          _ ≤ ∑ _I ∈ S, (3 * η) := Finset.sum_le_sum hper_I
          _ = S.card * (3 * η) := by simp
          _ ≤ 5 * (3 * η) := Nat.mul_le_mul_right (3 * η) hS_card
          _ = 15 * η := by omega
      · have hnarrow : m / 2 ^ d < η := by omega
        have hcard := card_steps_near_combiningTime hm hnarrow T (by
          intro t ht
          obtain ⟨hb, _, c, hin, hlo, hhi⟩ := hnear t ht
          exact ⟨hb.lt_length, c, hin, hlo, hhi⟩)
        omega

private theorem sum_online_buildWork_le {V : Type*} {m η : ℕ} [DecidableEq V]
    (hm : 0 < m) (σ : Fin m → V × V) {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η) :
    (∑ t : Fin m,
      ∑ d ∈ Finset.Ico (buildStartDepth π₀ t) (pathTo m (truePos t)).length,
        (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).buildWork) ≤
      46 * m * (Nat.clog 2 m + 1) * max η 1 := by
  classical
  set L := Nat.clog 2 m + 1
  have h1 : ∀ t : Fin m,
      (∑ d ∈ Finset.Ico (buildStartDepth π₀ t) (pathTo m (truePos t)).length,
        (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).buildWork) ≤
      3 * (∑ d ∈ Finset.range L,
        if isBuiltAtStep π₀ t d then
          ∑ e : Fin m,
            if e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges then 1 else 0
        else 0) + L := by
    intro t
    set S := Finset.Ico (buildStartDepth π₀ t) (pathTo m (truePos t)).length
    have hlen_le : (pathTo m (truePos t)).length ≤ L :=
      pathTo_length_le hm
    have hstep1 : (∑ d ∈ S,
        (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).buildWork) ≤
        ∑ d ∈ S,
          (3 * (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges.length + 1) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd_lt : d < (pathTo m (truePos t)).length := (Finset.mem_Ico.1 hd).2
      have htr := pathTo_getElem_inTree hm hd_lt
      have hin := pathTo_mem_inInterval (truePos_le t) (List.getElem_mem hd_lt)
      exact (offlineNode_buildWork_le_of_inTree σ (updatedPred π₀ (t.val + 1)) htr
        (truePos_pos t) hin).1
    have hstep2 :
        (∑ d ∈ S,
          (3 * (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges.length + 1)) =
        3 * (∑ d ∈ S, (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges.length) +
          S.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_le : S.card ≤ L := by
      simp only [S, Nat.card_Ico]
      omega
    have hsum_edges :
        (∑ d ∈ S, (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges.length) =
        ∑ d ∈ Finset.range L,
          if isBuiltAtStep π₀ t d then
            ∑ e : Fin m,
              if e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges
              then 1 else 0
          else 0 := by
      have hS_sub : S ⊆ Finset.range L := by
        intro d hd
        rw [Finset.mem_Ico] at hd
        rw [Finset.mem_range]
        omega
      have hS_eq : S = (Finset.range L).filter (fun d ↦ isBuiltAtStep π₀ t d) := by
        ext d
        simp only [S, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, isBuiltAtStep_iff]
        omega
      rw [hS_eq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hb : isBuiltAtStep π₀ t d
      · simp only [hb, ↓reduceIte]
        have htr := pathTo_getElem_inTree hm hb.lt_length
        have hin := pathTo_mem_inInterval (truePos_le t) (List.getElem_mem hb.lt_length)
        have hnd := (offlineNode_buildWork_le_of_inTree σ (updatedPred π₀ (t.val + 1)) htr
          (truePos_pos t) hin).2
        exact nodup_list_length_eq_sum hnd
      · simp [hb]
    omega
  have hsum1 :
      (∑ t : Fin m,
        ∑ d ∈ Finset.Ico (buildStartDepth π₀ t) (pathTo m (truePos t)).length,
          (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).buildWork) ≤
      3 * (∑ t : Fin m, ∑ d ∈ Finset.range L,
        ∑ e : Fin m,
          if isBuiltAtStep π₀ t d ∧
              e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges
          then 1 else 0) + m * L := by
    calc
      _ ≤ ∑ t : Fin m,
            (3 * (∑ d ∈ Finset.range L,
              if isBuiltAtStep π₀ t d then
                ∑ e : Fin m,
                  if e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges
                  then 1 else 0
              else 0) + L) := Finset.sum_le_sum (fun t _ ↦ h1 t)
      _ = 3 * (∑ t : Fin m, ∑ d ∈ Finset.range L,
            if isBuiltAtStep π₀ t d then
              ∑ e : Fin m,
                if e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges
                then 1 else 0
            else 0) + m * L := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
      _ = _ := by
          congr 2
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro d _
          by_cases hb : isBuiltAtStep π₀ t d
          · simp [hb]
          · simp [hb]
  have hswap :
      (∑ t : Fin m, ∑ d ∈ Finset.range L, ∑ e : Fin m,
        if isBuiltAtStep π₀ t d ∧
            e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges
        then 1 else 0) =
      ∑ e : Fin m, ∑ d ∈ Finset.range L,
        (Finset.univ.filter fun t : Fin m ↦
          isBuiltAtStep π₀ t d ∧
            e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges).card := by
    rw [Finset.sum_comm]
    have h2 :
        (∑ d ∈ Finset.range L, ∑ t : Fin m, ∑ e : Fin m,
          if isBuiltAtStep π₀ t d ∧
              e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges
          then 1 else 0) =
        ∑ d ∈ Finset.range L, ∑ e : Fin m, ∑ t : Fin m,
          if isBuiltAtStep π₀ t d ∧
              e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges
          then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    rw [h2, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hbound_triple :
      (∑ e : Fin m, ∑ d ∈ Finset.range L,
        (Finset.univ.filter fun t : Fin m ↦
          isBuiltAtStep π₀ t d ∧
            e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).edges).card) ≤
      m * L * (15 * max η 1) := by
    calc
      _ ≤ ∑ _e : Fin m, ∑ _d ∈ Finset.range L, (15 * max η 1) := by
          apply Finset.sum_le_sum
          intro e _
          apply Finset.sum_le_sum
          intro d _
          exact card_online_builds_edge_depth_le hm σ hη e d _
            (fun t ht ↦ (Finset.mem_filter.1 ht).2)
      _ = m * L * (15 * max η 1) := by
          simp [Nat.mul_assoc]
  rw [hswap] at hsum1
  have h1le : 1 ≤ max η 1 := le_max_right η 1
  have hmL_le : m * L ≤ m * L * max η 1 := by
    simpa using Nat.mul_le_mul_left (m * L) h1le
  calc
    _ ≤ 3 * (m * L * (15 * max η 1)) + m * L := by omega
    _ ≤ 3 * (m * L * (15 * max η 1)) + m * L * max η 1 := Nat.add_le_add_left hmL_le _
    _ = 46 * m * L * max η 1 := by ring

/-! ### Double-counting leaf merge edge counts -/

private theorem card_leaf_contains_edge_le {V : Type*} {m η : ℕ} [DecidableEq V]
    (hm : 0 < m) (σ : Fin m → V × V) {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η)
    (e : Fin m) :
    (Finset.univ.filter fun t : Fin m ↦
      e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1))
        ((pathTo m (truePos t)).length - 1) (truePos t)).edges).card ≤
      6 * max η 1 := by
  classical
  set T := Finset.univ.filter fun t : Fin m ↦
    e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1))
      ((pathTo m (truePos t)).length - 1) (truePos t)).edges
  have hleaf : ∀ t ∈ T,
      ((truePos t = m ∧ combiningTime σ (updatedPred π₀ (t.val + 1)) (σ e).1 (σ e).2 = none) ∨
        ∃ c, combiningTime σ (updatedPred π₀ (t.val + 1)) (σ e).1 (σ e).2 = some c ∧
          (⟨t.val, truePos t⟩ : Subproblem).inInterval c) := by
    intro t ht
    have he := (Finset.mem_filter.1 ht).2
    set dLeaf := (pathTo m (truePos t)).length - 1
    have hd_lt : dLeaf < (pathTo m (truePos t)).length := by
      have := List.length_pos_iff.2 (pathTo_ne_nil m (truePos t))
      omega
    have hI_leaf : (pathTo m (truePos t))[dLeaf]'hd_lt = ⟨t.val, truePos t⟩ := by
      have hlast := pathTo_getLast (m := m) (t := truePos t) (truePos_pos t) (truePos_le t)
      rw [List.getLast_eq_getElem] at hlast
      have hpred : truePos t - 1 = t.val := by rw [truePos_eq_val_add_one]; omega
      simpa [dLeaf, hpred] using hlast
    have htr : InTree m dLeaf ⟨t.val, truePos t⟩ := hI_leaf ▸ pathTo_getElem_inTree hm hd_lt
    exact (edges_in_subproblem σ π₀ (t.val + 1) htr e).1 he
  cases hc₀ : combiningTime σ π₀ (σ e).1 (σ e).2 with
  | none =>
    have hle1 : T.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      have h1 := hleaf t₁ ht₁
      have h2 := hleaf t₂ ht₂
      have hn1 : combiningTime σ (updatedPred π₀ (t₁.val + 1)) (σ e).1 (σ e).2 = none :=
        (combiningTime_eq_none_indep_perm σ π₀ _ _ _).1 hc₀
      have hn2 : combiningTime σ (updatedPred π₀ (t₂.val + 1)) (σ e).1 (σ e).2 = none :=
        (combiningTime_eq_none_indep_perm σ π₀ _ _ _).1 hc₀
      have hm1 : truePos t₁ = m := by
        rcases h1 with ⟨hrm, _⟩ | ⟨c, hc, _⟩
        · exact hrm
        · simp [hn1] at hc
      have hm2 : truePos t₂ = m := by
        rcases h2 with ⟨hrm, _⟩ | ⟨c, hc, _⟩
        · exact hrm
        · simp [hn2] at hc
      apply Fin.ext
      rw [truePos_eq_val_add_one] at hm1 hm2
      omega
    have : 1 ≤ max η 1 := le_max_right η 1
    omega
  | some c₀ =>
    have hbounds : ∀ t ∈ T, c₀ ≤ t.val + 2 * η + 1 ∧ t.val ≤ c₀ + 2 * η := by
      intro t ht
      have hsome : combiningTime σ (updatedPred π₀ (t.val + 1)) (σ e).1 (σ e).2 ≠ none := by
        intro hn
        have := (combiningTime_eq_none_indep_perm σ π₀ _ _ _).2 hn
        simp [hc₀] at this
      rcases hleaf t ht with ⟨_, hn⟩ | ⟨c, hc, hin⟩
      · exact absurd hn hsome
      · have hcl := Subproblem.inInterval_imp_closed hin
        have hch := combining_time_changing_nat σ hη (σ e).1 (σ e).2 (t.val + 1) hc₀ hc
        rw [truePos_eq_val_add_one] at hcl
        dsimp only at hcl
        omega
    have hinj : Set.InjOn (fun t : Fin m ↦ c₀ + 2 * η - t.val) (T : Set (Fin m)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hb₁ := hbounds t₁ ht₁
      have hb₂ := hbounds t₂ ht₂
      simp only at heq
      apply Fin.ext
      omega
    have hmap : T.image (fun t : Fin m ↦ c₀ + 2 * η - t.val) ⊆ Finset.range (4 * η + 2) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have hb := hbounds t ht
      rw [Finset.mem_range]
      omega
    have hcard : T.card ≤ 4 * η + 2 := by
      calc
        T.card = (T.image (fun t : Fin m ↦ c₀ + 2 * η - t.val)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (4 * η + 2)).card := Finset.card_le_card hmap
        _ = 4 * η + 2 := Finset.card_range (4 * η + 2)
    have : η ≤ max η 1 := le_max_left η 1
    have : 1 ≤ max η 1 := le_max_right η 1
    omega

private theorem sum_leaf_edges_le {V : Type*} {m η : ℕ} [DecidableEq V]
    (hm : 0 < m) (σ : Fin m → V × V) {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η) :
    (∑ t : Fin m,
      2 * (offlineNode σ (updatedPred π₀ (t.val + 1))
        ((pathTo m (truePos t)).length - 1) (truePos t)).edges.length) ≤
      12 * m * max η 1 := by
  classical
  have heq :
      (∑ t : Fin m,
        2 * (offlineNode σ (updatedPred π₀ (t.val + 1))
          ((pathTo m (truePos t)).length - 1) (truePos t)).edges.length) =
      2 * ∑ e : Fin m,
        (Finset.univ.filter fun t : Fin m ↦
          e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1))
            ((pathTo m (truePos t)).length - 1) (truePos t)).edges).card := by
    rw [← Finset.mul_sum]
    congr 1
    have h1 :
        (∑ t : Fin m,
          (offlineNode σ (updatedPred π₀ (t.val + 1))
            ((pathTo m (truePos t)).length - 1) (truePos t)).edges.length) =
        ∑ t : Fin m, ∑ e : Fin m,
          if e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1))
            ((pathTo m (truePos t)).length - 1) (truePos t)).edges then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      set dLeaf := (pathTo m (truePos t)).length - 1
      have hd_lt : dLeaf < (pathTo m (truePos t)).length := by
        have := List.length_pos_iff.2 (pathTo_ne_nil m (truePos t))
        omega
      have htr := pathTo_getElem_inTree hm hd_lt
      have hin := pathTo_mem_inInterval (truePos_le t) (List.getElem_mem hd_lt)
      have hnd := (offlineNode_buildWork_le_of_inTree σ (updatedPred π₀ (t.val + 1)) htr
        (truePos_pos t) hin).2
      exact nodup_list_length_eq_sum hnd
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [heq]
  calc
    2 * ∑ e : Fin m,
        (Finset.univ.filter fun t : Fin m ↦
          e ∈ (offlineNode σ (updatedPred π₀ (t.val + 1))
            ((pathTo m (truePos t)).length - 1) (truePos t)).edges).card
        ≤ 2 * ∑ _e : Fin m, (6 * max η 1) := by
          apply Nat.mul_le_mul_left 2
          apply Finset.sum_le_sum
          intro e _
          exact card_leaf_contains_edge_le hm σ hη e
    _ = 12 * m * max η 1 := by
          simp
          ring

/-! ### Init path work and no-isolated-vertices vertex bound -/

private theorem init_buildWork_le {V : Type*} {m : ℕ} [DecidableEq V] (hm : 0 < m)
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    (∑ d ∈ Finset.range (pathTo m 1).length, (offlineNode σ π₀ d 1).buildWork) ≤
      4 * m * (Nat.clog 2 m + 1) := by
  have hlen : (pathTo m 1).length ≤ Nat.clog 2 m + 1 := pathTo_length_le hm
  calc
    (∑ d ∈ Finset.range (pathTo m 1).length, (offlineNode σ π₀ d 1).buildWork)
        ≤ ∑ _d ∈ Finset.range (pathTo m 1).length, (4 * m) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_range] at hd
          have htr := pathTo_getElem_inTree hm hd
          have hin := pathTo_mem_inInterval (by omega : 1 ≤ m) (List.getElem_mem hd)
          have ⟨hbw, hnd⟩ := offlineNode_buildWork_le_of_inTree σ π₀ htr le_rfl hin
          have hle := nodup_list_length_le_m hnd
          omega
    _ = (pathTo m 1).length * (4 * m) := by simp
    _ ≤ (Nat.clog 2 m + 1) * (4 * m) := Nat.mul_le_mul_right (4 * m) hlen
    _ = 4 * m * (Nat.clog 2 m + 1) := by ring

/-- Under the no-isolated-vertices assumption of Section 2 (`∀ v, ∃ e, (σ e).1 = v ∨ (σ e).2 = v`),
the number of vertices satisfies `|V| ≤ 2 * m`. -/
theorem card_le_two_mul_of_no_isolated {V : Type*} {m : ℕ} [Fintype V]
    (σ : Fin m → V × V) (hno_iso : ∀ v : V, ∃ e : Fin m, (σ e).1 = v ∨ (σ e).2 = v) :
    Fintype.card V ≤ 2 * m := by
  classical
  have hsub : (Finset.univ : Finset V) ⊆
      (Finset.univ.image (fun e : Fin m ↦ (σ e).1)) ∪
        (Finset.univ.image (fun e : Fin m ↦ (σ e).2)) := by
    intro v _
    obtain ⟨e, he | he⟩ := hno_iso v
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_univ e, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_univ e, he⟩)
  have h1 : (Finset.univ.image (fun e : Fin m ↦ (σ e).1)).card ≤ m := by
    simpa using Finset.card_image_le (f := fun e : Fin m ↦ (σ e).1) (s := Finset.univ)
  have h2 : (Finset.univ.image (fun e : Fin m ↦ (σ e).2)).card ≤ m := by
    simpa using Finset.card_image_le (f := fun e : Fin m ↦ (σ e).2) (s := Finset.univ)
  calc
    Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ ((Finset.univ.image (fun e : Fin m ↦ (σ e).1)) ∪
          (Finset.univ.image (fun e : Fin m ↦ (σ e).2))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (fun e : Fin m ↦ (σ e).1)).card +
          (Finset.univ.image (fun e : Fin m ↦ (σ e).2)).card := Finset.card_union_le _ _
    _ ≤ m + m := Nat.add_le_add h1 h2
    _ = 2 * m := by omega

private theorem nat_log_le_clog {m : ℕ} (hm : 0 < m) : Nat.log 2 m ≤ Nat.clog 2 m := by
  by_contra hgt
  push Not at hgt
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have h2 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  have h3 : 2 ^ Nat.clog 2 m < 2 ^ Nat.log 2 m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-! ### Main Theorem 1.1 (`thm:runtime`) -/

/-- **General form of Theorem 1.1** (without assuming no isolated vertices):
`LearnedIncSCC` maintains the exact strongly connected components of $G_t$ for all
$0 \le t \le m$ with $O(1)$ query cost (`queryCost = 1`) and total work at most
$|V| (\lfloor \log_2 |V| \rfloor + 1) + 65 m (\lceil \log_2 m \rceil + 1) \max\{\eta, 1\}$. -/
theorem runtime_general {V : Type*} {m η : ℕ} [Fintype V] [DecidableEq V]
    (hm : 0 < m) (σ : Fin m → V × V) {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η) :
    (∀ t ≤ m, ∀ u v : V,
      LearnedIncSCC.query (LearnedIncSCC.run σ π₀ t) u v = true ↔
        SameSCC (prefixDigraph σ 1 t) u v) ∧
    LearnedIncSCC.queryCost = 1 ∧
    (LearnedIncSCC.run σ π₀ m).totalWork ≤
      Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) +
        65 * m * (Nat.clog 2 m + 1) * max η 1 := by
  refine ⟨fun t ht u v ↦ LearnedIncSCC.query_eq_true_iff_sameSCC σ π₀ ht u v,
    LearnedIncSCC.queryCost_eq, ?_⟩
  set L := Nat.clog 2 m + 1
  set M := max η 1
  have h1M : 1 ≤ M := le_max_right η 1
  have hηM : η ≤ M := le_max_left η 1
  have h1L : 1 ≤ L := by omega
  have htele := telescoping_run_totalWork σ π₀ m le_rfl
  have hsum_fin := sum_range_dite_eq_sum_fin (fun t : Fin m ↦
    (predictedArrival π₀ t - truePos t + 1) +
    (Nat.clog 2 m + 1) +
    (∑ d ∈ Finset.Ico (buildStartDepth π₀ t) (pathTo m (truePos t)).length,
      (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).buildWork) +
    2 * (offlineNode σ (updatedPred π₀ (t.val + 1))
      ((pathTo m (truePos t)).length - 1) (truePos t)).edges.length)
  have htele_sum :
      (∑ i ∈ Finset.range m,
        if hi : i < m then
          (predictedArrival π₀ ⟨i, hi⟩ - (i + 1) + 1) +
          (Nat.clog 2 m + 1) +
          (∑ d ∈ Finset.Ico (buildStartDepth π₀ ⟨i, hi⟩) (pathTo m (i + 1)).length,
            (offlineNode σ (updatedPred π₀ (i + 1)) d (i + 1)).buildWork) +
          2 * (offlineNode σ (updatedPred π₀ (i + 1))
            ((pathTo m (i + 1)).length - 1) (i + 1)).edges.length
        else 0) =
      ∑ t : Fin m,
        ((predictedArrival π₀ t - truePos t + 1) +
        L +
        (∑ d ∈ Finset.Ico (buildStartDepth π₀ t) (pathTo m (truePos t)).length,
          (offlineNode σ (updatedPred π₀ (t.val + 1)) d (truePos t)).buildWork) +
        2 * (offlineNode σ (updatedPred π₀ (t.val + 1))
          ((pathTo m (truePos t)).length - 1) (truePos t)).edges.length) := by
    simpa only [truePos_eq_val_add_one, L] using hsum_fin
  rw [htele_sum] at htele
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at htele
  have hinit := LearnedIncSCC.init_totalWork hm σ π₀
  have hinit_bw := init_buildWork_le hm σ π₀
  have hpot := NodeLabelState.potential_le (LearnedIncSCC.run σ π₀ m).labels
  have hpred : (∑ t : Fin m, (predictedArrival π₀ t - truePos t + 1)) ≤ 2 * m * M := by
    calc
      (∑ t : Fin m, (predictedArrival π₀ t - truePos t + 1))
          ≤ ∑ _t : Fin m, (2 * M) := by
            apply Finset.sum_le_sum
            intro t _
            have hle := predictedArrival_le_truePos_add hη t
            omega
      _ = m * (2 * M) := by simp
      _ = 2 * m * M := by ring
  have hwalk : (∑ _t : Fin m, L) = m * L := by simp
  have honline := sum_online_buildWork_le hm σ hη
  have hleaf := sum_leaf_edges_le hm σ hη
  have h4mL : 4 * m * L ≤ 4 * m * L * M := by
    simpa using Nat.mul_le_mul_left (4 * m * L) h1M
  have h2mM : 2 * m * M ≤ 2 * m * L * M := by
    have := Nat.mul_le_mul_right M (Nat.mul_le_mul_left (2 * m) h1L)
    simpa [Nat.mul_assoc] using this
  have hmL : m * L ≤ m * L * M := by
    simpa using Nat.mul_le_mul_left (m * L) h1M
  have h12mM : 12 * m * M ≤ 12 * m * L * M := by
    have := Nat.mul_le_mul_right M (Nat.mul_le_mul_left (12 * m) h1L)
    simpa [Nat.mul_assoc] using this
  have hV_term : Fintype.card V + Fintype.card V * Nat.log 2 (Fintype.card V) =
      Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) := by ring
  have h65 : 4 * m * L * M + 2 * m * L * M + m * L * M + 46 * m * L * M + 12 * m * L * M =
      65 * m * L * M := by ring
  dsimp only [L, M] at htele hpred hwalk h4mL h2mM hmL h12mM h65 ⊢
  omega

/-- **Theorem 1.1** (`thm:runtime`):
Given an edge stream $\sigma = (e_1, \dots, e_m)$ ($m \ge 1$) with no isolated vertices
in $G_m$ and a prediction $\hat{\sigma}$ with maximum error $\eta$, Learned IncSCC
maintains the exact strongly connected components of $G_t$ for every $0 \le t \le m$,
answers SCC queries in $O(1)$ time (`queryCost = 1`), and incurs total work at most
$69 \cdot m (\lceil \log_2 m \rceil + 1) \max\{\eta, 1\}$. -/
theorem runtime {V : Type*} {m η : ℕ} [Fintype V] [DecidableEq V]
    (hm : 0 < m) (σ : Fin m → V × V)
    (hno_iso : ∀ v : V, ∃ e : Fin m, (σ e).1 = v ∨ (σ e).2 = v)
    {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η) :
    (∀ t ≤ m, ∀ u v : V,
      LearnedIncSCC.query (LearnedIncSCC.run σ π₀ t) u v = true ↔
        SameSCC (prefixDigraph σ 1 t) u v) ∧
    LearnedIncSCC.queryCost = 1 ∧
    (LearnedIncSCC.run σ π₀ m).totalWork ≤ 69 * m * (Nat.clog 2 m + 1) * max η 1 := by
  obtain ⟨hcorr, hq, hgen⟩ := runtime_general hm σ hη
  refine ⟨hcorr, hq, ?_⟩
  have hcard : Fintype.card V ≤ 2 * m := card_le_two_mul_of_no_isolated σ hno_iso
  have hlog : Nat.log 2 (Fintype.card V) + 1 ≤ 2 * (Nat.clog 2 m + 1) := by
    have h1 : Nat.log 2 (Fintype.card V) ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hcard
    have h2 : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
      rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have h3 : Nat.log 2 m ≤ Nat.clog 2 m := nat_log_le_clog hm
    omega
  have hV_le : Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ≤
      4 * m * (Nat.clog 2 m + 1) := by
    calc
      Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)
          ≤ (2 * m) * (2 * (Nat.clog 2 m + 1)) := Nat.mul_le_mul hcard hlog
      _ = 4 * m * (Nat.clog 2 m + 1) := by ring
  have h1M : 1 ≤ max η 1 := le_max_right η 1
  have hV_le' : 4 * m * (Nat.clog 2 m + 1) ≤ 4 * m * (Nat.clog 2 m + 1) * max η 1 := by
    simpa using Nat.mul_le_mul_left (4 * m * (Nat.clog 2 m + 1)) h1M
  have h69 : 4 * m * (Nat.clog 2 m + 1) * max η 1 + 65 * m * (Nat.clog 2 m + 1) * max η 1 =
      69 * m * (Nat.clog 2 m + 1) * max η 1 := by ring
  omega

/-- **Theorem 1.1** (`thm:runtime`, pure $O(m \log m \cdot \max\{\eta, 1\})$ form for $m \ge 2$):
for every $m \ge 2$, Learned IncSCC achieves exact SCC maintenance, $O(1)$ query time,
and total work at most $138 \cdot m \lceil \log_2 m \rceil \max\{\eta, 1\}$. -/
theorem runtime_of_two_le {V : Type*} {m η : ℕ} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) (σ : Fin m → V × V)
    (hno_iso : ∀ v : V, ∃ e : Fin m, (σ e).1 = v ∨ (σ e).2 = v)
    {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η) :
    (∀ t ≤ m, ∀ u v : V,
      LearnedIncSCC.query (LearnedIncSCC.run σ π₀ t) u v = true ↔
        SameSCC (prefixDigraph σ 1 t) u v) ∧
    LearnedIncSCC.queryCost = 1 ∧
    (LearnedIncSCC.run σ π₀ m).totalWork ≤ 138 * m * Nat.clog 2 m * max η 1 := by
  obtain ⟨hcorr, hq, hrt⟩ := runtime (by omega) σ hno_iso hη
  refine ⟨hcorr, hq, ?_⟩
  have hclog_pos : 1 ≤ Nat.clog 2 m := by
    by_contra h0
    have hz : Nat.clog 2 m = 0 := by omega
    have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) m
    rw [hz] at hpow
    omega
  have hle : Nat.clog 2 m + 1 ≤ 2 * Nat.clog 2 m := by omega
  calc
    (LearnedIncSCC.run σ π₀ m).totalWork
        ≤ 69 * m * (Nat.clog 2 m + 1) * max η 1 := hrt
    _ ≤ 69 * m * (2 * Nat.clog 2 m) * max η 1 := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left (69 * m) hle
    _ = 138 * m * Nat.clog 2 m * max η 1 := by ring

/-! ### Unconditional Joint Non-Vacuity Witness -/

/-- Four-edge stream on `Fin 4` forming two disjoint 2-cycles:
`(0, 1)`, `(1, 0)` (merging `{0, 1}` at `t = 2`) and `(2, 3)`, `(3, 2)`
(merging `{2, 3}` at `t = 4`). -/
def witnessStream : Fin 4 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (2, 3)
  | ⟨3, _⟩ => (3, 2)

/-- Non-identity initial prediction on `Fin 4` swapping edges `0` and `1`, having exact
maximum prediction error `η = 1`. -/
def witnessPred : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1

private theorem witnessPred_hasMaxError : HasMaxError witnessPred 1 := by
  apply HasMaxError.of_forall
  intro e
  rw [edgeError_eq_dist, truePos_eq_val_add_one, predPos_eq_val_add_one]
  fin_cases e <;> simp [witnessPred, Nat.dist, Equiv.swap_apply_def]

private theorem witnessPred_not_zero_error : ¬ HasMaxError witnessPred 0 := by
  intro h0
  have h := h0.edgeError_le (0 : Fin 4)
  rw [edgeError_eq_dist, truePos_eq_val_add_one, predPos_eq_val_add_one] at h
  simp [witnessPred, Nat.dist] at h

private theorem witnessStream_no_isolated :
    ∀ v : Fin 4, ∃ e : Fin 4,
      (witnessStream e).1 = v ∨ (witnessStream e).2 = v := by
  intro v
  fin_cases v
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨2, Or.inl rfl⟩
  · exact ⟨2, Or.inr rfl⟩

private theorem witnessStream_not_sameSCC_01_at_1 :
    ¬ SameSCC (prefixDigraph witnessStream 1 1) 0 1 := by
  intro hsc
  have hno : ∀ w : Fin 4,
      Relation.ReflTransGen (prefixDigraph witnessStream 1 1).Adj 1 w → w = 1 := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨e, he_le, he_eq⟩ := (prefixDigraph_adj _ _ _ _ _).1 hstep
      rw [predPos_eq_val_add_one] at he_le
      match e with
      | ⟨0, _⟩ =>
        simp only [witnessStream, Prod.mk.injEq] at he_eq
        exact absurd he_eq.1 (by decide)
      | ⟨1, _⟩ => simp at he_le
      | ⟨2, _⟩ => simp at he_le
      | ⟨3, _⟩ => simp at he_le
  exact absurd (hno 0 hsc.reach_symm) (by decide)

private theorem witnessStream_not_sameSCC_23_at_2 :
    ¬ SameSCC (prefixDigraph witnessStream 1 2) 2 3 := by
  intro hsc
  have hno : ∀ w : Fin 4,
      Relation.ReflTransGen (prefixDigraph witnessStream 1 2).Adj 2 w → w = 2 := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨e, he_le, he_eq⟩ := (prefixDigraph_adj _ _ _ _ _).1 hstep
      rw [predPos_eq_val_add_one] at he_le
      match e with
      | ⟨0, _⟩ =>
        simp only [witnessStream, Prod.mk.injEq] at he_eq
        exact absurd he_eq.1 (by decide)
      | ⟨1, _⟩ =>
        simp only [witnessStream, Prod.mk.injEq] at he_eq
        exact absurd he_eq.1 (by decide)
      | ⟨2, _⟩ => simp at he_le
      | ⟨3, _⟩ => simp at he_le
  exact absurd (hno 3 hsc.reach) (by decide)

private theorem witnessStream_not_sameSCC_02_at_4 :
    ¬ SameSCC (prefixDigraph witnessStream 1 4) 0 2 := by
  intro hsc
  have hno : ∀ w : Fin 4,
      Relation.ReflTransGen (prefixDigraph witnessStream 1 4).Adj 0 w →
        w = 0 ∨ w = 1 := by
    intro w hw
    induction hw with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      obtain ⟨e, _, he_eq⟩ := (prefixDigraph_adj _ _ _ _ _).1 hstep
      rcases ih with rfl | rfl <;>
        (match e with
          | ⟨0, _⟩ =>
            simp only [witnessStream, Prod.mk.injEq] at he_eq
            rcases he_eq with ⟨h1, h2⟩
            exact Or.inr h2.symm
          | ⟨1, _⟩ =>
            simp only [witnessStream, Prod.mk.injEq] at he_eq
            rcases he_eq with ⟨h1, h2⟩
            exact Or.inl h2.symm
          | ⟨2, _⟩ =>
            simp only [witnessStream, Prod.mk.injEq] at he_eq
            exact absurd he_eq.1 (by decide)
          | ⟨3, _⟩ =>
            simp only [witnessStream, Prod.mk.injEq] at he_eq
            exact absurd he_eq.1 (by decide))
  rcases hno 2 hsc.reach with h | h <;> exact absurd h (by decide)

/-- **Joint non-vacuity witness** for Theorem 1.1 (`runtime` / `runtime_of_two_le`):
on the 4-vertex, 4-edge directed graph `witnessStream` with the non-identity prediction
`witnessPred` of exact maximum error `η = 1` (so `HasMaxError witnessPred 1` and
`¬ HasMaxError witnessPred 0`) and no isolated vertices, `LearnedIncSCC` answers queries
non-trivially across time steps (`0, 1` merge at `t = 2`; `2, 3` merge at `t = 4`; `0, 2`
remain separate at `t = 4`) and satisfies the Theorem 1.1 total work bound. -/
theorem learnedIncSCC_nonvacuity_witness :
    HasMaxError witnessPred 1 ∧
    ¬ HasMaxError witnessPred 0 ∧
    (∀ v : Fin 4, ∃ e : Fin 4,
      (witnessStream e).1 = v ∨ (witnessStream e).2 = v) ∧
    LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 1) 0 1 = false ∧
    LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 2) 0 1 = true ∧
    LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 2) 2 3 = false ∧
    LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 4) 0 1 = true ∧
    LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 4) 2 3 = true ∧
    LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 4) 0 2 = false ∧
    (LearnedIncSCC.run witnessStream witnessPred 4).totalWork ≤
      138 * 4 * Nat.clog 2 4 * max 1 1 := by
  obtain ⟨hcorr, _, hrt⟩ := runtime_of_two_le (by omega : 2 ≤ 4) witnessStream
    witnessStream_no_isolated witnessPred_hasMaxError
  have h01_2 : SameSCC (prefixDigraph witnessStream 1 2) 0 1 := by
    have h01 : (prefixDigraph witnessStream 1 2).Adj 0 1 :=
      (prefixDigraph_adj _ _ _ _ _).2 ⟨⟨0, by omega⟩, by rw [predPos_eq_val_add_one]; simp, rfl⟩
    have h10 : (prefixDigraph witnessStream 1 2).Adj 1 0 :=
      (prefixDigraph_adj _ _ _ _ _).2 ⟨⟨1, by omega⟩, by rw [predPos_eq_val_add_one]; simp, rfl⟩
    exact SameSCC.mk (.single h01) (.single h10)
  have h01_4 : SameSCC (prefixDigraph witnessStream 1 4) 0 1 :=
    sameSCC_mono (prefixDigraph_mono _ _ (by omega : 2 ≤ 4)) h01_2
  have h23_4 : SameSCC (prefixDigraph witnessStream 1 4) 2 3 := by
    have h23 : (prefixDigraph witnessStream 1 4).Adj 2 3 :=
      (prefixDigraph_adj _ _ _ _ _).2 ⟨⟨2, by omega⟩, by rw [predPos_eq_val_add_one]; simp, rfl⟩
    have h32 : (prefixDigraph witnessStream 1 4).Adj 3 2 :=
      (prefixDigraph_adj _ _ _ _ _).2 ⟨⟨3, by omega⟩, by rw [predPos_eq_val_add_one]; simp, rfl⟩
    exact SameSCC.mk (.single h23) (.single h32)
  refine ⟨witnessPred_hasMaxError, witnessPred_not_zero_error,
    witnessStream_no_isolated, ?_, ?_, ?_, ?_, ?_, ?_, hrt⟩
  · cases h : LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 1) 0 1
    · rfl
    · exact absurd ((hcorr 1 (by omega) 0 1).1 h) witnessStream_not_sameSCC_01_at_1
  · exact (hcorr 2 (by omega) 0 1).2 h01_2
  · cases h : LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 2) 2 3
    · rfl
    · exact absurd ((hcorr 2 (by omega) 2 3).1 h) witnessStream_not_sameSCC_23_at_2
  · exact (hcorr 4 le_rfl 0 1).2 h01_4
  · exact (hcorr 4 le_rfl 2 3).2 h23_4
  · cases h : LearnedIncSCC.query (LearnedIncSCC.run witnessStream witnessPred 4) 0 2
    · rfl
    · exact absurd ((hcorr 4 le_rfl 0 2).1 h) witnessStream_not_sameSCC_02_at_4

end Papers.arxiv_2604_26062
