module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.ConfigLPMatroid
public import Papers.arxiv_2604_12417.Reallocation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample to `lem:no-edge` Trace Preservation and Joint Non-Vacuity Witnesses

This module provides:

- `no_edge_additive_replacement_fails_trace`: a concrete `3`-player, `6`-item counterexample
  showing that the additive-item replacement in the proof of Lemma 3.9 (`lem:no-edge`,
  `main.tex:484-495`) fails to preserve the existence of a failing greedy trace when the new item
  weight `t = max(f(y_b), Δ_f(y_c | A*_p \ {y_c}))` exceeds `f(a_q^1)` and enters Phase 1;
- `witness_minimal_failure_section3`: a concrete `2`-player, `4`-item instance satisfying
  `IsMinimalFailure` at `(V, τ) = (3, 5/2)` (joint non-vacuity for Section 3.1's `lem_bigger_subset`
  and `lem_hall`);
- `witness_lem_small_geq_big`: a strictly submodular `4`-player, `14`-item weighted-coverage
  instance at `(V, τ, β) = (5, 2, 3/2)` with `|B| = 2, |S| = 2` jointly inhabiting every hypothesis
  of `lem_small_geq_big` and `avg_le_three_of_card_big_le_small`;
- `witness_submodular_and_matroid_headlines`: a strictly submodular weighted-coverage valuation on
  `2` players and `4` items together with `k = 2` distinct nontrivial Mathlib `Matroid (Fin 4)`s
  (uniform rank-2 and partition matroids), jointly witnessing positive non-degenerate instances of
  `theorem_twoFifths_approx`, `prop_1_3_cardinality`, `theorem_integrality_gap_three`, and
  `theorem_integrality_gap_five_matroids`.
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Counterexample to `lem:no-edge` Trace Preservation (`main.tex:484-495`) -/

section NoEdgeCounterexample

private noncomputable def noEdgeW : Fin 6 → ℝ
  | 0 => 11 / 5
  | 1 => 3 / 2
  | 2 => 3 / 2
  | 3 => 11 / 5
  | 4 => 3 / 2
  | 5 => 9 / 10

private theorem noEdgeW_nonneg (j : Fin 6) : 0 ≤ noEdgeW j := by
  fin_cases j <;> norm_num [noEdgeW]

private theorem noEdgeW_lt (j : Fin 6) : noEdgeW j < 5 / 2 := by
  fin_cases j <;> norm_num [noEdgeW]

private theorem noEdge_reduced_all_succeed :
    let J' : Finset (Fin 6) := Finset.univ \ ({1, 2, 3} : Finset (Fin 6))
    let f' := addItemVal (restrictVal (modularSum noEdgeW) J') (11 / 5)
    ∀ (T' : GreedyTrace {p : Fin 3 // p ≠ 1} (Option {j : Fin 6 // j ∈ J'}) f' (5 / 2)
        (Fintype.card (Option {j : Fin 6 // j ∈ J'}))) (q : {p : Fin 3 // p ≠ 1}),
      5 / 2 ≤ f' (T'.toAllocation.bundle q) := by
  intro J' f' T' q
  let f : Finset (Fin 6) → ℝ := modularSum noEdgeW
  let w' : Option {j : Fin 6 // j ∈ J'} → ℝ := fun x ↦ match x with
    | none => 11 / 5
    | some j => noEdgeW j.1
  have hf'_eq : ∀ S : Finset (Option {j : Fin 6 // j ∈ J'}), f' S = ∑ x ∈ S, w' x := by
    intro S
    have hsub_val : ∀ U : Finset {j : Fin 6 // j ∈ J'},
        restrictVal f J' U = ∑ j ∈ U, noEdgeW j.1 := fun U ↦ by
      rw [restrictVal_eq_val_image]
      unfold f modularSum
      rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
    by_cases hnone : none ∈ S
    · have hadd : addItemVal (restrictVal f J') (11 / 5) S =
          restrictVal f J' (S.eraseNone) + 11 / 5 := by
        rw [← Finset.insert_erase hnone, addItemVal_insert_none]
        congr 2
        ext x
        simp [Finset.mem_eraseNone]
      have hsplit : ∑ x ∈ S, w' x = w' none + ∑ x ∈ S.erase none, w' x :=
        (Finset.add_sum_erase S w' hnone).symm
      have herase : ∑ x ∈ S.erase none, w' x = ∑ j ∈ S.eraseNone, noEdgeW j.1 := by
        have himg : S.erase none = S.eraseNone.image Option.some := by
          ext x
          rcases x with _ | j <;> simp
        rw [himg, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
      dsimp only [f']
      rw [hadd, hsub_val, hsplit, herase]
      dsimp only [w']; ring
    · have hadd : addItemVal (restrictVal f J') (11 / 5) S = restrictVal f J' (S.eraseNone) :=
        addItemVal_of_notMem _ _ hnone
      have himg : S = S.eraseNone.image Option.some := by
        ext x
        rcases x with _ | j
        · simp [hnone]
        · simp
      dsimp only [f']
      rw [hadd, hsub_val]
      conv_rhs => rw [himg]
      rw [Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
  let p₀ : {p : Fin 3 // p ≠ 1} := ⟨0, by decide⟩
  let p₂ : {p : Fin 3 // p ≠ 1} := ⟨2, by decide⟩
  have hp02 : p₀ ≠ p₂ := by decide
  have huniv_P : (Finset.univ : Finset {p : Fin 3 // p ≠ 1}) = {p₀, p₂} := by
    ext ⟨⟨p, hpl⟩, hp⟩
    interval_cases p
    · simp [p₀, p₂]
    · exact absurd rfl hp
    · simp [p₀, p₂]
  let zItem : Option {j : Fin 6 // j ∈ J'} := none
  let j0 : Option {j : Fin 6 // j ∈ J'} := some ⟨0, by decide⟩
  let j4 : Option {j : Fin 6 // j ∈ J'} := some ⟨4, by decide⟩
  let j5 : Option {j : Fin 6 // j ∈ J'} := some ⟨5, by decide⟩
  have hitem_cases : ∀ x : Option {j : Fin 6 // j ∈ J'},
      x = zItem ∨ x = j0 ∨ x = j4 ∨ x = j5 := by
    rintro (_ | ⟨j, hj⟩)
    · exact Or.inl rfl
    · have hj_not : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 := by
        simpa [J', Finset.mem_sdiff] using hj
      rcases j with ⟨j, hjl⟩
      interval_cases j
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hj_not.1
      · exact absurd rfl hj_not.2.1
      · exact absurd rfl hj_not.2.2
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hw_ge : ∀ x : Option {j : Fin 6 // j ∈ J'}, 9 / 10 ≤ w' x := by
    rintro (_ | ⟨j, _⟩)
    · dsimp only [w']; norm_num
    · dsimp only [w']; fin_cases j <;> norm_num [noEdgeW]
  have hw_nonneg : ∀ x : Option {j : Fin 6 // j ∈ J'}, 0 ≤ w' x := fun x ↦
    (by norm_num : (0 : ℝ) ≤ 9 / 10).trans (hw_ge x)
  have hinit_big : ∀ p : {p : Fin 3 // p ≠ 1}, T'.init p = zItem ∨ T'.init p = j0 := by
    intro p
    by_contra hneither
    have hlow : w' (T'.init p) ≤ 3 / 2 := by
      rcases hitem_cases (T'.init p) with h | h | h | h
      · exact absurd (Or.inl h) hneither
      · exact absurd (Or.inr h) hneither
      · rw [h]; norm_num [w', j4, noEdgeW]
      · rw [h]; norm_num [w', j5, noEdgeW]
    have hboth : zItem ∈ Finset.univ.image T'.init ∧ j0 ∈ Finset.univ.image T'.init := by
      constructor <;> by_contra hnot
      · have htop := T'.init_top p zItem hnot
        rw [hf'_eq, hf'_eq, Finset.sum_singleton, Finset.sum_singleton] at htop
        have hz : w' zItem = 11 / 5 := rfl
        linarith
      · have htop := T'.init_top p j0 hnot
        rw [hf'_eq, hf'_eq, Finset.sum_singleton, Finset.sum_singleton] at htop
        have hj0w : w' j0 = 11 / 5 := by simp [w', j0, noEdgeW]
        linarith
    obtain ⟨q₁, _, hq₁⟩ := Finset.mem_image.mp hboth.1
    obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp hboth.2
    have hq12 : q₁ ≠ q₂ := fun h ↦ by
      have : zItem = j0 := by rw [← hq₁, h, hq₂]
      simp [zItem, j0] at this
    have hp_mem : p ∈ ({q₁, q₂} : Finset {p : Fin 3 // p ≠ 1}) := by
      have hcard_eq : ({q₁, q₂} : Finset {p : Fin 3 // p ≠ 1}).card =
          (Finset.univ : Finset {p : Fin 3 // p ≠ 1}).card := by
        rw [Finset.card_pair hq12, huniv_P, Finset.card_pair hp02]
      have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
      rw [heq]; exact Finset.mem_univ p
    rcases Finset.mem_insert.mp hp_mem with rfl | hp2
    · exact hneither (Or.inl hq₁)
    · exact hneither (Or.inr (Finset.mem_singleton.mp hp2 ▸ hq₂))
  by_contra hlt
  push Not at hlt
  have hall_alloc : T'.toAllocation.allocated = Finset.univ := by
    rcases T'.terminated with hcard | hall | hdone
    · apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [T'.card_allocated, hcard, Finset.card_univ]
    · ext x
      simp only [Finset.mem_univ, iff_true, T'.toAllocation_allocated]
      exact hall x
    · exfalso
      have hq_ge := hdone q
      rw [← T'.toAllocation_bundle] at hq_ge
      linarith
  have hcard_q : (T'.toAllocation.bundle q).card = 1 := by
    have hinit_q : T'.init q ∈ T'.toAllocation.bundle q := T'.init_mem_bundle q
    have hw_init : w' (T'.init q) = 11 / 5 := by
      rcases hinit_big q with h | h
      · rw [h]
      · rw [h]; simp [w', j0, noEdgeW]
    have hno_other : ∀ x ∈ T'.toAllocation.bundle q, x = T'.init q := by
      intro x hx
      by_contra hne
      have hpair_sub : ({T'.init q, x} : Finset _) ⊆ T'.toAllocation.bundle q :=
        Finset.insert_subset hinit_q (Finset.singleton_subset_iff.mpr hx)
      have hwx_ge : 9 / 10 ≤ w' x := hw_ge x
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun y _ _ ↦ hw_nonneg y)
      rw [Finset.sum_pair (Ne.symm hne), hw_init] at hle
      rw [hf'_eq] at hlt
      linarith
    have heq : T'.toAllocation.bundle q = {T'.init q} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hinit_q, hno_other⟩
    rw [heq, Finset.card_singleton]
  let r : {p : Fin 3 // p ≠ 1} := if q = p₀ then p₂ else p₀
  have hrq : r ≠ q := by
    dsimp only [r]
    split_ifs with h
    · rw [h]; exact hp02.symm
    · exact Ne.symm h
  have huniv_qr : (Finset.univ : Finset {p : Fin 3 // p ≠ 1}) = {q, r} := by
    have hcard_eq : ({q, r} : Finset {p : Fin 3 // p ≠ 1}).card =
        (Finset.univ : Finset {p : Fin 3 // p ≠ 1}).card := by
      rw [Finset.card_pair hrq.symm, huniv_P, Finset.card_pair hp02]
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge).symm
  have hcard_r : (T'.toAllocation.bundle r).card = 3 := by
    have hsum := T'.toAllocation.card_allocated
    rw [hall_alloc, huniv_qr, Finset.sum_pair hrq.symm, hcard_q] at hsum
    have hcard_opt : (Finset.univ : Finset (Option {j : Fin 6 // j ∈ J'})).card = 4 := by
      rw [Finset.card_univ, Fintype.card_option, Fintype.card_coe]
      show J'.card + 1 = 4
      decide
    omega
  obtain ⟨t_last, ht_eq_r, ht_max⟩ :=
    T'.exists_last_step_of_card_ge_two (by omega : 2 ≤ (T'.toAllocation.bundle r).card)
  have hbefore_eq := T'.bundleAt_last_step_eq_erase ht_eq_r ht_max
  have hcard_before : (bundleAt T'.init T'.steps t_last.1 r).card = 2 := by
    rw [hbefore_eq, Finset.card_erase_of_mem (by
      rw [T'.toAllocation_bundle]
      have hsub := bundleAt_mono T'.init T'.steps (Nat.succ_le_of_lt t_last.2) r
      apply hsub
      rw [bundleAt_succ T'.init T'.steps t_last.1 t_last.2 r, ite_eq_left ht_eq_r]
      exact Finset.mem_insert_self _ _), hcard_r]
  have hinit_in_before : T'.init r ∈ bundleAt T'.init T'.steps t_last.1 r := by
    have hsub := bundleAt_mono T'.init T'.steps (Nat.zero_le t_last.1) r
    rw [bundleAt_zero] at hsub
    exact hsub (Finset.mem_singleton_self _)
  obtain ⟨y, hy_mem, hy_ne⟩ : ∃ y ∈ bundleAt T'.init T'.steps t_last.1 r, y ≠ T'.init r := by
    have hpos : 0 < ((bundleAt T'.init T'.steps t_last.1 r).erase (T'.init r)).card := by
      rw [Finset.card_erase_of_mem hinit_in_before, hcard_before]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
  have hpair_sub : ({T'.init r, y} : Finset _) ⊆ bundleAt T'.init T'.steps t_last.1 r :=
    Finset.insert_subset hinit_in_before (Finset.singleton_subset_iff.mpr hy_mem)
  have hw_init_r : w' (T'.init r) = 11 / 5 := by
    rcases hinit_big r with h | h
    · rw [h]
    · rw [h]; simp [w', j0, noEdgeW]
  have hwy_ge : 9 / 10 ≤ w' y := hw_ge y
  have hval_before : 5 / 2 ≤ f' (bundleAt T'.init T'.steps t_last.1 r) := by
    rw [hf'_eq]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun x _ _ ↦ hw_nonneg x)
    rw [Finset.sum_pair (Ne.symm hy_ne), hw_init_r] at hle
    linarith
  have helig := T'.step_elig t_last
  rw [ht_eq_r] at helig
  linarith

/-- Counterexample to the trace-preservation step of Lemma 3.9 (`lem:no-edge`, `main.tex:484-495`):
on a `3`-player, `6`-item additive instance (`V = 3`, `τ = 5/2`) with a complete failing greedy
trace `T` (`f(A_2) = 12/5 < 5/2`) and two big players `b = 0, c = 1 ∈ B` connected by arc
`y_b = 1 ∈ A_0 ∩ A*_1` (with `y_c = 3 ∈ A_1 ∩ A*_2`), removing player `c = 1` and items
`{y_b, x_c, y_c} = {1, 2, 3}` and inserting the additive item `z` of weight
`t = max (f {1}) (Δ_f(3 | A*_2 \ {3})) = 11 / 5` yields a reduced `2`-player instance on which
**every** valid greedy trace `T'` at threshold `τ = 5/2` succeeds (`∀ p', 5 / 2 ≤ f' (A'_{p'})`).
-/
theorem no_edge_additive_replacement_fails_trace :
    let J' : Finset (Fin 6) := Finset.univ \ ({1, 2, 3} : Finset (Fin 6))
    ∃ (f : Finset (Fin 6) → ℝ) (Astar : PartialAllocation (Fin 3) (Fin 6))
      (T : GreedyTrace (Fin 3) (Fin 6) f (5 / 2) (Fintype.card (Fin 6))),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      (∀ j : Fin 6, f {j} < 5 / 2) ∧
      Astar.IsComplete ∧ (∀ p : Fin 3, 3 ≤ f (Astar.bundle p)) ∧
      T.toAllocation.IsComplete ∧ T.toAllocation.fMin f < 5 / 2 ∧
      (0 : Fin 3) ∈ bigPlayers f T.toAllocation (5 / 2) (maxPhase2Margin T) ∧
      (1 : Fin 3) ∈ bigPlayers f T.toAllocation (5 / 2) (maxPhase2Margin T) ∧
      (0 : Fin 6) ∈ reallocSet T.toAllocation Astar 0 0 ∧
      (1 : Fin 6) ∈ reallocSet T.toAllocation Astar 0 1 ∧
      (2 : Fin 6) ∈ reallocSet T.toAllocation Astar 1 1 ∧
      (3 : Fin 6) ∈ reallocSet T.toAllocation Astar 1 2 ∧
      let t := max (f {1}) (marginalGain f ((Astar.bundle 2).erase 3) 3)
      let f' := addItemVal (restrictVal f J') t
      ∀ (T' : GreedyTrace {p : Fin 3 // p ≠ 1} (Option {j : Fin 6 // j ∈ J'}) f' (5 / 2)
          (Fintype.card (Option {j : Fin 6 // j ∈ J'}))) (p' : {p : Fin 3 // p ≠ 1}),
        5 / 2 ≤ f' (T'.toAllocation.bundle p') := by
  intro J'
  let f : Finset (Fin 6) → ℝ := modularSum noEdgeW
  have hf_sub : IsSubmodular f := isSubmodular_modularSum noEdgeW
  have hf_mono : Monotone f := monotone_modularSum noEdgeW_nonneg
  have hf_0 : f ∅ = 0 := modularSum_empty noEdgeW
  have hf_small : ∀ j : Fin 6, f {j} < 5 / 2 := fun j ↦ by
    simpa [f, modularSum] using noEdgeW_lt j
  have hmg : ∀ (S : Finset (Fin 6)) (j : Fin 6),
      marginalGain f S j = if j ∈ S then 0 else noEdgeW j := fun S j ↦ by
    unfold marginalGain f modularSum
    by_cases hj : j ∈ S
    · simp [Finset.insert_eq_of_mem hj, hj]
    · simp [Finset.sum_insert hj, hj]
  let Astar : PartialAllocation (Fin 3) (Fin 6) :=
    { bundle := fun p ↦ match p with
        | 0 => {0, 5}
        | 1 => {1, 2}
        | 2 => {3, 4}
      pairwiseDisjoint := fun p₁ p₂ hne ↦ by
        fin_cases p₁ <;> fin_cases p₂ <;> first | exact absurd rfl hne | decide }
  have hAstar_comp : Astar.IsComplete := by
    rw [PartialAllocation.isComplete_iff]
    intro j
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  have hAstar_val : ∀ p : Fin 3, 3 ≤ f (Astar.bundle p) := by
    intro p
    fin_cases p <;> simp [Astar, f, modularSum, noEdgeW] <;> norm_num
  let init0Fun : Fin 3 → Fin 6 := fun p ↦ match p with | 0 => 0 | 1 => 3 | 2 => 4
  let init0 : Fin 3 ↪ Fin 6 :=
    ⟨init0Fun, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [init0Fun]⟩
  have hinit0_apply : ∀ p : Fin 3, init0 p = init0Fun p := fun _ ↦ rfl
  let steps0 : List (Fin 6 × Fin 3) := [(2, 1), (1, 0), (5, 2)]
  have hinit_top : ∀ (p : Fin 3) (j : Fin 6),
      j ∉ Finset.univ.image init0 → f {j} ≤ f {init0 p} := by
    intro p j hj
    have hj_mem : j = 1 ∨ j = 2 ∨ j = 5 := by
      fin_cases j
      · exact absurd (Finset.mem_image.mpr ⟨(0 : Fin 3), Finset.mem_univ _, rfl⟩) hj
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd (Finset.mem_image.mpr ⟨(1 : Fin 3), Finset.mem_univ _, rfl⟩) hj
      · exact absurd (Finset.mem_image.mpr ⟨(2 : Fin 3), Finset.mem_univ _, rfl⟩) hj
      · exact Or.inr (Or.inr rfl)
    rw [hinit0_apply]
    rcases hj_mem with rfl | rfl | rfl <;> fin_cases p <;>
      simp [f, modularSum, init0Fun, noEdgeW] <;> norm_num
  have hba0 : ∀ p, bundleAt init0 steps0 0 p = {init0 p} := fun p ↦ bundleAt_zero _ _ p
  have hba1 : ∀ p, bundleAt init0 steps0 1 p = if p = 1 then {2, 3} else {init0 p} := fun p ↦ by
    rw [bundleAt_succ init0 steps0 0 (by decide) p, hba0]
    fin_cases p <;> decide
  have hba2 : ∀ p, bundleAt init0 steps0 2 p =
      match p with | 0 => {1, 0} | 1 => {2, 3} | 2 => {4} := fun p ↦ by
    rw [bundleAt_succ init0 steps0 1 (by decide) p, hba1]
    fin_cases p <;> decide
  have hba3 : ∀ p, bundleAt init0 steps0 3 p =
      match p with | 0 => {1, 0} | 1 => {2, 3} | 2 => {5, 4} := fun p ↦ by
    rw [bundleAt_succ init0 steps0 2 (by decide) p, hba2]
    fin_cases p <;> decide
  have haa0 : allocatedAt init0 steps0 0 = {0, 3, 4} := by
    rw [allocatedAt_zero]
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl⟩
      fin_cases p <;> decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have haa1 : allocatedAt init0 steps0 1 = {2, 0, 3, 4} := by
    rw [allocatedAt_succ init0 steps0 0 (by decide), haa0]; rfl
  have haa2 : allocatedAt init0 steps0 2 = {1, 2, 0, 3, 4} := by
    rw [allocatedAt_succ init0 steps0 1 (by decide), haa1]; rfl
  have haa3 : allocatedAt init0 steps0 3 = Finset.univ := by
    rw [allocatedAt_succ init0 steps0 2 (by decide), haa2]; decide
  let T : GreedyTrace (Fin 3) (Fin 6) f (5 / 2) (Fintype.card (Fin 6)) :=
    { init := init0
      init_top := hinit_top
      steps := steps0
      step_fresh := fun t ↦ by
        rcases t with ⟨t, ht⟩
        have ht' : t < 3 := ht
        interval_cases t
        · simp [steps0, haa0]
        · simp [steps0, haa1]
        · simp [steps0, haa2]
      step_elig := fun t ↦ by
        rcases t with ⟨t, ht⟩
        have ht' : t < 3 := ht
        interval_cases t
        · rw [hba0]; simp [steps0, f, modularSum, hinit0_apply, init0Fun, noEdgeW]; norm_num
        · rw [hba1]; simp [steps0, f, modularSum, hinit0_apply, init0Fun, noEdgeW]; norm_num
        · rw [hba2]; simp [steps0, f, modularSum, noEdgeW]; norm_num
      step_max := fun t j p hj _ ↦ by
        rcases t with ⟨t, ht⟩
        have ht' : t < 3 := ht
        interval_cases t
        · rw [haa0] at hj
          rw [hba0, hba0, hmg, hmg]
          fin_cases j <;> fin_cases p <;>
            simp [steps0, hinit0_apply, init0Fun, noEdgeW] at hj ⊢ <;> norm_num
        · rw [haa1] at hj
          rw [hba1, hba1, hmg, hmg]
          fin_cases j <;> fin_cases p <;>
            simp [steps0, hinit0_apply, init0Fun, noEdgeW] at hj ⊢ <;> norm_num
        · rw [haa2] at hj
          rw [hba2, hba2, hmg, hmg]
          fin_cases j <;> fin_cases p <;> simp [steps0] at hj ⊢
      card_le := by decide
      terminated := Or.inr (Or.inl fun j ↦ by
        change j ∈ allocatedAt init0 steps0 3
        rw [haa3]; exact Finset.mem_univ j) }
  have hT_comp : T.toAllocation.IsComplete := by
    rw [PartialAllocation.isComplete_iff_allocated_eq_univ, T.toAllocation_allocated]
    exact haa3
  have hT_b : ∀ p : Fin 3, T.toAllocation.bundle p =
      match p with | 0 => {1, 0} | 1 => {2, 3} | 2 => {5, 4} := fun p ↦ by
    rw [T.toAllocation_bundle]; exact hba3 p
  have hT_fMin : T.toAllocation.fMin f < 5 / 2 :=
    (T.toAllocation.fMin_le f 2).trans_lt (by rw [hT_b 2]; simp [f, modularSum, noEdgeW]; norm_num)
  have hβ_eq : maxPhase2Margin T = 3 / 2 := by
    have hge : 3 / 2 ≤ maxPhase2Margin T := by
      have h0 := step_margin_le_maxPhase2Margin T ⟨0, Nat.zero_lt_succ 2⟩
      change marginalGain f (bundleAt init0 steps0 0 1) 2 ≤ maxPhase2Margin T at h0
      rw [hba0, hmg, hinit0_apply] at h0
      simpa [init0Fun, noEdgeW] using h0
    have hle : maxPhase2Margin T ≤ 3 / 2 := by
      have hle' := maxPhase2Margin_le_init_val T hf_sub hf_mono hf_0 2
      have hval : f {T.init 2} = 3 / 2 := by
        change f {init0 2} = 3 / 2
        rw [hinit0_apply]; simp [f, modularSum, init0Fun, noEdgeW]
      linarith
    linarith
  have h0_big : (0 : Fin 3) ∈ bigPlayers f T.toAllocation (5 / 2) (maxPhase2Margin T) := by
    rw [mem_bigPlayers, hβ_eq, hT_b 0]
    simp [f, modularSum, noEdgeW]; norm_num
  have h1_big : (1 : Fin 3) ∈ bigPlayers f T.toAllocation (5 / 2) (maxPhase2Margin T) := by
    rw [mem_bigPlayers, hβ_eq, hT_b 1]
    simp [f, modularSum, noEdgeW]; norm_num
  have hr00 : (0 : Fin 6) ∈ reallocSet T.toAllocation Astar 0 0 := by
    rw [mem_reallocSet, hT_b 0]; decide
  have hr01 : (1 : Fin 6) ∈ reallocSet T.toAllocation Astar 0 1 := by
    rw [mem_reallocSet, hT_b 0]; decide
  have hr11 : (2 : Fin 6) ∈ reallocSet T.toAllocation Astar 1 1 := by
    rw [mem_reallocSet, hT_b 1]; decide
  have hr12 : (3 : Fin 6) ∈ reallocSet T.toAllocation Astar 1 2 := by
    rw [mem_reallocSet, hT_b 1]; decide
  refine ⟨f, Astar, T, hf_sub, hf_mono, hf_0, hf_small, hAstar_comp, hAstar_val, hT_comp, hT_fMin,
    h0_big, h1_big, hr00, hr01, hr11, hr12, ?_⟩
  intro t f'
  have ht_eq : t = 11 / 5 := by
    have h1 : f {1} = 3 / 2 := by simp [f, modularSum, noEdgeW]
    have h2 : marginalGain f ((Astar.bundle 2).erase 3) 3 = 11 / 5 := by
      rw [hmg]
      have hnot : (3 : Fin 6) ∉ (Astar.bundle 2).erase 3 := Finset.notMem_erase _ _
      rw [ite_eq_right hnot]; simp [noEdgeW]
    dsimp only [t]
    rw [h1, h2]
    norm_num
  dsimp only [f', f]
  rw [ht_eq]
  exact noEdge_reduced_all_succeed

end NoEdgeCounterexample

/-! ### Joint Non-Vacuity Witnesses for Section 3.1 and Headline Theorems -/

section NonVacuityWitnesses

/-- General 1-player sanity lemma: for any monotone valuation with `τ ≤ V`, a 1-player instance
can never admit a failing greedy trace. -/
private theorem no_one_player_failure {P J : Type*} [Fintype P] [Fintype J] [DecidableEq P]
    [DecidableEq J] {f : Finset J → ℝ} (hmono : Monotone f) {V τ : ℝ} (hτV : τ ≤ V)
    (hcardP : Fintype.card P = 1) (Astar : PartialAllocation P J)
    (T : GreedyTrace P J f τ (Fintype.card J)) (q : P)
    (hV : ∀ p : P, V ≤ f (Astar.bundle p)) (hq : f (T.toAllocation.bundle q) < τ) : False := by
  have hall : T.toAllocation.allocated = Finset.univ := by
    rcases T.terminated with hcard | hall | hdone
    · apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [T.card_allocated, hcard, Finset.card_univ]
    · ext j
      simp only [Finset.mem_univ, iff_true, T.toAllocation_allocated]
      exact hall j
    · exfalso
      have hq_ge := hdone q
      rw [← T.toAllocation_bundle] at hq_ge
      linarith
  have huniq : ∀ p : P, p = q := by
    have hcard_eq : ({q} : Finset P).card = (Finset.univ : Finset P).card := by
      rw [Finset.card_singleton, Finset.card_univ, hcardP]
    have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
    intro p
    have : p ∈ ({q} : Finset P) := heq ▸ Finset.mem_univ p
    exact Finset.mem_singleton.mp this
  have hbun_univ : T.toAllocation.bundle q = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    have hj : j ∈ T.toAllocation.allocated := hall ▸ Finset.mem_univ j
    obtain ⟨p, hp⟩ := PartialAllocation.mem_allocated.mp hj
    rwa [huniq p] at hp
  have hle : f (Astar.bundle q) ≤ f (T.toAllocation.bundle q) := by
    rw [hbun_univ]
    exact hmono (Finset.subset_univ _)
  linarith [hV q]

private noncomputable def minFailW : Fin 4 → ℝ
  | 0 => 21 / 10
  | 1 => 3 / 2
  | 2 => 3 / 2
  | 3 => 9 / 10

/-- Joint non-vacuity witness for `IsMinimalFailure` (and hence `lem_bigger_subset` and `lem_hall`
in Section 3.1): there exists a finite monotone submodular valuation `f` (`f ∅ = 0`) on `2` players
and `4` items satisfying `IsMinimalFailure (Fin 2) (Fin 4) f 3 (5 / 2)`. -/
theorem witness_minimal_failure_section3 :
    ∃ f : Finset (Fin 4) → ℝ,
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      IsMinimalFailure (Fin 2) (Fin 4) f 3 (5 / 2) := by
  let f : Finset (Fin 4) → ℝ := modularSum minFailW
  have hw_nonneg : ∀ j : Fin 4, 0 ≤ minFailW j := fun j ↦ by
    fin_cases j <;> norm_num [minFailW]
  have hf_sub : IsSubmodular f := isSubmodular_modularSum minFailW
  have hmono : Monotone f := monotone_modularSum hw_nonneg
  have hf_0 : f ∅ = 0 := modularSum_empty minFailW
  have hmg : ∀ (S : Finset (Fin 4)) (j : Fin 4),
      marginalGain f S j = if j ∈ S then 0 else minFailW j := fun S j ↦ by
    unfold marginalGain f modularSum
    by_cases hj : j ∈ S
    · simp [Finset.insert_eq_of_mem hj, hj]
    · simp [Finset.sum_insert hj, hj]
  refine ⟨f, hf_sub, hmono, hf_0, ⟨?_, ?_⟩⟩
  · let Astar : PartialAllocation (Fin 2) (Fin 4) :=
      { bundle := fun p ↦ match p with | 0 => {0, 3} | 1 => {1, 2}
        pairwiseDisjoint := fun p₁ p₂ hne ↦ by
          fin_cases p₁ <;> fin_cases p₂ <;> first | exact absurd rfl hne | decide }
    let init0Fun : Fin 2 → Fin 4 := fun p ↦ match p with | 0 => 0 | 1 => 1
    let init0 : Fin 2 ↪ Fin 4 :=
      ⟨init0Fun, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [init0Fun]⟩
    have hinit0_apply : ∀ p : Fin 2, init0 p = init0Fun p := fun _ ↦ rfl
    let steps0 : List (Fin 4 × Fin 2) := [(2, 0), (3, 1)]
    have hba0 : ∀ p, bundleAt init0 steps0 0 p = {init0 p} := fun p ↦ bundleAt_zero _ _ p
    have hba1 : ∀ p, bundleAt init0 steps0 1 p = if p = 0 then {2, 0} else {1} := fun p ↦ by
      rw [bundleAt_succ init0 steps0 0 (by decide) p, hba0]
      fin_cases p <;> decide
    have hba2 : ∀ p, bundleAt init0 steps0 2 p = if p = 0 then {2, 0} else {3, 1} := fun p ↦ by
      rw [bundleAt_succ init0 steps0 1 (by decide) p, hba1]
      fin_cases p <;> decide
    have haa0 : allocatedAt init0 steps0 0 = {0, 1} := by
      rw [allocatedAt_zero]
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨p, rfl⟩; fin_cases p <;> decide
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have haa1 : allocatedAt init0 steps0 1 = {2, 0, 1} := by
      rw [allocatedAt_succ init0 steps0 0 (by decide), haa0]; rfl
    have haa2 : allocatedAt init0 steps0 2 = Finset.univ := by
      rw [allocatedAt_succ init0 steps0 1 (by decide), haa1]; decide
    let T : GreedyTrace (Fin 2) (Fin 4) f (5 / 2) (Fintype.card (Fin 4)) :=
      { init := init0
        init_top := fun p j hj ↦ by
          have hj_mem : j = 2 ∨ j = 3 := by
            fin_cases j
            · exact absurd (Finset.mem_image.mpr ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩) hj
            · exact absurd (Finset.mem_image.mpr ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩) hj
            · exact Or.inl rfl
            · exact Or.inr rfl
          rw [hinit0_apply]
          rcases hj_mem with rfl | rfl <;> fin_cases p <;>
            simp [f, modularSum, init0Fun, minFailW] <;> norm_num
        steps := steps0
        step_fresh := fun t ↦ by
          rcases t with ⟨t, ht⟩
          have ht' : t < 2 := ht
          interval_cases t
          · simp [steps0, haa0]
          · simp [steps0, haa1]
        step_elig := fun t ↦ by
          rcases t with ⟨t, ht⟩
          have ht' : t < 2 := ht
          interval_cases t
          · rw [hba0]; simp [steps0, f, modularSum, hinit0_apply, init0Fun, minFailW]; norm_num
          · rw [hba1]; simp [steps0, f, modularSum, minFailW]; norm_num
        step_max := fun t j p hj _ ↦ by
          rcases t with ⟨t, ht⟩
          have ht' : t < 2 := ht
          interval_cases t
          · rw [haa0] at hj
            rw [hba0, hba0, hmg, hmg]
            fin_cases j <;> fin_cases p <;>
              simp [steps0, hinit0_apply, init0Fun, minFailW] at hj ⊢ <;> norm_num
          · rw [haa1] at hj
            rw [hba1, hba1, hmg, hmg]
            fin_cases j <;> fin_cases p <;> simp [steps0] at hj ⊢
        card_le := by decide
        terminated := Or.inr (Or.inl fun j ↦ by
          change j ∈ allocatedAt init0 steps0 2
          rw [haa2]; exact Finset.mem_univ j) }
    refine ⟨Astar, T, 1, fun p ↦ ?_, ?_⟩
    · fin_cases p
      · simp [Astar, f, modularSum, minFailW]; norm_num
      · simp [Astar, f, modularSum, minFailW]
    · rw [T.toAllocation_bundle]
      change f (bundleAt init0 steps0 2 1) < 5 / 2
      rw [hba2]
      simp [f, modularSum, minFailW]; norm_num
  · intro Q U hQ
    dsimp only
    rintro ⟨Astar', T', q', hV', hq'⟩
    have hcard_le : Q.card ≤ 2 := by simpa using Finset.card_le_univ Q
    have hcard_pos : 0 < Q.card := Finset.card_pos.mpr hQ
    have hcardP' : Fintype.card {p : Fin 2 // p ∉ Q} = 2 - Q.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hQ1 : Q.card = 1 := by
      by_contra hne
      have hQ2 : Q.card = 2 := by omega
      have h0 : Fintype.card {p : Fin 2 // p ∉ Q} = 0 := by omega
      have hpos := Fintype.card_pos_iff.mpr ⟨q'⟩
      omega
    exact no_one_player_failure (monotone_restrictVal hmono _) (by norm_num : (5 : ℝ) / 2 ≤ 3)
      (by omega) Astar' T' q' hV' hq'

/-! ### Strictly Submodular Witness for `lem_small_geq_big` at `(V, τ, β) = (5, 2, 3/2)` -/

private def sgbCover : Fin 14 → Finset (Fin 10)
  | 0 => {2}
  | 1 => {3}
  | 2 => {4}
  | 3 => {5}
  | 4 => {0}
  | 5 => {0, 6}
  | 6 => {0, 7}
  | 7 => {0, 7}
  | 8 => {0, 7}
  | 9 => {1}
  | 10 => {1, 8}
  | 11 => {1, 9}
  | 12 => {1, 9}
  | 13 => {1, 9}

private noncomputable def sgbWeight : Fin 10 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3 / 2
  | 4 => 2
  | 5 => 3 / 2
  | 6 => 1
  | 7 => 1 / 2
  | 8 => 1
  | 9 => 1 / 2

private theorem sgbWeight_nonneg (u : Fin 10) : 0 ≤ sgbWeight u := by
  fin_cases u <;> norm_num [sgbWeight]

private theorem sgb_mgQ (j : Fin 14) :
    marginalGain (weightedCoverage sgbCover sgbWeight) ({4, 9} : Finset (Fin 14)) j =
      match j with
      | 0 => 2 | 1 => 3 / 2 | 2 => 2 | 3 => 3 / 2
      | 4 => 0 | 5 => 1 | 6 => 1 / 2 | 7 => 1 / 2 | 8 => 1 / 2
      | 9 => 0 | 10 => 1 | 11 => 1 / 2 | 12 => 1 / 2 | 13 => 1 / 2 := by
  unfold marginalGain weightedCoverage
  have hQbi : ({4, 9} : Finset (Fin 14)).biUnion sgbCover = {0, 1} := by decide
  rw [hQbi]
  have hQsum : ∑ u ∈ ({0, 1} : Finset (Fin 10)), sgbWeight u = 2 := by
    simp [sgbWeight]; norm_num
  rw [hQsum]
  have hcov : (insert j ({4, 9} : Finset (Fin 14))).biUnion sgbCover =
      match j with
      | 0 => {0, 1, 2} | 1 => {0, 1, 3} | 2 => {0, 1, 4} | 3 => {0, 1, 5}
      | 4 => {0, 1} | 5 => {0, 1, 6} | 6 => {0, 1, 7} | 7 => {0, 1, 7} | 8 => {0, 1, 7}
      | 9 => {0, 1} | 10 => {0, 1, 8} | 11 => {0, 1, 9} | 12 => {0, 1, 9}
      | 13 => {0, 1, 9} := by
    revert j; decide
  rw [hcov]
  fin_cases j <;> simp [sgbWeight] <;> norm_num

/-- Joint non-vacuity witness for Lemma 3.12 (`lem_small_geq_big`) and
`avg_le_three_of_card_big_le_small` at the paper's exact parameters `(V, τ, β) = (5, 2, 3/2)`:
a strictly submodular `4`-player, `14`-item weighted-coverage instance with `|B| = 2`, `|S| = 2`,
satisfying every hypothesis of `lem_small_geq_big`. -/
theorem witness_lem_small_geq_big :
    ∃ (f : Finset (Fin 14) → ℝ) (Q : Finset (Fin 14))
      (A Astar : PartialAllocation (Fin 4) (Fin 14)),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      f ({5, 6} : Finset (Fin 14)) < f {5} + f {6} ∧
      A.IsComplete ∧ Astar.IsComplete ∧
      f Q ≤ 2 ∧ (∀ p : Fin 4, 5 ≤ f (Astar.bundle p)) ∧
      (∀ p : Fin 4, ∑ j ∈ A.bundle p, marginalGain f Q j ≤ f (A.bundle p)) ∧
      (∀ s ∈ smallPlayers f A 2 (3 / 2),
        ∑ j ∈ outgoingItems A Astar s, marginalGain f Q j < 2) ∧
      (∀ b ∈ bigPlayers f A 2 (3 / 2),
        ∃ (xb yb : Fin 14) (s : Fin 4), s ∈ smallPlayers f A 2 (3 / 2) ∧
          xb ≠ yb ∧ A.bundle b = {xb, yb} ∧ xb ∈ Astar.bundle b ∧ yb ∈ Astar.bundle s ∧
          f {xb} ≤ 2 ∧ f (A.bundle b) ≤ 2 + 3 / 2) ∧
      (bigPlayers f A 2 (3 / 2)).card = 2 ∧
      (smallPlayers f A 2 (3 / 2)).card = 2 := by
  let f : Finset (Fin 14) → ℝ := weightedCoverage sgbCover sgbWeight
  have hf_sub : IsSubmodular f := isSubmodular_weightedCoverage sgbCover sgbWeight_nonneg
  have hf_mono : Monotone f := monotone_weightedCoverage sgbCover sgbWeight_nonneg
  have hf_0 : f ∅ = 0 := weightedCoverage_empty sgbCover sgbWeight
  let Q : Finset (Fin 14) := {4, 9}
  let A : PartialAllocation (Fin 4) (Fin 14) :=
    { bundle := fun p ↦ match p with
        | 0 => {0, 1}
        | 1 => {2, 3}
        | 2 => {4, 5, 6, 7, 8}
        | 3 => {9, 10, 11, 12, 13}
      pairwiseDisjoint := fun p₁ p₂ hne ↦ by
        fin_cases p₁ <;> fin_cases p₂ <;> first | exact absurd rfl hne | decide }
  let Astar : PartialAllocation (Fin 4) (Fin 14) :=
    { bundle := fun p ↦ match p with
        | 0 => {0, 6, 11}
        | 1 => {2, 7, 12}
        | 2 => {1, 4, 5, 13}
        | 3 => {3, 8, 9, 10}
      pairwiseDisjoint := fun p₁ p₂ hne ↦ by
        fin_cases p₁ <;> fin_cases p₂ <;> first | exact absurd rfl hne | decide }
  have hA_comp : A.IsComplete := by
    rw [PartialAllocation.isComplete_iff]
    intro j
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
  have hAstar_comp : Astar.IsComplete := by
    rw [PartialAllocation.isComplete_iff]
    intro j
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hstrict : f ({5, 6} : Finset (Fin 14)) < f {5} + f {6} := by
    unfold f weightedCoverage
    rw [show ({5, 6} : Finset (Fin 14)).biUnion sgbCover = {0, 6, 7} by decide,
      show ({5} : Finset (Fin 14)).biUnion sgbCover = {0, 6} by decide,
      show ({6} : Finset (Fin 14)).biUnion sgbCover = {0, 7} by decide]
    simp [sgbWeight]
  have hQ_val : f Q = 2 := by
    unfold f weightedCoverage
    rw [show Q.biUnion sgbCover = {0, 1} by decide]
    simp [sgbWeight]; norm_num
  have hA_val : ∀ p : Fin 4, f (A.bundle p) = match p with
      | 0 => 7 / 2 | 1 => 7 / 2 | 2 => 5 / 2 | 3 => 5 / 2 := fun p ↦ by
    unfold f weightedCoverage
    fin_cases p
    · rw [show (A.bundle 0).biUnion sgbCover = {2, 3} by decide]; simp [sgbWeight]; norm_num
    · rw [show (A.bundle 1).biUnion sgbCover = {4, 5} by decide]; simp [sgbWeight]; norm_num
    · rw [show (A.bundle 2).biUnion sgbCover = {0, 6, 7} by decide]; simp [sgbWeight]; norm_num
    · rw [show (A.bundle 3).biUnion sgbCover = {1, 8, 9} by decide]; simp [sgbWeight]; norm_num
  have hAstar_val : ∀ p : Fin 4, 5 ≤ f (Astar.bundle p) := fun p ↦ by
    unfold f weightedCoverage
    fin_cases p
    · rw [show (Astar.bundle 0).biUnion sgbCover = {0, 1, 2, 7, 9} by decide]
      simp [sgbWeight]; norm_num
    · rw [show (Astar.bundle 1).biUnion sgbCover = {0, 1, 4, 7, 9} by decide]
      simp [sgbWeight]; norm_num
    · rw [show (Astar.bundle 2).biUnion sgbCover = {0, 1, 3, 6, 9} by decide]
      simp [sgbWeight]; norm_num
    · rw [show (Astar.bundle 3).biUnion sgbCover = {0, 1, 5, 7, 8} by decide]
      simp [sgbWeight]; norm_num
  have hB_eq : bigPlayers f A 2 (3 / 2) = {0, 1} := by
    ext p
    rw [mem_bigPlayers]
    fin_cases p <;> simp [hA_val] <;> norm_num
  have hS_eq : smallPlayers f A 2 (3 / 2) = {2, 3} := by
    ext p
    rw [mem_smallPlayers]
    fin_cases p <;> simp [hA_val] <;> norm_num
  refine ⟨f, Q, A, Astar, hf_sub, hf_mono, hf_0, hstrict, hA_comp, hAstar_comp, hQ_val.le,
    hAstar_val, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [hA_val p]
    dsimp only [f, Q]
    fin_cases p <;> simp [A, sgb_mgQ] <;> norm_num
  · intro s hs
    rw [hS_eq] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have hW : outgoingItems A Astar 2 = {6, 7, 8} := by decide
      rw [hW]; simp [f, Q, sgb_mgQ]; norm_num
    · have hW : outgoingItems A Astar 3 = {11, 12, 13} := by decide
      rw [hW]; simp [f, Q, sgb_mgQ]; norm_num
  · intro b hb
    rw [hB_eq] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨0, 1, 2, by rw [hS_eq]; decide, by decide, rfl, by decide, by decide, ?_, ?_⟩
      · unfold f weightedCoverage
        rw [show ({0} : Finset (Fin 14)).biUnion sgbCover = {2} by decide]; simp [sgbWeight]
      · rw [hA_val 0]; norm_num
    · refine ⟨2, 3, 3, by rw [hS_eq]; decide, by decide, rfl, by decide, by decide, ?_, ?_⟩
      · unfold f weightedCoverage
        rw [show ({2} : Finset (Fin 14)).biUnion sgbCover = {4} by decide]; simp [sgbWeight]
      · rw [hA_val 1]; norm_num
  · rw [hB_eq]; decide
  · rw [hS_eq]; decide

/-! ### Non-Degenerate Submodular + Matroid Witness for Headline Theorems -/

private def headlineCover : Fin 4 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}
  | 3 => {0, 1}

private noncomputable def headlineWeight : Fin 3 → ℝ := fun _ ↦ 1

/-- Rank-2 uniform matroid `U_{2,4}` on `Fin 4`. -/
private noncomputable def uniformMatroid24 : Matroid (Fin 4) :=
  (IndepMatroid.ofFinset (Set.univ : Set (Fin 4)) (fun I : Finset (Fin 4) ↦ I.card ≤ 2)
    (by decide : (∅ : Finset (Fin 4)).card ≤ 2)
    (fun _ _ hJ hsub ↦ (Finset.card_le_card hsub).trans hJ)
    (fun I J _ hJ hlt ↦ by
      obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨e, heJ, heI, ?_⟩
      rw [Finset.card_insert_of_notMem heI]
      omega)
    (fun _ _ ↦ Set.subset_univ _)).matroid

/-- Partition matroid on `Fin 4` allowing at most one element from `{0, 1}` and at most one element
from `{2, 3}`. -/
private noncomputable def partitionMatroid24 : Matroid (Fin 4) :=
  let P01 : Finset (Fin 4) := {0, 1}
  let P23 : Finset (Fin 4) := {2, 3}
  (IndepMatroid.ofFinset (Set.univ : Set (Fin 4))
    (fun I : Finset (Fin 4) ↦ (I ∩ P01).card ≤ 1 ∧ (I ∩ P23).card ≤ 1)
    (by decide : ((∅ : Finset (Fin 4)) ∩ P01).card ≤ 1 ∧ ((∅ : Finset (Fin 4)) ∩ P23).card ≤ 1)
    (fun _ _ hJ hsub ↦ ⟨(Finset.card_le_card (Finset.inter_subset_inter_right hsub)).trans hJ.1,
      (Finset.card_le_card (Finset.inter_subset_inter_right hsub)).trans hJ.2⟩)
    (fun I J hI hJ hlt ↦ by
      have hsplit : ∀ S : Finset (Fin 4),
          S.card = (S ∩ P01).card + (S ∩ P23).card := fun S ↦ by
        have hdisj : Disjoint (S ∩ P01) (S ∩ P23) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left]
        have hunion : P01 ∪ P23 = Finset.univ := by decide
        rw [hunion, Finset.inter_univ]
      have hIeq := hsplit I
      have hJeq := hsplit J
      by_cases hA : (I ∩ P01).card < (J ∩ P01).card
      · obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hA
        have heJ' : e ∈ J := (Finset.mem_inter.mp heJ).1
        have he01 : e ∈ P01 := (Finset.mem_inter.mp heJ).2
        have heI' : e ∉ I := fun h ↦ heI (Finset.mem_inter.mpr ⟨h, he01⟩)
        have he23 : e ∉ P23 := by fin_cases e <;> simp [P01, P23] at he01 ⊢
        refine ⟨e, heJ', heI', ?_, ?_⟩
        · have h1 : insert e I ∩ P01 = insert e (I ∩ P01) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxI, hx01⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxI, hx01⟩
            · rintro (rfl | ⟨hxI, hx01⟩)
              · exact ⟨Or.inl rfl, he01⟩
              · exact ⟨Or.inr hxI, hx01⟩
          rw [h1, Finset.card_insert_of_notMem heI]; omega
        · have h2 : insert e I ∩ P23 = I ∩ P23 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxI, hx23⟩
              · exact absurd hx23 he23
              · exact ⟨hxI, hx23⟩
            · rintro ⟨hxI, hx23⟩
              exact ⟨Or.inr hxI, hx23⟩
          rw [h2]; exact hI.2
      · have hB : (I ∩ P23).card < (J ∩ P23).card := by omega
        obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
        have heJ' : e ∈ J := (Finset.mem_inter.mp heJ).1
        have he23 : e ∈ P23 := (Finset.mem_inter.mp heJ).2
        have heI' : e ∉ I := fun h ↦ heI (Finset.mem_inter.mpr ⟨h, he23⟩)
        have he01 : e ∉ P01 := by fin_cases e <;> simp [P01, P23] at he23 ⊢
        refine ⟨e, heJ', heI', ?_, ?_⟩
        · have h1 : insert e I ∩ P01 = I ∩ P01 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxI, hx01⟩
              · exact absurd hx01 he01
              · exact ⟨hxI, hx01⟩
            · rintro ⟨hxI, hx01⟩
              exact ⟨Or.inr hxI, hx01⟩
          rw [h1]; exact hI.1
        · have h2 : insert e I ∩ P23 = insert e (I ∩ P23) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxI, hx23⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxI, hx23⟩
            · rintro (rfl | ⟨hxI, hx23⟩)
              · exact ⟨Or.inl rfl, he23⟩
              · exact ⟨Or.inr hxI, hx23⟩
          rw [h2, Finset.card_insert_of_notMem heI]; omega)
    (fun _ _ ↦ Set.subset_univ _)).matroid

/-- Non-degenerate joint witness for Theorems 1.1, 1.3, 1.5 and Proposition 1.2 on a strictly
submodular
`2`-player, `4`-item weighted-coverage valuation and `k = 2` distinct nontrivial Mathlib matroids
(`uniformMatroid24` and `partitionMatroid24`, where `{0, 1}` is independent in `M 0` but dependent
in `M 1`). -/
theorem witness_submodular_and_matroid_headlines :
    ∃ (f : Finset (Fin 4) → ℝ) (M : Fin 2 → Matroid (Fin 4)),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      f ({0, 1} : Finset (Fin 4)) < f {0} + f {1} ∧
      (M 0).Indep (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
      ¬ (M 1).Indep (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
      3 ≤ optMin (Fin 2) (Fin 4) f ∧
      3 ≤ optMinConstrained (Fin 2) (Fin 4) f (matroidIntersectionFeasible M) ∧
      (∃ A : PartialAllocation (Fin 2) (Fin 4),
        A.IsComplete ∧ (2 / 5 : ℝ) * optMin (Fin 2) (Fin 4) f ≤ A.fMin f) ∧
      (∃ A : PartialAllocation (Fin 2) (Fin 4),
        A.allocated.card ≤ 3 ∧ (1 / 3 : ℝ) * optMinCard (Fin 2) (Fin 4) f 3 ≤ A.fMin f) ∧
      optLP (Fin 2) (Fin 4) f ≤ 3 * optMin (Fin 2) (Fin 4) f ∧
      optLPConstrained (Fin 2) (Fin 4) f (matroidIntersectionFeasible M) ≤
        5 * optMinConstrained (Fin 2) (Fin 4) f (matroidIntersectionFeasible M) := by
  let f : Finset (Fin 4) → ℝ := weightedCoverage headlineCover headlineWeight
  let M : Fin 2 → Matroid (Fin 4) :=
    fun i ↦ if i = 0 then uniformMatroid24 else partitionMatroid24
  have hw_nn : ∀ u : Fin 3, 0 ≤ headlineWeight u := fun _ ↦ by norm_num [headlineWeight]
  have hf_sub : IsSubmodular f := isSubmodular_weightedCoverage headlineCover hw_nn
  have hf_mono : Monotone f := monotone_weightedCoverage headlineCover hw_nn
  have hf_0 : f ∅ = 0 := weightedCoverage_empty headlineCover headlineWeight
  have hstrict : f ({0, 1} : Finset (Fin 4)) < f {0} + f {1} := by
    unfold f weightedCoverage
    rw [show ({0, 1} : Finset (Fin 4)).biUnion headlineCover = {0, 1, 2} by decide,
      show ({0} : Finset (Fin 4)).biUnion headlineCover = {0, 1} by decide,
      show ({1} : Finset (Fin 4)).biUnion headlineCover = {1, 2} by decide]
    simp [headlineWeight]; norm_num
  have hM0_ind : (M 0).Indep (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    change uniformMatroid24.Indep (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
    unfold uniformMatroid24
    rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]
    decide
  have hM1_not : ¬ (M 1).Indep (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    change ¬ partitionMatroid24.Indep (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
    unfold partitionMatroid24
    rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]
    decide
  let A₀ : PartialAllocation (Fin 2) (Fin 4) :=
    { bundle := fun p ↦ match p with | 0 => {0, 2} | 1 => {1, 3}
      pairwiseDisjoint := fun p₁ p₂ hne ↦ by
        fin_cases p₁ <;> fin_cases p₂ <;> first | exact absurd rfl hne | decide }
  have hA₀_val : 3 ≤ A₀.fMin f := by
    rw [PartialAllocation.le_fMin_iff]
    intro p
    unfold f weightedCoverage
    fin_cases p
    · rw [show (A₀.bundle 0).biUnion headlineCover = {0, 1, 2} by decide]; simp [headlineWeight]
    · rw [show (A₀.bundle 1).biUnion headlineCover = {0, 1, 2} by decide]; simp [headlineWeight]
  have hA₀_feas : ∀ p : Fin 2, matroidIntersectionFeasible M (A₀.bundle p) := by
    intro p i
    fin_cases i
    · change uniformMatroid24.Indep ((A₀.bundle p : Finset (Fin 4)) : Set (Fin 4))
      unfold uniformMatroid24
      rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]
      fin_cases p <;> decide
    · change partitionMatroid24.Indep ((A₀.bundle p : Finset (Fin 4)) : Set (Fin 4))
      unfold partitionMatroid24
      rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]
      fin_cases p <;> decide
  have hopt_ge3 : 3 ≤ optMin (Fin 2) (Fin 4) f :=
    hA₀_val.trans (fMin_le_optMin_of_monotone hf_mono A₀)
  have hoptC_ge3 : 3 ≤ optMinConstrained (Fin 2) (Fin 4) f (matroidIntersectionFeasible M) :=
    hA₀_val.trans (fMin_le_optMinConstrained f hA₀_feas)
  exact ⟨f, M, hf_sub, hf_mono, hf_0, hstrict, hM0_ind, hM1_not, hopt_ge3, hoptC_ge3,
    theorem_twoFifths_approx hf_sub hf_mono hf_0,
    prop_1_3_cardinality hf_sub hf_mono hf_0 3,
    theorem_integrality_gap_three hf_sub hf_mono hf_0,
    theorem_integrality_gap_five_matroids hf_sub hf_mono hf_0 M⟩

end NonVacuityWitnesses

end Papers.arxiv_2604_12417
