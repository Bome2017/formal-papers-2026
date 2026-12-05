module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_05190.CapacityThreePotential
public import Papers.arxiv_2608_05190.ReturnOrder

/-!
# The Capacity-Three Bridge and Torch Problem (Section 3)

Complete formalization of Section 3 of *"Some Generalizations of the Bridge and Torch Problem"*
(`arXiv:2608.05190v1`) by Pang Ern Thang and Gerard Sayson, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_05190.minCrossingTime_eq_self_of_le`: weak-capacity identity
  `minCrossingTime c n = n` whenever `1 ≤ n ≤ c`.
- `Papers.arxiv_2608_05190.reduceThreeBlock`,
  `Papers.arxiv_2608_05190.reduceThreeBlock_cost`: explicit 6-step reduction block from
  `canonicalState n k` to `canonicalState n (k - 6)` of total cost `2 * k + 6` for `9 ≤ k ≤ n`.
- `Papers.arxiv_2608_05190.exists_baseScheduleThree`,
  `Papers.arxiv_2608_05190.exists_optScheduleThree_canonicalState`,
  `Papers.arxiv_2608_05190.optCost_three_canonicalState_eq_pot3Cost`,
  `Papers.arxiv_2608_05190.minCrossingTime_three_eq_pot3Cost`: exact matching of optimal
  schedules with the DP potential `pot3Cost`.
- `Papers.arxiv_2608_05190.minCrossingTime_three_init`,
  `Papers.arxiv_2608_05190.minCrossingTime_three_base_seven_to_twelve`: exact values of
  `T_3(n)` for `1 ≤ n ≤ 12`.
- `Papers.arxiv_2608_05190.lemma6_counterexample_c3`: optimal capacity-`3` counterexample at
  `n = 6` to the literal universal reading of Lemma 6.
- `Papers.arxiv_2608_05190.AllReturnsLeFour`,
  `Papers.arxiv_2608_05190.optSchedule_three_no_slow_return`,
  `Papers.arxiv_2608_05190.optSchedule_three_allReturnsLeFour`: every return move in any
  optimal capacity-`3` schedule uses only people of crossing time at most `4`.
- `Papers.arxiv_2608_05190.optCost_three_canonicalState`,
  `Papers.arxiv_2608_05190.minCrossingTime_three_eq`,
  `Papers.arxiv_2608_05190.minCrossingTime_three_recurrence`: exact integer closed form and
  order-6 recurrence `T_3(n) = T_3(n - 6) + 2n + 6` for `n ≥ 13`.
- `Papers.arxiv_2608_05190.minCrossingTime_three_eq_real`,
  `Papers.arxiv_2608_05190.example_c3_table`: trigonometric closed form and values `T_3(1..20)`
  (OEIS `A392834`).

## Source correspondence

- General weak-capacity remark (Section 3): `minCrossingTime_eq_self_of_le`.
- Figure 5: `reduceThreeBlock`, `reduceThreeBlock_cost`.
- Proposition 5: `minCrossingTime_three_init`.
- Lemma 6: `lemma6_counterexample_c3`.
- Lemma 7: `optSchedule_three_no_slow_return`,
  `AllReturnsLeFour`, `optSchedule_three_allReturnsLeFour`.
- Proposition 8: `optCost_three_canonicalState`,
  `minCrossingTime_three_eq`, `minCrossingTime_three_recurrence`.
- Base block `T_3(7..12)`: `minCrossingTime_three_base_seven_to_twelve`.
- Theorem 4: `minCrossingTime_three_eq_real`,
  `minCrossingTime_three_init`.
- Example `c = 3` (OEIS `A392834`): `example_c3_table`.

## Formalization Notes

See `README.md#formalization-notes` for the literal universal statement of Lemma 6
(`lemma6_counterexample_c3` exhibits an optimal schedule for `c = 3, n = 6` in which a slower
fast person returns before person 1).
-/

public section

namespace Papers.arxiv_2608_05190

/-! ### General Weak-Capacity Identity -/

private lemma crossingTime_le_cost_of_mem_notMem {c n : ℕ} {u v : BridgeState n}
    (s : BridgeSchedule c n u v) {p : Fin n} (hu : p ∈ u.left) (hv : p ∉ v.left) :
    crossingTime p ≤ s.cost := by
  induction s with
  | nil => exact absurd hu hv
  | @cons u v w A h rest ih =>
    rw [BridgeSchedule.cost_cons]
    by_cases hpA : p ∈ A
    · exact le_trans (crossingTime_le_moveCost hpA) (Nat.le_add_right _ _)
    · have hp_mid : p ∈ v.left := by
        cases h with
        | forward => exact Finset.mem_sdiff.mpr ⟨hu, hpA⟩
        | backward => exact Finset.mem_union_left A hu
      exact le_trans (ih hp_mid hv) (Nat.le_add_left _ _)

/-- Whenever the bridge capacity `c` is at least the number of people `n ≥ 1`, all `n` people
cross in a single move and `minCrossingTime c n = n`. -/
theorem minCrossingTime_eq_self_of_le {c n : ℕ} (hn : 1 ≤ n) (hnc : n ≤ c) :
    minCrossingTime c n = n := by
  let pMax : Fin n := ⟨n - 1, by omega⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨pMax, Finset.mem_univ pMax⟩
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ c := by
    simpa [Finset.card_univ] using hnc
  have hstep' : BridgeStep c n (initialState n)
      ⟨(initialState n).left \ Finset.univ, .right⟩ Finset.univ := by
    rw [initialState_def]
    exact .forward Finset.Subset.rfl hne hcard
  have hterm : (⟨(initialState n).left \ Finset.univ, .right⟩ : BridgeState n) =
      terminalState n := by
    ext x
    · simp [initialState_def, terminalState_def]
    · rfl
  let s₀ : BridgeSchedule c n (initialState n) (terminalState n) :=
    .cons Finset.univ (hterm ▸ hstep') (.nil _)
  have hcost : s₀.cost = n := by
    simp only [s₀, BridgeSchedule.cost_cons, BridgeSchedule.cost_nil, Nat.add_zero]
    apply le_antisymm
    · exact moveCost_le_iff.mpr fun i _ ↦ crossingTime_le i
    · have hle := crossingTime_le_moveCost (Finset.mem_univ pMax)
      rw [crossingTime_def] at hle
      dsimp only [pMax] at hle
      omega
  rw [minCrossingTime_def]
  apply le_antisymm
  · exact (optCost_le s₀).trans_eq hcost
  · apply le_optCost_of_forall ⟨s₀⟩
    intro s
    have hmem : pMax ∈ (initialState n).left := by simp [initialState_def]
    have hnot : pMax ∉ (terminalState n).left := by simp [terminalState_def]
    have hle := crossingTime_le_cost_of_mem_notMem s hmem hnot
    rw [crossingTime_def] at hle
    dsimp only [pMax] at hle
    omega

/-! ### Six-Step Canonical Reduction Block for Capacity `c = 3` -/

private lemma card_triple_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))

private lemma moveCost_triple {n : ℕ} (a b c : Fin n) :
    moveCost ({a, b, c} : Finset (Fin n)) =
      max (crossingTime a) (max (crossingTime b) (crossingTime c)) := by
  rw [moveCost_def, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]

/-- Explicit 6-step canonical capacity-`3` reduction block from `canonicalState n k` to
`canonicalState n (k - 6)` for `9 ≤ k ≤ n`, executing `{1, 2, 3} → R`, `{1} → L`,
`{k - 2, k - 1, k} → R`, `{2} → L`, `{k - 5, k - 4, k - 3} → R`, `{3} → L`. -/
def reduceThreeBlock (n k : ℕ) (hk9 : 9 ≤ k) (hkn : k ≤ n) :
    BridgeSchedule 3 n (canonicalState n k) (canonicalState n (k - 6)) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩
  let pk6 : Fin n := ⟨k - 6, by omega⟩
  let pk5 : Fin n := ⟨k - 5, by omega⟩
  let pk4 : Fin n := ⟨k - 4, by omega⟩
  let pk3 : Fin n := ⟨k - 3, by omega⟩
  let pk2 : Fin n := ⟨k - 2, by omega⟩
  let pk1 : Fin n := ⟨k - 1, by omega⟩
  have hp0 : p0.val = 0 := rfl
  have hp1 : p1.val = 1 := rfl
  have hp2 : p2.val = 2 := rfl
  have hpk6 : pk6.val = k - 6 := rfl
  have hpk5 : pk5.val = k - 5 := rfl
  have hpk4 : pk4.val = k - 4 := rfl
  have hpk3 : pk3.val = k - 3 := rfl
  have hpk2 : pk2.val = k - 2 := rfl
  have hpk1 : pk1.val = k - 1 := rfl
  let L0 := (canonicalState n k).left
  let A1 : Finset (Fin n) := {p0, p1, p2}
  let L1 := L0 \ A1
  let A2 : Finset (Fin n) := {p0}
  let L2 := L1 ∪ A2
  let A3 : Finset (Fin n) := {pk3, pk2, pk1}
  let L3 := L2 \ A3
  let A4 : Finset (Fin n) := {p1}
  let L4 := L3 ∪ A4
  let A5 : Finset (Fin n) := {pk6, pk5, pk4}
  let L5 := L4 \ A5
  let A6 : Finset (Fin n) := {p2}
  have h1 : BridgeStep 3 n ⟨L0, .left⟩ ⟨L1, .right⟩ A1 := by
    refine .forward ?_ ⟨p0, by simp [A1]⟩ (card_triple_le_three p0 p1 p2)
    intro x hx
    simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [L0, canonicalState_def, Finset.mem_filter, Finset.mem_univ, true_and,
        hp0, hp1, hp2] <;> omega
  have h2 : BridgeStep 3 n ⟨L1, .right⟩ ⟨L2, .left⟩ A2 := by
    refine .backward ?_ ⟨p0, by simp [A2]⟩ (by simp [A2])
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [Finset.mem_compl, L1, A1]
  have h3 : BridgeStep 3 n ⟨L2, .left⟩ ⟨L3, .right⟩ A3 := by
    refine .forward ?_ ⟨pk3, by simp [A3]⟩ (card_triple_le_three pk3 pk2 pk1)
    intro x hx
    simp only [A3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [L2, L1, A1, L0, canonicalState_def, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, hp0, hp1, hp2, hpk3, hpk2, hpk1] <;> omega
  have h4 : BridgeStep 3 n ⟨L3, .right⟩ ⟨L4, .left⟩ A4 := by
    refine .backward ?_ ⟨p1, by simp [A4]⟩ (by simp [A4])
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [Finset.mem_compl, L3, L2, L1, A1, A2, A3, Fin.ext_iff, hp0, hp1, hp2]
  have h5 : BridgeStep 3 n ⟨L4, .left⟩ ⟨L5, .right⟩ A5 := by
    refine .forward ?_ ⟨pk6, by simp [A5]⟩ (card_triple_le_three pk6 pk5 pk4)
    intro x hx
    simp only [A5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [L4, L3, L2, L1, A1, A2, A3, A4, L0, canonicalState_def, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, hp0, hp1, hp2, hpk6, hpk5, hpk4,
        hpk3, hpk2, hpk1] <;> omega
  have h6 : BridgeStep 3 n ⟨L5, .right⟩ (canonicalState n (k - 6)) A6 := by
    have hL6 : L5 ∪ A6 = (canonicalState n (k - 6)).left := by
      ext x
      have hxlt := x.isLt
      simp only [L5, L4, L3, L2, L1, A1, A2, A3, A4, A5, A6, L0, canonicalState_def,
        Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hp0, hp1, hp2,
        hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]
      omega
    have h6' : BridgeStep 3 n ⟨L5, .right⟩ ⟨L5 ∪ A6, .left⟩ A6 := by
      refine .backward ?_ ⟨p2, by simp [A6]⟩ (by simp [A6])
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simp [Finset.mem_compl, L5, L4, L3, L2, L1, A1, A2, A3, A4, A5, Fin.ext_iff, hp0, hp1, hp2]
    have hst : (⟨L5 ∪ A6, .left⟩ : BridgeState n) = canonicalState n (k - 6) := by
      ext x
      · simp [hL6, canonicalState_def]
      · rfl
    exact hst ▸ h6'
  have hinit : (⟨L0, .left⟩ : BridgeState n) = canonicalState n k := by
    ext x
    · rfl
    · rfl
  exact .cons A1 (hinit ▸ h1)
    (.cons A2 h2 (.cons A3 h3 (.cons A4 h4 (.cons A5 h5 (.cons A6 h6 (.nil _))))))

/-- The 6-step capacity-`3` reduction block `reduceThreeBlock n k` has total crossing time
`2 * k + 6`. -/
theorem reduceThreeBlock_cost (n k : ℕ) (hk9 : 9 ≤ k) (hkn : k ≤ n) :
    (reduceThreeBlock n k hk9 hkn).cost = 2 * k + 6 := by
  dsimp only [reduceThreeBlock]
  simp only [BridgeSchedule.cost_cons, BridgeSchedule.cost_nil, moveCost_triple,
    moveCost_singleton, crossingTime_def, Nat.add_zero]
  omega

/-! ### Canonical Schedule Embedding and Base Schedules (`k = 1..12`) -/

private def finEmb {n k : ℕ} (hkn : k ≤ n) : Fin k ↪ Fin n :=
  ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩

private def liftState {n k : ℕ} (hkn : k ≤ n) (u : BridgeState k) : BridgeState n :=
  ⟨u.left.map (finEmb hkn), u.torch⟩

private lemma liftState_initial {n k : ℕ} (hkn : k ≤ n) :
    liftState hkn (initialState k) = canonicalState n k := by
  ext x
  · simp only [liftState, initialState_def, canonicalState_def, Finset.mem_map, Finset.mem_univ,
      true_and, Finset.mem_filter, finEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.isLt
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
  · simp [liftState, initialState_def, canonicalState_def]

private lemma liftState_terminal {n k : ℕ} (hkn : k ≤ n) :
    liftState hkn (terminalState k) = terminalState n := by
  ext x
  · simp [liftState, terminalState_def]
  · simp [liftState, terminalState_def]

private lemma map_sdiff_finEmb {n k : ℕ} (hkn : k ≤ n) (L A : Finset (Fin k)) :
    (L \ A).map (finEmb hkn) = L.map (finEmb hkn) \ A.map (finEmb hkn) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_sdiff]
  constructor
  · rintro ⟨y, ⟨hyL, hyA⟩, rfl⟩
    refine ⟨⟨y, hyL, rfl⟩, ?_⟩
    rintro ⟨z, hzA, hzy⟩
    exact hyA ((finEmb hkn).injective hzy ▸ hzA)
  · rintro ⟨⟨y, hyL, rfl⟩, hnot⟩
    refine ⟨y, ⟨hyL, fun hyA ↦ hnot ⟨y, hyA, rfl⟩⟩, rfl⟩

private lemma liftStep {c n k : ℕ} (hkn : k ≤ n) {u v : BridgeState k} {A : Finset (Fin k)}
    (h : BridgeStep c k u v A) :
    BridgeStep c n (liftState hkn u) (liftState hkn v) (A.map (finEmb hkn)) := by
  cases h with
  | @forward L A hsub hne hcap =>
    have hst : liftState hkn ⟨L \ A, .right⟩ =
        ⟨L.map (finEmb hkn) \ A.map (finEmb hkn), .right⟩ := by
      ext x
      · simp [liftState, map_sdiff_finEmb]
      · rfl
    rw [hst]
    exact .forward (Finset.map_subset_map.mpr hsub) hne.map (by simpa using hcap)
  | @backward L A hsub hne hcap =>
    have hsub' : A.map (finEmb hkn) ⊆ (L.map (finEmb hkn))ᶜ := by
      intro x hx
      rw [Finset.mem_compl]
      rcases Finset.mem_map.mp hx with ⟨y, hyA, rfl⟩
      rintro hxL
      rcases Finset.mem_map.mp hxL with ⟨z, hzL, hzy⟩
      have hyz : y = z := (finEmb hkn).injective hzy.symm
      exact Finset.mem_compl.mp (hsub hyA) (hyz ▸ hzL)
    have hst : liftState hkn ⟨L ∪ A, .left⟩ =
        ⟨L.map (finEmb hkn) ∪ A.map (finEmb hkn), .left⟩ := by
      ext x
      · simp [liftState, Finset.map_union]
      · rfl
    rw [hst]
    exact .backward hsub' hne.map (by simpa using hcap)

private def liftSchedule {c n k : ℕ} (hkn : k ≤ n) {u v : BridgeState k} :
    BridgeSchedule c k u v → BridgeSchedule c n (liftState hkn u) (liftState hkn v)
  | .nil u => .nil (liftState hkn u)
  | .cons A h rest => .cons (A.map (finEmb hkn)) (liftStep hkn h) (liftSchedule hkn rest)

private lemma moveCost_map_finEmb {n k : ℕ} (hkn : k ≤ n) (A : Finset (Fin k)) :
    moveCost (A.map (finEmb hkn)) = moveCost A := by
  rw [moveCost_def, moveCost_def, Finset.sup_map]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  simp [crossingTime_def, finEmb]

private lemma liftSchedule_cost {c n k : ℕ} (hkn : k ≤ n) {u v : BridgeState k}
    (s : BridgeSchedule c k u v) : (liftSchedule hkn s).cost = s.cost := by
  induction s with
  | nil => rfl
  | cons A h rest ih =>
    simp [liftSchedule, moveCost_map_finEmb, ih]

private def castSchedule {c n : ℕ} {u₁ u₂ v₁ v₂ : BridgeState n} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (s : BridgeSchedule c n u₁ v₁) : BridgeSchedule c n u₂ v₂ :=
  hu ▸ hv ▸ s

private lemma castSchedule_cost {c n : ℕ} {u₁ u₂ v₁ v₂ : BridgeState n}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (s : BridgeSchedule c n u₁ v₁) :
    (castSchedule hu hv s).cost = s.cost := by
  subst hu
  subst hv
  rfl

private lemma exists_canonicalSchedule_of_initial {c n k : ℕ} (hkn : k ≤ n)
    (s : BridgeSchedule c k (initialState k) (terminalState k)) :
    ∃ s' : BridgeSchedule c n (canonicalState n k) (terminalState n), s'.cost = s.cost :=
  ⟨castSchedule (liftState_initial hkn) (liftState_terminal hkn) (liftSchedule hkn s),
    (castSchedule_cost _ _ _).trans (liftSchedule_cost hkn s)⟩

private lemma exists_base_of_check {n k targetCost : ℕ} {moves : List (List ℕ)} (hkn : k ≤ n)
    (hchk : checkScheduleLists 3 k (initialState k) (terminalState k) moves targetCost = true)
    (hpot : pot3Cost (canonicalState n k) = (targetCost : ℤ)) :
    ∃ s : BridgeSchedule 3 n (canonicalState n k) (terminalState n),
      (s.cost : ℤ) = pot3Cost (canonicalState n k) := by
  obtain ⟨s₀, hs₀⟩ := exists_schedule_of_checkScheduleLists hchk
  obtain ⟨s, hs⟩ := exists_canonicalSchedule_of_initial hkn s₀
  exact ⟨s, by rw [hs, hs₀, hpot]⟩

private lemma pot3Cost_canonicalState_val {n k : ℕ} (hk7 : 7 ≤ k) (hkn : k ≤ n) (val : ℤ)
    (hval : 36 * val = 6 * (k : ℤ) ^ 2 + 72 * (k : ℤ) - 181 +
      (if k % 2 = 0 then 9 else -9) + (if k % 3 = 0 then -8 else 4)) :
    pot3Cost (canonicalState n k) = val := by
  have h := pot3Cost_canonicalState_eq hk7 hkn
  omega

/-- Existence of an explicit capacity-`3` schedule from `canonicalState n k` to `terminalState n`
achieving cost `pot3Cost (canonicalState n k)` for every base size `1 ≤ k ≤ 12` (`k ≤ n`). -/
theorem exists_baseScheduleThree (n k : ℕ) (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hkn : k ≤ n) :
    ∃ s : BridgeSchedule 3 n (canonicalState n k) (terminalState n),
      (s.cost : ℤ) = pot3Cost (canonicalState n k) := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_base_of_check hkn (moves := [[1]]) (by decide)
      (pot3Cost_canonicalState_init (by omega) (by omega) hkn)
  · exact exists_base_of_check hkn (moves := [[1, 2]]) (by decide)
      (pot3Cost_canonicalState_init (by omega) (by omega) hkn)
  · exact exists_base_of_check hkn (moves := [[1, 2, 3]]) (by decide)
      (pot3Cost_canonicalState_init (by omega) (by omega) hkn)
  · exact exists_base_of_check hkn (moves := [[1, 2], [1], [1, 3, 4]]) (by decide)
      (pot3Cost_canonicalState_init (by omega) (by omega) hkn)
  · exact exists_base_of_check hkn (moves := [[1, 2, 3], [1], [1, 4, 5]]) (by decide)
      (pot3Cost_canonicalState_init (by omega) (by omega) hkn)
  · exact exists_base_of_check hkn
      (moves := [[1, 2], [1], [1, 3, 4], [1], [1, 5, 6]]) (by decide)
      (pot3Cost_canonicalState_init (by omega) (by omega) hkn)
  · exact exists_base_of_check hkn
      (moves := [[1, 4, 5], [1], [1, 2, 3], [1], [1, 6, 7]]) (by decide)
      (pot3Cost_canonicalState_val (by omega) hkn 17 (by norm_num))
  · exact exists_base_of_check hkn
      (moves := [[1, 2], [1], [6, 7, 8], [2], [1, 2, 3], [1], [1, 4, 5]]) (by decide)
      (pot3Cost_canonicalState_val (by omega) hkn 22 (by norm_num))
  · exact exists_base_of_check hkn
      (moves := [[1, 2, 3], [1], [7, 8, 9], [2], [1, 2, 4], [1], [1, 5, 6]]) (by decide)
      (pot3Cost_canonicalState_val (by omega) hkn 26 (by norm_num))
  · exact exists_base_of_check hkn
      (moves := [[1, 2], [1], [8, 9, 10], [2], [1, 2, 3], [1], [1, 4, 5], [1], [1, 6, 7]])
      (by decide) (pot3Cost_canonicalState_val (by omega) hkn 32 (by norm_num))
  · exact exists_base_of_check hkn
      (moves := [[1, 2, 3], [1], [9, 10, 11], [2], [1, 2, 4], [1], [1, 5, 6], [1], [1, 7, 8]])
      (by decide) (pot3Cost_canonicalState_val (by omega) hkn 37 (by norm_num))
  · exact exists_base_of_check hkn
      (moves := [[1, 2], [1], [7, 8, 9], [2], [1, 2, 3], [1], [10, 11, 12], [2],
        [1, 2, 4], [1], [1, 5, 6]])
      (by decide) (pot3Cost_canonicalState_val (by omega) hkn 43 (by norm_num))

private lemma pot3Cost_canonicalState_step {n k : ℕ} (hk13 : 13 ≤ k) (hkn : k ≤ n) :
    pot3Cost (canonicalState n k) = pot3Cost (canonicalState n (k - 6)) + 2 * (k : ℤ) + 6 := by
  have h1 := pot3Cost_canonicalState_eq (n := n) (k := k) (by omega) hkn
  have h2 := pot3Cost_canonicalState_eq (n := n) (k := k - 6) (by omega) (by omega)
  have hm2 : (k - 6) % 2 = k % 2 := by omega
  have hm3 : (k - 6) % 3 = k % 3 := by omega
  have hsub : ((k - 6 : ℕ) : ℤ) = (k : ℤ) - 6 := Nat.cast_sub (by omega)
  rw [hm2, hm3, hsub] at h2
  split_ifs at h1 h2 <;> nlinarith

/-- For every `1 ≤ k ≤ n`, there exists a capacity-`3` schedule from `canonicalState n k` to
`terminalState n` whose cost equals `pot3Cost (canonicalState n k)`. -/
theorem exists_optScheduleThree_canonicalState {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ s : BridgeSchedule 3 n (canonicalState n k) (terminalState n),
      (s.cost : ℤ) = pot3Cost (canonicalState n k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk12 : k ≤ 12
    · exact exists_baseScheduleThree n k hk1 hk12 hkn
    · obtain ⟨s', hs'⟩ := ih (k - 6) (by omega) (by omega) (by omega)
      refine ⟨(reduceThreeBlock n k (by omega) hkn).append s', ?_⟩
      rw [BridgeSchedule.cost_append, reduceThreeBlock_cost n k (by omega) hkn,
        pot3Cost_canonicalState_step (by omega) hkn]
      push_cast
      omega

/-- Exact equality between optimal capacity-`3` cost from `canonicalState n k` to
`terminalState n` and the DP potential `pot3Cost (canonicalState n k)` for all `1 ≤ k ≤ n`. -/
theorem optCost_three_canonicalState_eq_pot3Cost {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (optCost 3 n (canonicalState n k) (terminalState n) : ℤ) =
      pot3Cost (canonicalState n k) := by
  obtain ⟨s, hs⟩ := exists_optScheduleThree_canonicalState hk1 hkn
  have hle : optCost 3 n (canonicalState n k) (terminalState n) ≤ s.cost := optCost_le s
  have hge : s.cost ≤ optCost 3 n (canonicalState n k) (terminalState n) := by
    apply le_optCost_of_forall ⟨s⟩
    intro s'
    have hpot := pot3_schedule s'
    rw [pot3Cost_terminal, add_zero] at hpot
    omega
  omega

private lemma initialState_eq_canonicalState (n : ℕ) :
    initialState n = canonicalState n n := by
  ext i
  · simp [initialState_def, canonicalState_def]
  · rfl

/-- Exact equality between `minCrossingTime 3 n` and `pot3Cost (initialState n)` for `n ≥ 1`. -/
theorem minCrossingTime_three_eq_pot3Cost {n : ℕ} (hn : 1 ≤ n) :
    (minCrossingTime 3 n : ℤ) = pot3Cost (initialState n) := by
  rw [minCrossingTime_def, initialState_eq_canonicalState n]
  exact optCost_three_canonicalState_eq_pot3Cost hn le_rfl

/-! ### Exact Closed Form, Recurrence, Initial Values, and Lemma 6 Counterexample -/

/-- Closed-form integer identity for optimal capacity-`3` cost from `canonicalState n k` to
`terminalState n` when `7 ≤ k ≤ n`. -/
theorem optCost_three_canonicalState {n k : ℕ} (hk7 : 7 ≤ k) (hkn : k ≤ n) :
    36 * (optCost 3 n (canonicalState n k) (terminalState n) : ℤ) =
      6 * (k : ℤ) ^ 2 + 72 * (k : ℤ) - 181 +
        (if k % 2 = 0 then 9 else -9) + (if k % 3 = 0 then -8 else 4) := by
  rw [optCost_three_canonicalState_eq_pot3Cost (by omega) hkn]
  exact pot3Cost_canonicalState_eq hk7 hkn

/-- Closed-form integer identity for `minCrossingTime 3 n` when `n ≥ 7`. -/
theorem minCrossingTime_three_eq {n : ℕ} (hn : 7 ≤ n) :
    36 * (minCrossingTime 3 n : ℤ) =
      6 * (n : ℤ) ^ 2 + 72 * (n : ℤ) - 181 +
        (if n % 2 = 0 then 9 else -9) + (if n % 3 = 0 then -8 else 4) := by
  rw [minCrossingTime_def, initialState_eq_canonicalState n]
  exact optCost_three_canonicalState hn le_rfl

/-- Order-6 recurrence `minCrossingTime 3 n = minCrossingTime 3 (n - 6) + 2 * n + 6` for all
`n ≥ 13`. -/
theorem minCrossingTime_three_recurrence {n : ℕ} (hn : 13 ≤ n) :
    minCrossingTime 3 n = minCrossingTime 3 (n - 6) + 2 * n + 6 := by
  have h1 := minCrossingTime_three_eq (n := n) (by omega)
  have h2 := minCrossingTime_three_eq (n := n - 6) (by omega)
  have hm2 : (n - 6) % 2 = n % 2 := by omega
  have hm3 : (n - 6) % 3 = n % 3 := by omega
  have hsub : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := Nat.cast_sub (by omega)
  rw [hm2, hm3, hsub] at h2
  suffices (minCrossingTime 3 n : ℤ) = (minCrossingTime 3 (n - 6) : ℤ) + 2 * (n : ℤ) + 6 by
    exact_mod_cast this
  split_ifs at h1 h2 <;> nlinarith

private lemma minCrossingTime_three_of_pot3 {n val : ℕ} (hn : 1 ≤ n)
    (hpot : pot3Cost (canonicalState n n) = (val : ℤ)) : minCrossingTime 3 n = val := by
  have h := minCrossingTime_three_eq_pot3Cost hn
  rw [initialState_eq_canonicalState n, hpot] at h
  exact_mod_cast h

/-- Exact initial values `minCrossingTime 3 n` for `1 ≤ n ≤ 6`: `1, 2, 3, 7, 9, 14`. -/
theorem minCrossingTime_three_init :
    minCrossingTime 3 1 = 1 ∧ minCrossingTime 3 2 = 2 ∧ minCrossingTime 3 3 = 3 ∧
    minCrossingTime 3 4 = 7 ∧ minCrossingTime 3 5 = 9 ∧ minCrossingTime 3 6 = 14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact minCrossingTime_three_of_pot3 (by omega)
      (pot3Cost_canonicalState_init (by omega) (by omega) le_rfl)
  · exact minCrossingTime_three_of_pot3 (by omega)
      (pot3Cost_canonicalState_init (by omega) (by omega) le_rfl)
  · exact minCrossingTime_three_of_pot3 (by omega)
      (pot3Cost_canonicalState_init (by omega) (by omega) le_rfl)
  · exact minCrossingTime_three_of_pot3 (by omega)
      (pot3Cost_canonicalState_init (by omega) (by omega) le_rfl)
  · exact minCrossingTime_three_of_pot3 (by omega)
      (pot3Cost_canonicalState_init (by omega) (by omega) le_rfl)
  · exact minCrossingTime_three_of_pot3 (by omega)
      (pot3Cost_canonicalState_init (by omega) (by omega) le_rfl)

private lemma minCrossingTime_three_of_eq {n val : ℕ} (hn : 7 ≤ n)
    (hval : 36 * (val : ℤ) = 6 * (n : ℤ) ^ 2 + 72 * (n : ℤ) - 181 +
      (if n % 2 = 0 then 9 else -9) + (if n % 3 = 0 then -8 else 4)) :
    minCrossingTime 3 n = val := by
  have h := minCrossingTime_three_eq hn
  omega

/-- Exact base-block values `minCrossingTime 3 n` for `7 ≤ n ≤ 12`: `17, 22, 26, 32, 37, 43`. -/
theorem minCrossingTime_three_base_seven_to_twelve :
    minCrossingTime 3 7 = 17 ∧ minCrossingTime 3 8 = 22 ∧ minCrossingTime 3 9 = 26 ∧
    minCrossingTime 3 10 = 32 ∧ minCrossingTime 3 11 = 37 ∧ minCrossingTime 3 12 = 43 :=
  ⟨minCrossingTime_three_of_eq (by omega) (by norm_num),
   minCrossingTime_three_of_eq (by omega) (by norm_num),
   minCrossingTime_three_of_eq (by omega) (by norm_num),
   minCrossingTime_three_of_eq (by omega) (by norm_num),
   minCrossingTime_three_of_eq (by omega) (by norm_num),
   minCrossingTime_three_of_eq (by omega) (by norm_num)⟩

/-- Optimal capacity-`3` schedule for `n = 6` attaining cost `14 = minCrossingTime 3 6` in which a
return move is made by a person slower than the fastest person on the right bank. -/
theorem lemma6_counterexample_c3 :
    ∃ s : BridgeSchedule 3 6 (initialState 6) (terminalState 6),
      s.cost = minCrossingTime 3 6 ∧ ¬ AllReturnsFastestOnRight s :=
  ⟨lemma6CounterexampleC3,
    lemma6CounterexampleC3_cost.trans minCrossingTime_three_init.2.2.2.2.2.symm,
    not_allReturnsFastestOnRight_lemma6CounterexampleC3⟩

/-! ### Fast-Return Property of All Optimal Capacity-`3` Schedules -/

private lemma one_le_of_hasSlowReturn {c n : ℕ} {u v : BridgeState n}
    {s : BridgeSchedule c n u v} (hslow : s.hasSlowReturn) : 1 ≤ n := by
  cases s with
  | nil => simp at hslow
  | cons A h _ =>
    obtain ⟨i, _⟩ := h.nonempty
    have := i.isLt
    omega

/-- No optimal capacity-`3` schedule from `initialState n` to `terminalState n` contains a
return trip of crossing time at least `5`. -/
theorem optSchedule_three_no_slow_return {n : ℕ}
    {s : BridgeSchedule 3 n (initialState n) (terminalState n)}
    (hopt : s.cost = minCrossingTime 3 n) : ¬ s.hasSlowReturn := by
  intro hslow
  have hn : 1 ≤ n := one_le_of_hasSlowReturn hslow
  have hstrict := pot3_schedule_of_hasSlowReturn hslow
  rw [pot3Cost_terminal, add_zero, hopt] at hstrict
  have hmin := minCrossingTime_three_eq_pot3Cost hn
  omega

/-- Every return trip (`right → left`) in the schedule carries only people of crossing time at
most `4` (in particular, the fastest person on the right bank has crossing time at most `4`). -/
def AllReturnsLeFour {c n : ℕ} : {u v : BridgeState n} → BridgeSchedule c n u v → Prop
  | _, _, .nil _ => True
  | ⟨L, torch⟩, _, .cons A _ rest =>
    (torch = .right → (∀ i ∈ A, crossingTime i ≤ 4) ∧ ∃ j ∈ Lᶜ, crossingTime j ≤ 4) ∧
      AllReturnsLeFour rest

@[simp]
theorem allReturnsLeFour_nil {c n : ℕ} (u : BridgeState n) :
    AllReturnsLeFour (BridgeSchedule.nil u : BridgeSchedule c n u u) :=
  trivial

@[simp]
theorem allReturnsLeFour_cons {c n : ℕ} {u v w : BridgeState n}
    (A : Finset (Fin n)) (h : BridgeStep c n u v A) (rest : BridgeSchedule c n v w) :
    AllReturnsLeFour (BridgeSchedule.cons A h rest) ↔
      (u.torch = .right → (∀ i ∈ A, crossingTime i ≤ 4) ∧ ∃ j ∈ u.leftᶜ, crossingTime j ≤ 4) ∧
        AllReturnsLeFour rest := by
  cases u
  rfl

private lemma allReturnsLeFour_of_not_hasSlowReturn {c n : ℕ} {u v : BridgeState n}
    (s : BridgeSchedule c n u v) (hns : ¬ s.hasSlowReturn) : AllReturnsLeFour s := by
  induction s with
  | nil u => exact allReturnsLeFour_nil u
  | cons A h rest ih =>
    rw [BridgeSchedule.hasSlowReturn_cons, not_or] at hns
    rw [allReturnsLeFour_cons]
    refine ⟨fun htorch ↦ ?_, ih hns.2⟩
    have hle4 : moveCost A ≤ 4 := by
      by_contra! h5
      exact hns.1 ⟨htorch, h5⟩
    have hall : ∀ i ∈ A, crossingTime i ≤ 4 := moveCost_le_iff.mp hle4
    refine ⟨hall, ?_⟩
    cases h with
    | forward => cases htorch
    | backward hsub hne _ =>
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, hsub hj, hall j hj⟩

/-- In every optimal capacity-`3` schedule from `initialState n` to `terminalState n`, every
return trip carries only people of crossing time at most `4`, and the fastest available person on
the right bank has crossing time at most `4`. -/
theorem optSchedule_three_allReturnsLeFour {n : ℕ}
    {s : BridgeSchedule 3 n (initialState n) (terminalState n)}
    (hopt : s.cost = minCrossingTime 3 n) : AllReturnsLeFour s :=
  allReturnsLeFour_of_not_hasSlowReturn s (optSchedule_three_no_slow_return hopt)

/-! ### Trigonometric Closed Form and Example Table (`n = 1..20`) -/

private lemma cos_two_mul_pi_div_three (n : ℕ) :
    Real.cos (2 * (n : ℝ) * Real.pi / 3) = if n % 3 = 0 then 1 else -1 / 2 := by
  set q := n / 3
  set r := n % 3
  have hn : n = r + 3 * q := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have harg : 2 * (n : ℝ) * Real.pi / 3 =
      2 * (r : ℝ) * Real.pi / 3 + (q : ℤ) * (2 * Real.pi) := by
    rw [hn]
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  rcases hr with hr0 | hr1 | hr2
  · rw [hr0]
    simp
  · rw [hr1]
    simp only [one_ne_zero, ↓reduceIte, Nat.cast_one]
    have h1 : 2 * (1 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  · rw [hr2]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    have h2 : 2 * (2 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h2, Real.cos_add_pi, Real.cos_pi_div_three]
    ring

private lemma neg_one_pow_eq_ite (n : ℕ) :
    (-1 : ℝ) ^ n = if n % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    have h2 : k + k = 2 * k := by omega
    rw [hmod, h2, pow_mul]
    norm_num
  · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), pow_add, pow_mul]
    norm_num

/-- Real trigonometric closed form for `minCrossingTime 3 n` when `n ≥ 7`:
`T_3(n) = n^2 / 6 + 2n - 181/36 + (-1)^n / 4 - (2/9) * cos(2nπ / 3)`. -/
theorem minCrossingTime_three_eq_real {n : ℕ} (hn : 7 ≤ n) :
    (minCrossingTime 3 n : ℝ) =
      (n : ℝ) ^ 2 / 6 + 2 * (n : ℝ) - 181 / 36 + (-1 : ℝ) ^ n / 4 -
        (2 / 9) * Real.cos (2 * (n : ℝ) * Real.pi / 3) := by
  have hz := minCrossingTime_three_eq hn
  rw [neg_one_pow_eq_ite, cos_two_mul_pi_div_three]
  split_ifs at hz ⊢
  · have hr : (36 : ℝ) * (minCrossingTime 3 n : ℝ) =
        6 * (n : ℝ) ^ 2 + 72 * (n : ℝ) - 181 + 9 + (-8) := by
      exact_mod_cast hz
    linarith
  · have hr : (36 : ℝ) * (minCrossingTime 3 n : ℝ) =
        6 * (n : ℝ) ^ 2 + 72 * (n : ℝ) - 181 + 9 + 4 := by
      exact_mod_cast hz
    linarith
  · have hr : (36 : ℝ) * (minCrossingTime 3 n : ℝ) =
        6 * (n : ℝ) ^ 2 + 72 * (n : ℝ) - 181 + (-9) + (-8) := by
      exact_mod_cast hz
    linarith
  · have hr : (36 : ℝ) * (minCrossingTime 3 n : ℝ) =
        6 * (n : ℝ) ^ 2 + 72 * (n : ℝ) - 181 + (-9) + 4 := by
      exact_mod_cast hz
    linarith

/-- Explicit table of `minCrossingTime 3 n` for `n = 1, ..., 20` (OEIS `A392834`):
`[1, 2, 3, 7, 9, 14, 17, 22, 26, 32, 37, 43, 49, 56, 62, 70, 77, 85, 93, 102]`. -/
theorem example_c3_table :
    (List.range 20).map (fun i ↦ minCrossingTime 3 (i + 1)) =
      [1, 2, 3, 7, 9, 14, 17, 22, 26, 32, 37, 43, 49, 56, 62, 70, 77, 85, 93, 102] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := minCrossingTime_three_init
  obtain ⟨h7, h8, h9, h10, h11, h12⟩ := minCrossingTime_three_base_seven_to_twelve
  have h13 : minCrossingTime 3 13 = 49 := by
    rw [minCrossingTime_three_recurrence (by omega)]
    norm_num [h7]
  have h14 : minCrossingTime 3 14 = 56 := by
    rw [minCrossingTime_three_recurrence (by omega)]
    norm_num [h8]
  have h15 : minCrossingTime 3 15 = 62 := by
    rw [minCrossingTime_three_recurrence (by omega)]
    norm_num [h9]
  have h16 : minCrossingTime 3 16 = 70 := by
    rw [minCrossingTime_three_recurrence (by omega)]
    norm_num [h10]
  have h17 : minCrossingTime 3 17 = 77 := by
    rw [minCrossingTime_three_recurrence (by omega)]
    norm_num [h11]
  have h18 : minCrossingTime 3 18 = 85 := by
    rw [minCrossingTime_three_recurrence (by omega)]
    norm_num [h12]
  have h19 : minCrossingTime 3 19 = 93 := by
    rw [minCrossingTime_three_recurrence (by omega)]
    norm_num [h13]
  have h20 : minCrossingTime 3 20 = 102 := by
    rw [minCrossingTime_three_recurrence (by omega)]
    norm_num [h14]
  have hrange : List.range 20 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by
    decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil, Nat.zero_add, Nat.reduceAdd,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]

end Papers.arxiv_2608_05190
