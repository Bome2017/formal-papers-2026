module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Georgios Birmpas, Georgios
   Chionas, Piotr Krysta, "Position Auctions with a Capacity Constraint", arXiv:2605.12040,
   https://arxiv.org/abs/2605.12040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12040.Defs
public import Papers.arxiv_2605_12040.AugmGreedy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Augmented Greedy Mechanisms

Formalizes reusable single-step evaluation lemmas for the augmented greedy state machine and the
lower-bound constructions of Section 3 (`prp:bad_instance_main_result_1`, `thm:main_approx` lower
bound) and Section 4 (`prop:ubfix` lower bounds of `4` and `8`).

## Main results

* `augmGreedyStep_empty_fit`, `augmGreedyStep_empty_stop`, `augmGreedyStep_occ_replace`,
  `augmGreedyStep_occ_reject`, `augmGreedyStep_occ_stop`, `augmGreedyStep_active_empty`:
  clean single-step evaluation lemmas for the augmented greedy state machine.
* `prop_bad_instance_mech1`: **Proposition 1 (`prp:bad_instance_main_result_1`,
  `main.tex:335-337`)**, Mechanism 1 (both literal and repaired) has unbounded approximation ratio,
  witnessed even on strictly positive matching instances.
* `theorem_main_approx_lower`: **Theorem 1 (`thm:main_approx`, `main.tex:412-414,438-440`, lower
  bound)**, Mechanism 2 (both literal and repaired) cannot achieve a better approximation than `3`.
* `prop_ubfix_lower_position_auction`, `prop_ubfix_lower_general`: **Proposition 3 (`prop:ubfix`,
  `main.tex:576-578,607-638`, lower bounds)**, Mechanism 4 cannot beat factor `4` for position
  auctions or factor `8` for general capacity-constrained matching.
-/

public section

namespace Papers.arxiv_2605_12040

/-! ### Reusable Single-Step Evaluation Lemmas -/

/-- Step evaluation when `active` is empty: sets `halted := true`. -/
theorem augmGreedyStep_active_empty {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k}
    (hh : st.halted = false) (he : st.active = ∅) :
    augmGreedyStep mode inst st = { st with halted := true } :=
  augmGreedyStep_of_empty mode inst hh (by rw [he]; exact Finset.not_nonempty_empty)

/-- Step evaluation when minimum active pair `p` sees an empty slot and fits. -/
theorem augmGreedyStep_empty_fit {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} {p : Fin n × Fin k}
    (hh : st.halted = false) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = none) (hfit : inst.size p.1 ≤ st.remCap) :
    augmGreedyStep mode inst st =
      { occ := Function.update st.occ p.2 (some p.1)
        examined := insert p st.examined
        active := (st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)
        remCap := st.remCap - inst.size p.1
        stopPair := none
        lastPopped := some p
        halted := false } :=
  augmGreedyStep_none_fit mode inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hfit

/-- Step evaluation when minimum active pair `p` sees an empty slot, does not fit, and halts. -/
theorem augmGreedyStep_empty_stop {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} {p : Fin n × Fin k}
    (hh : st.halted = false) (hstop : mode.stopOnFail = true) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = none) (hnf : ¬ inst.size p.1 ≤ st.remCap) :
    augmGreedyStep mode inst st =
      { st with stopPair := some p, lastPopped := some p, halted := true } :=
  augmGreedyStep_none_fail_stop mode inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hnf hstop

/-- Step evaluation when minimum active pair `p` replaces occupant `ip` at `p.2`. -/
theorem augmGreedyStep_occ_replace {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} {p : Fin n × Fin k} {ip : Fin n}
    (hh : st.halted = false) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = some ip)
    (hfit : mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip))
    (hrep : mode.replaces inst p.1 ip p.2) :
    augmGreedyStep mode inst st =
      { occ := Function.update st.occ p.2 (some p.1)
        examined := insert p st.examined
        active := (st.active.erase p).filter (fun q ↦ q.1 ≠ p.1) ∪
          Finset.univ.filter (fun q : Fin n × Fin k ↦ q.1 = ip ∧ q ∉ insert p st.examined)
        remCap := st.remCap + inst.size ip - inst.size p.1
        stopPair := none
        lastPopped := some p
        halted := false } :=
  augmGreedyStep_some_replace mode inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hfit hrep

/-- Step evaluation when minimum active pair `p` fits at occupied `p.2` without replacing `ip`. -/
theorem augmGreedyStep_occ_reject {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} {p : Fin n × Fin k} {ip : Fin n}
    (hh : st.halted = false) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = some ip)
    (hfit : mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip))
    (hnrep : ¬ mode.replaces inst p.1 ip p.2) :
    augmGreedyStep mode inst st =
      { st with
        examined := insert p st.examined
        active := st.active.erase p
        lastPopped := some p } :=
  augmGreedyStep_some_reject mode inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hfit hnrep

/-- Step evaluation when minimum active pair `p` does not fit at occupied `p.2` and halts. -/
theorem augmGreedyStep_occ_stop {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} {p : Fin n × Fin k} {ip : Fin n}
    (hh : st.halted = false) (hstop : mode.stopOnFail = true) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = some ip)
    (hnf : ¬ mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip)) :
    augmGreedyStep mode inst st =
      { st with stopPair := some p, lastPopped := some p, halted := true } :=
  augmGreedyStep_some_fail_stop mode inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hnf hstop

/-- Step evaluation when minimum active pair `p` does not fit at occupied `p.2` and skips
(`stopOnFail = false`, Appendix B). -/
theorem augmGreedyStep_occ_skip {n k : ℕ} (mode : AugmGreedyMode)
    (inst : MatchingInstance n k) {st : AugmGreedyState n k} {p : Fin n × Fin k} {ip : Fin n}
    (hh : st.halted = false) (hskip : mode.stopOnFail = false) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = some ip)
    (hnf : ¬ mode.fitsOccupied st.remCap (inst.size p.1) (inst.size ip)) :
    augmGreedyStep mode inst st =
      { st with
        examined := insert p st.examined
        active := st.active.erase p
        lastPopped := some p } :=
  augmGreedyStep_some_fail_cont mode inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hnf hskip

/-- Step evaluation for Reading-A Mechanism 3: empty slot and fits. -/
theorem augmGreedyFixStepReadingA_empty_fit {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} {p : Fin n × Fin k}
    (hh : st.halted = false) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = none) (hfit : inst.size p.1 ≤ st.remCap) :
    augmGreedyFixStepReadingA inst st =
      { occ := Function.update st.occ p.2 (some p.1)
        prevAssigned := insert p st.prevAssigned
        active := (st.active.erase p).filter (fun q ↦ q.1 ≠ p.1)
        remCap := st.remCap - inst.size p.1
        halted := false } :=
  augmGreedyFixStepReadingA_none_fit inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hfit

/-- Step evaluation for Reading-A Mechanism 3: occupied slot, fits, replaces. -/
theorem augmGreedyFixStepReadingA_occ_replace {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} {p : Fin n × Fin k} {ip : Fin n}
    (hh : st.halted = false) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = some ip) (hfit : inst.size p.1 ≤ st.remCap)
    (hrep : AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2) :
    augmGreedyFixStepReadingA inst st =
      { occ := Function.update st.occ p.2 (some p.1)
        prevAssigned := insert p st.prevAssigned
        active := (st.active.erase p).filter (fun q ↦ q.1 ≠ p.1) ∪
          Finset.univ.filter (fun q : Fin n × Fin k ↦ q.1 = ip ∧ q ∉ insert p st.prevAssigned)
        remCap := st.remCap + inst.size ip - inst.size p.1
        halted := false } :=
  augmGreedyFixStepReadingA_some_replace inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hfit hrep

/-- Step evaluation for Reading-A Mechanism 3: occupied slot, fits, rejects. -/
theorem augmGreedyFixStepReadingA_occ_reject {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} {p : Fin n × Fin k} {ip : Fin n}
    (hh : st.halted = false) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = some ip) (hfit : inst.size p.1 ≤ st.remCap)
    (hnrep : ¬ AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2) :
    augmGreedyFixStepReadingA inst st = { st with active := st.active.erase p } :=
  augmGreedyFixStepReadingA_some_reject inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hfit hnrep

/-- Step evaluation for Reading-A Mechanism 3: occupied slot, does not fit, halts. -/
theorem augmGreedyFixStepReadingA_occ_stop {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyStateReadingA n k} {p : Fin n × Fin k} {ip : Fin n}
    (hh : st.halted = false) (hp : p ∈ st.active)
    (hmin : ∀ q ∈ st.active, q = p ∨ pairLt inst p q)
    (hocc : st.occ p.2 = some ip) (hnf : ¬ inst.size p.1 ≤ st.remCap) :
    augmGreedyFixStepReadingA inst st = { st with halted := true } :=
  augmGreedyFixStepReadingA_some_fail inst hh ⟨p, hp⟩
    (minPair_eq_of_mem_of_le inst st.active ⟨p, hp⟩ hp hmin) hocc hnf

/-! ### Proposition 1 (`prp:bad_instance_main_result_1`): Unbounded Ratio for Mechanism 1 Alone -/

/-- **Proposition 1 (`prp:bad_instance_main_result_1`, `main.tex:335-337`)**: Mechanism 1 alone
(in both its literal and repaired variants) provides an arbitrarily bad approximation to optimal
social welfare, even on strictly positive 2-agent, 2-position matching instances. -/
theorem prop_bad_instance_mech1 (R : ℝ) :
    ∃ (inst : MatchingInstance 2 2) (M : Allocation 2 2),
      StrictMatchingInstance inst ∧ IsFeasible inst M ∧
      R * welfare inst (augmGreedyLiteral inst) < welfare inst M ∧
      R * welfare inst (augmGreedy inst) < welfare inst M := by
  set W : ℝ := max (2 * R + 2) 3
  have hW3 : 3 ≤ W := le_max_right _ _
  have hWR : 2 * R + 2 ≤ W := le_max_left _ _
  have hWpos : 0 < W := by linarith
  let inst : MatchingInstance 2 2 :=
    { val := fun i j ↦
        if i.val = 0 ∧ j.val = 0 then 3 / 2
        else if i.val = 1 ∧ j.val = 1 then W
        else 1 / 4
      size := fun i ↦ if i.val = 0 then 1 else W
      cap := W }
  have hstrict : StrictMatchingInstance inst := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, hWpos, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp only [inst] <;> norm_num; linarith
    · fin_cases i <;> simp only [inst] <;> norm_num; linarith
    · fin_cases i <;> simp only [inst] <;> norm_num; linarith
  have hrun : ∀ mode : AugmGreedyMode, mode.stopOnFail = true →
      welfare inst (augmGreedyAlloc mode inst) = 3 / 2 := by
    intro mode hstop
    -- Step 1: pop `(0, 0)` (density `3/2`), assign agent 0 to pos 0, `remCap = W - 1`.
    have hstep1 : augmGreedyTrace mode inst 1 =
        { occ := Function.update (emptyAllocation 2 2) 0 (some 0)
          examined := {(0, 0)}
          active := ((Finset.univ : Finset (Fin 2 × Fin 2)).erase (0, 0)).filter (fun q ↦ q.1 ≠ 0)
          remCap := W - 1
          stopPair := none
          lastPopped := some (0, 0)
          halted := false } := by
      rw [augmGreedyTrace_succ, augmGreedyTrace_zero]
      refine augmGreedyStep_empty_fit mode inst (p := (0, 0)) rfl (Finset.mem_univ _) ?_ rfl ?_
      · intro q _
        rcases q with ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp [MatchingInstance.density_eq, inst]; norm_num))
        · refine Or.inr (Or.inl ?_)
          have h1 : inst.density 1 0 = (1 / 4 : ℝ) / W := by
            simp [MatchingInstance.density_eq, inst]
          have h0 : inst.density 0 0 = 3 / 2 := by simp [MatchingInstance.density_eq, inst]
          dsimp only; change inst.density 1 0 < inst.density 0 0
          rw [h1, h0, div_lt_iff₀ hWpos]; linarith
        · refine Or.inr (Or.inl ?_)
          have h1 : inst.density 1 1 = W / W := by simp [MatchingInstance.density_eq, inst]
          have h0 : inst.density 0 0 = 3 / 2 := by simp [MatchingInstance.density_eq, inst]
          dsimp only; change inst.density 1 1 < inst.density 0 0
          rw [h1, h0, div_self hWpos.ne']; norm_num
      · simp only [initState_remCap, inst]; norm_num; linarith
    -- Step 2: pop `(1, 1)` (density `1 > 1/(4W)`), empty pos 1, fails `W ≤ W - 1` → halts!
    have hstep2 : augmGreedyTrace mode inst 2 =
        { (augmGreedyTrace mode inst 1) with
          stopPair := some (1, 1), lastPopped := some (1, 1), halted := true } := by
      rw [augmGreedyTrace_succ, hstep1]
      refine augmGreedyStep_empty_stop mode inst (p := (1, 1)) rfl hstop ?_ ?_ ?_ ?_
      · simp
      · intro q hq
        rcases q with ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hq
        fin_cases i <;> fin_cases j
        · exact absurd rfl hq.2
        · exact absurd rfl hq.2
        · refine Or.inr (Or.inl ?_)
          have h10 : inst.density 1 0 = (1 / 4 : ℝ) / W := by
            simp [MatchingInstance.density_eq, inst]
          have h11 : inst.density 1 1 = W / W := by simp [MatchingInstance.density_eq, inst]
          dsimp only; change inst.density 1 0 < inst.density 1 1
          rw [h10, h11, div_self hWpos.ne', div_lt_iff₀ hWpos]; linarith
        · exact Or.inl rfl
      · simp [emptyAllocation_eq_none]
      · simp only [inst]; norm_num
    have hfin : augmGreedyFinal mode inst = augmGreedyTrace mode inst 2 :=
      augmGreedyFinal_eq_of_halted mode inst (by rw [hstep2]) (by decide)
    rw [augmGreedyAlloc_eq_occ, hfin, hstep2, hstep1, welfare_eq_sum, Fin.sum_univ_two]
    simp [emptyAllocation_eq_none, inst]
  refine ⟨inst, singleAllocation 1 1, hstrict,
    ⟨isMatching_single 1 1, by rw [usedCapacity_single]; simp [inst]⟩, ?_, ?_⟩
  · rw [augmGreedyLiteral_eq, hrun .mech1Literal rfl, welfare_single]
    simp only [inst]; norm_num; linarith
  · rw [augmGreedy_eq, hrun .mech1Repaired rfl, welfare_single]
    simp only [inst]; norm_num; linarith

/-! ### Theorem 1 Lower Bound (`thm:main_approx`, `main.tex:438-440`) -/

/-- **Theorem 1 (`thm:main_approx`, `main.tex:412-414,438-440`, lower bound of 3)**: for every
`ε > 0`, there is a valid 9-agent, 7-position instance where Mechanism 2 (with either literal or
repaired Mechanism 1) achieves expected welfare strictly less than `OPT / (3 - ε)`. -/
theorem theorem_main_approx_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ (inst : MatchingInstance 9 7) (M : Allocation 9 7),
      ValidMatchingInstance inst ∧ IsFeasible inst M ∧
      (3 - ε) * expectedWelfareFinalMechLiteral inst < welfare inst M ∧
      (3 - ε) * expectedWelfareFinalMech inst < welfare inst M := by
  set e : ℝ := min (1 / 10) (ε / 10)
  have he_pos : 0 < e := lt_min (by norm_num) (by linarith)
  have he_le1 : e ≤ 1 / 10 := min_le_left _ _
  have he_le2 : e ≤ ε / 10 := min_le_right _ _
  set d₁ : ℝ := e / (6 + 2 * e)
  set d₂ : ℝ := 3 * e / (6 + 2 * e)
  have hden_pos : 0 < 6 + 2 * e := by linarith
  have hd1_pos : 0 < d₁ := div_pos he_pos hden_pos
  have hd2_pos : 0 < d₂ := div_pos (by linarith) hden_pos
  have hd1_lt : d₁ < 1 / 2 := by
    rw [div_lt_iff₀ hden_pos]; linarith
  have hd2_lt : d₂ < 1 / 2 := by
    rw [div_lt_iff₀ hden_pos]; linarith
  have hd1_lt_d2 : d₁ < 3 + d₂ := by linarith
  -- Key density inequalities from `main.tex:438`:
  -- `d(0,0) = 3/d₁ > d(1,0) = (3+2e)/(3+d₂) > d(2,1) = (3+e)/3 > d(8,j) = 1/(1-d₁) > 1`.
  have hdens_1_gt_2 : (3 + e) / 3 < (3 + 2 * e) / (3 + d₂) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    have hmul : (3 + e) * d₂ = 3 * e / 2 := by
      dsimp only [d₂]
      have : (6 + 2 * e) = 2 * (3 + e) := by ring
      rw [this]; field_simp
    nlinarith
  have hdens_2_gt_8 : 1 / (1 - d₁) < (3 + e) / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have hmul : (3 + e) * d₁ = e / 2 := by
      dsimp only [d₁]
      have : (6 + 2 * e) = 2 * (3 + e) := by ring
      rw [this]; field_simp
    nlinarith
  have hdens_0_gt_1 : (3 + 2 * e) / (3 + d₂) < 3 / d₁ := by
    rw [div_lt_div_iff₀ (by linarith) hd1_pos]
    nlinarith
  let inst : MatchingInstance 9 7 :=
    { val := fun i j ↦
        if i.val = 0 ∧ j.val = 0 then 3
        else if i.val = 1 ∧ j.val = 0 then 3 + 2 * e
        else if i.val = 2 ∧ j.val = 1 then 3 + e
        else if 3 ≤ i.val then 1
        else 0
      size := fun i ↦
        if i.val = 0 then d₁
        else if i.val = 1 then 3 + d₂
        else if i.val = 2 then 3
        else if i.val = 8 then 1 - d₁
        else 1
      cap := 6 }
  have hvalid : ValidMatchingInstance inst := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, by norm_num, fun i ↦ ?_⟩
    · dsimp [inst]; split_ifs <;> linarith
    · dsimp [inst]; split_ifs <;> linarith
    · dsimp [inst]; split_ifs <;> linarith
  -- Helper bounding `inst.density i j` by agent index without splitting 63 pairs.
  have hdens_lt_21 : ∀ i : Fin 9, ∀ j : Fin 7,
      i ≠ 1 → (i, j) ≠ (0, 0) → (i, j) ≠ (2, 1) → inst.density i j < (3 + e) / 3 := by
    intro i j hi1 h00 h21
    have hlt1 : (1 : ℝ) < 1 / (1 - d₁) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 8 ∨ (3 ≤ i.val ∧ i.val ≠ 8) := by
      omega
    rcases hi_cases with h0 | h1 | h2 | h8 | ⟨hge3, hne8⟩
    · have hjne : j.val ≠ 0 := fun hj0 ↦ h00 (Prod.ext (Fin.ext h0) (Fin.ext hj0))
      have hv : inst.val i j = 0 := by simp [inst, h0, hjne]
      rw [MatchingInstance.density_eq, hv, zero_div]; linarith
    · exact absurd (Fin.ext h1) hi1
    · have hjne : j.val ≠ 1 := fun hj1 ↦ h21 (Prod.ext (Fin.ext h2) (Fin.ext hj1))
      have hv : inst.val i j = 0 := by simp [inst, h2, hjne]
      rw [MatchingInstance.density_eq, hv, zero_div]; linarith
    · have hv : inst.val i j = 1 := by simp [inst, h8]
      have hs : inst.size i = 1 - d₁ := by simp [inst, h8]
      rw [MatchingInstance.density_eq, hv, hs]; exact hdens_2_gt_8
    · have hne0 : i.val ≠ 0 := by omega
      have hne1 : i.val ≠ 1 := by omega
      have hne2 : i.val ≠ 2 := by omega
      have hv : inst.val i j = 1 := by simp [inst, hne0, hne1, hne2, hge3]
      have hs : inst.size i = 1 := by simp [inst, hne0, hne1, hne2, hne8]
      rw [MatchingInstance.density_eq, hv, hs, div_one]; linarith
  -- Evaluate Mechanism 1 (both literal and repaired) in 3 steps!
  have hrun : ∀ mode : AugmGreedyMode,
      (mode = .mech1Literal ∨ mode = .mech1Repaired) →
      welfare inst (augmGreedyAlloc mode inst) = 3 + 2 * e := by
    intro mode hmode
    have hstop : mode.stopOnFail = true := by rcases hmode with rfl | rfl <;> rfl
    -- Step 1: pop `(0, 0)` (density `3/d₁`), assign 0 → pos 0, `remCap = 6 - d₁`.
    have hstep1 : augmGreedyTrace mode inst 1 =
        { occ := Function.update (emptyAllocation 9 7) 0 (some 0)
          examined := {(0, 0)}
          active := ((Finset.univ : Finset (Fin 9 × Fin 7)).erase (0, 0)).filter (fun q ↦ q.1 ≠ 0)
          remCap := 6 - d₁
          stopPair := none
          lastPopped := some (0, 0)
          halted := false } := by
      rw [augmGreedyTrace_succ, augmGreedyTrace_zero]
      refine augmGreedyStep_empty_fit mode inst (p := (0, 0)) rfl (Finset.mem_univ _) ?_ rfl ?_
      · intro q _
        rcases q with ⟨i, j⟩
        by_cases h00 : (i, j) = (0, 0)
        · exact Or.inl h00
        · refine Or.inr (Or.inl ?_)
          have h0 : inst.density 0 0 = 3 / d₁ := by simp [MatchingInstance.density_eq, inst]
          rw [h0]
          by_cases hi1 : i = 1
          · subst hi1
            by_cases hj0 : j = 0
            · subst hj0
              have : inst.density 1 0 = (3 + 2 * e) / (3 + d₂) := by
                simp [MatchingInstance.density_eq, inst]
              rw [this]; exact hdens_0_gt_1
            · have hjv : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
              have hv : inst.val 1 j = 0 := by simp [inst, hjv]
              rw [MatchingInstance.density_eq, hv, zero_div]
              exact div_pos (by norm_num) hd1_pos
          · by_cases h21 : (i, j) = (2, 1)
            · rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩
              have : inst.density 2 1 = (3 + e) / 3 := by simp [MatchingInstance.density_eq, inst]
              rw [this]; exact lt_trans hdens_1_gt_2 hdens_0_gt_1
            · exact lt_trans (hdens_lt_21 i j hi1 h00 h21) (lt_trans hdens_1_gt_2 hdens_0_gt_1)
      · simp only [initState_remCap, inst]; norm_num; linarith
    -- Step 2: pop `(1, 0)`, replaces agent 0 at pos 0 (`remCap = 3 - d₂`).
    have hstep2 : augmGreedyTrace mode inst 2 =
        { occ := Function.update (Function.update (emptyAllocation 9 7) 0 (some 0)) 0 (some 1)
          examined := insert (1, 0) {(0, 0)}
          active :=
            ((((Finset.univ : Finset (Fin 9 × Fin 7)).erase (0, 0)).filter (fun q ↦ q.1 ≠ 0)).erase
              (1, 0)).filter (fun q ↦ q.1 ≠ 1) ∪
            Finset.univ.filter (fun q : Fin 9 × Fin 7 ↦
              q.1 = 0 ∧ q ∉ insert ((1, 0) : Fin 9 × Fin 7) ({(0, 0)} : Finset (Fin 9 × Fin 7)))
          remCap := 6 - d₁ + d₁ - (3 + d₂)
          stopPair := none
          lastPopped := some (1, 0)
          halted := false } := by
      rw [augmGreedyTrace_succ, hstep1]
      refine augmGreedyStep_occ_replace mode inst (p := (1, 0)) rfl ?_ ?_ (by simp) ?_ ?_
      · simp
      · intro q hq
        rcases q with ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hq
        by_cases h10 : (i, j) = (1, 0)
        · exact Or.inl h10
        · refine Or.inr (Or.inl ?_)
          have h1 : inst.density 1 0 = (3 + 2 * e) / (3 + d₂) := by
            simp [MatchingInstance.density_eq, inst]
          rw [h1]
          by_cases hi1 : i = 1
          · subst hi1
            have hj0 : j ≠ 0 := fun h ↦ h10 (by rw [h])
            have hjv : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hv : inst.val 1 j = 0 := by simp [inst, hjv]
            rw [MatchingInstance.density_eq, hv, zero_div]
            exact div_pos (by linarith) (by linarith)
          · by_cases h21 : (i, j) = (2, 1)
            · rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩
              have : inst.density 2 1 = (3 + e) / 3 := by simp [MatchingInstance.density_eq, inst]
              rw [this]; exact hdens_1_gt_2
            · exact lt_trans (hdens_lt_21 i j hi1 hq.1 h21) hdens_1_gt_2
      · rcases hmode with rfl | rfl
        · simp only [AugmGreedyMode.fitsOccupied_mech1Literal, inst]; norm_num; linarith
        · simp only [AugmGreedyMode.fitsOccupied_mech1Repaired, inst]; norm_num; linarith
      · rcases hmode with rfl | rfl
        · rw [AugmGreedyMode.replaces_mech1Literal]
          simp only [inst]; norm_num; constructor <;> linarith
        · rw [AugmGreedyMode.replaces_mech1Repaired]
          simp only [inst]; norm_num; linarith
    -- Step 3: pop `(2, 1)` (density `(3+e)/3`), empty pos 1, fails `3 ≤ 3 - d₂` → HALTS!
    have hstep3 : augmGreedyTrace mode inst 3 =
        { (augmGreedyTrace mode inst 2) with
          stopPair := some (2, 1), lastPopped := some (2, 1), halted := true } := by
      rw [augmGreedyTrace_succ, hstep2]
      refine augmGreedyStep_empty_stop mode inst (p := (2, 1)) rfl hstop ?_ ?_ ?_ ?_
      · simp
      · intro q hq
        rcases q with ⟨i, j⟩
        by_cases h21 : (i, j) = (2, 1)
        · exact Or.inl h21
        · refine Or.inr (Or.inl ?_)
          have h2 : inst.density 2 1 = (3 + e) / 3 := by simp [MatchingInstance.density_eq, inst]
          rw [h2]
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, true_and, and_true, not_or] at hq
          have hi1 : i ≠ 1 := by
            rcases hq with ⟨⟨_, _⟩, h1⟩ | ⟨h0, _⟩
            · exact h1
            · rw [h0]; decide
          have h00 : (i, j) ≠ (0, 0) := by
            rcases hq with ⟨⟨_, h0⟩, _⟩ | ⟨_, _, hne00⟩
            · exact h0.1
            · exact hne00
          exact hdens_lt_21 i j hi1 h00 h21
      · simp [emptyAllocation_eq_none]
      · simp only [inst]; norm_num; linarith
    have hfin : augmGreedyFinal mode inst = augmGreedyTrace mode inst 3 :=
      augmGreedyFinal_eq_of_halted mode inst (by rw [hstep3]) (by decide)
    rw [augmGreedyAlloc_eq_occ, hfin, hstep3, hstep2]
    have hocc_eq : Function.update (Function.update (emptyAllocation 9 7) 0 (some 0)) 0 (some 1) =
        singleAllocation 1 0 := by
      funext j
      by_cases hj : j = 0
      · subst hj; rw [Function.update_self, singleAllocation_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, singleAllocation_of_ne _ hj,
          emptyAllocation_eq_none]
    rw [hocc_eq, welfare_single]
    simp [inst]
  -- Compute `welfare inst (gVMax inst) = 3 + 2 * e`:
  have hvmax : welfare inst (gVMax inst) = 3 + 2 * e := by
    rw [welfare_gVMax inst hvalid.val_nonneg]
    apply le_antisymm
    · refine maxFeasibleSingleValue_le inst (by linarith) fun i j _ ↦ ?_
      dsimp only [inst]; split_ifs <;> linarith
    · have hle := val_le_maxFeasibleSingleValue inst (i := 1) (j := 0) (hvalid.size_le_cap 1)
      simpa [inst] using hle
  -- Construct `M_opt`: pos 0 → agent 0, pos j (1..6) → agent (j + 2) (agents 3..8).
  let M : Allocation 9 7 := fun j ↦
    if h : j.val = 0 then some 0 else some ⟨j.val + 2, by omega⟩
  have hM_match : IsMatching M := by
    intro j₁ j₂ i h₁ h₂
    dsimp only [M] at h₁ h₂
    split_ifs at h₁ h₂ with c₁ c₂
    · exact Fin.ext (c₁.trans c₂.symm)
    · have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp at this; omega
    · have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp at this; omega
    · have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp at this; exact Fin.ext (by omega)
  have hM_cap : usedCapacity inst M ≤ inst.cap := by
    have hsum : usedCapacity inst M = 6 := by
      rw [usedCapacity_eq_sum, Fin.sum_univ_seven]
      simp only [M, inst]
      norm_num; ring
    rw [hsum]
  have hM_val : welfare inst M = 9 := by
    rw [welfare_eq_sum, Fin.sum_univ_seven]
    simp only [M, inst]
    norm_num
  have hineq : (3 - ε) * (3 + 2 * e) < 9 := by nlinarith
  refine ⟨inst, M, hvalid, ⟨hM_match, hM_cap⟩, ?_, ?_⟩
  · rw [expectedWelfareFinalMechLiteral_eq, augmGreedyLiteral_eq, hrun .mech1Literal (Or.inl rfl),
      hvmax, hM_val]
    linarith
  · rw [expectedWelfareFinalMech_eq, augmGreedy_eq, hrun .mech1Repaired (Or.inr rfl),
      hvmax, hM_val]
    linarith

/-! ### Proposition 3 Lower Bounds (`prop:ubfix`, `main.tex:607-638`) -/

/-- **Proposition 3 (`prop:ubfix`, `main.tex:576-578,607-612`, position-auction lower bound of 4)**:
for every `ε > 0`, there is a strictly positive position auction instance with positive bids where
Mechanism 4 (`alg:final_mech_fix`) achieves expected welfare strictly less than `OPT / (4 - ε)`. -/
theorem prop_ubfix_lower_position_auction {ε : ℝ} (hε : 0 < ε) :
    ∃ (n k : ℕ) (P : PositionAuction n k) (b : Fin n → ℝ) (M : Allocation n k),
      StrictPositionAuction P ∧ (∀ i, 0 < b i) ∧
      IsFeasible (P.toMatchingInstance b) M ∧
      (4 - ε) * expectedWelfareFinalMechFix (P.toMatchingInstance b) <
        welfare (P.toMatchingInstance b) M := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (40 / ε) 4)
  have hk_eps : 40 / ε < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk4 : (4 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hk_nat : 4 ≤ k := by exact_mod_cast hk4.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  -- `n = k + 1` agents, `k` positions, `W = k`, `a_j = 1 - j / (10 * k^2)`,
  -- `s_i = 1` and `b_i = k` for `i < k`; `s_k = k` and `b_k = k + 1`.
  let P : PositionAuction (k + 1) k :=
    { ctr := fun j ↦ 1 - (j.val : ℝ) / (10 * (k : ℝ) ^ 2)
      size := fun i ↦ if i.val < k then 1 else (k : ℝ)
      cap := (k : ℝ) }
  let b : Fin (k + 1) → ℝ := fun i ↦ if i.val < k then (k : ℝ) else (k : ℝ) + 1
  let inst := P.toMatchingInstance b
  have hP : StrictPositionAuction P := by
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, hk_pos, fun i ↦ ?_⟩
    · intro j₁ j₂ hlt
      dsimp [P]
      have hlt' : (j₁.val : ℝ) < (j₂.val : ℝ) := by exact_mod_cast hlt
      have : (j₁.val : ℝ) / (10 * (k : ℝ) ^ 2) < (j₂.val : ℝ) / (10 * (k : ℝ) ^ 2) :=
        div_lt_div_of_pos_right hlt' (by positivity)
      linarith
    · dsimp [P]
      have hj : (j.val : ℝ) < (k : ℝ) := by exact_mod_cast j.isLt
      have : (j.val : ℝ) / (10 * (k : ℝ) ^ 2) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      linarith
    · dsimp [P]; split_ifs <;> linarith
    · dsimp [P]; split_ifs <;> linarith
  have hb : ∀ i, 0 < b i := fun i ↦ by dsimp [b]; split_ifs <;> linarith
  -- Every small agent `(i < k, j)` has bid `k`, heavy agent `k` has bid `k + 1` and size `k = W`.
  -- Construct `M`: assign agent `j` (`j < k`) to position `j`.
  let M : Allocation (k + 1) k := fun j ↦ some ⟨j.val, by omega⟩
  have hM_match : IsMatching M := by
    intro j₁ j₂ i h₁ h₂
    have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
    exact Fin.ext this
  have hM_cap : usedCapacity inst M ≤ inst.cap := by
    rw [usedCapacity_eq_sum]
    have hterm : ∀ j : Fin k,
        (match M j with | none => (0 : ℝ) | some i => inst.size i) = 1 := by
      intro j
      simp [M, inst, P, j.isLt]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact le_rfl
  have hM_val : welfare inst M = ∑ j : Fin k, (k : ℝ) * P.ctr j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [M, inst, b, j.isLt]
  have hM_lb : (k : ℝ) ^ 2 - (k : ℝ) ≤ welfare inst M := by
    rw [hM_val]
    have hpt : ∀ j : Fin k, (k : ℝ) - 1 ≤ (k : ℝ) * P.ctr j := by
      intro j
      dsimp [P]
      have hj : (j.val : ℝ) < (k : ℝ) := by exact_mod_cast j.isLt
      have hdiv : (k : ℝ) * ((j.val : ℝ) / (10 * (k : ℝ) ^ 2)) ≤ 1 := by
        have h1 : (k : ℝ) * ((j.val : ℝ) / (10 * (k : ℝ) ^ 2)) =
            (j.val : ℝ) / (10 * (k : ℝ)) := by field_simp
        rw [h1, div_le_one (by positivity)]
        linarith
      linarith
    calc (k : ℝ) ^ 2 - (k : ℝ) = ∑ _j : Fin k, ((k : ℝ) - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin k, (k : ℝ) * P.ctr j := Finset.sum_le_sum fun j _ ↦ hpt j
  -- Any feasible matching (in particular `augmGreedyFix inst`) has welfare `≤ welfare inst M`!
  have hG_feas : IsFeasible inst (augmGreedyFix inst) :=
    augmGreedyAlloc_isFeasible .mech3Fix inst hP.cap_pos.le hP.size_pos
  have hG_le_M : welfare inst (augmGreedyFix inst) ≤ welfare inst M := by
    by_cases hheavy : ∃ j₀ : Fin k, augmGreedyFix inst j₀ = some ⟨k, by omega⟩
    · obtain ⟨j₀, hj₀⟩ := hheavy
      -- If heavy agent `k` (size `k = W`) is assigned, no other position can be occupied!
      have hother : ∀ j : Fin k, j ≠ j₀ → augmGreedyFix inst j = none := by
        intro j hne
        cases hj : augmGreedyFix inst j with
        | none => rfl
        | some i =>
          exfalso
          have hpair : inst.size ⟨k, by omega⟩ + inst.size i ≤
              usedCapacity inst (augmGreedyFix inst) := by
            rw [usedCapacity_eq_sum]
            have hsub : ({j₀, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (f := fun j' : Fin k ↦ match augmGreedyFix inst j' with
                | none => (0 : ℝ) | some u => inst.size u)
              fun j' _ _ ↦ by
                cases augmGreedyFix inst j' with
                | none => exact le_rfl
                | some u => exact (hP.size_pos u).le
            rw [Finset.sum_pair hne.symm, hj₀, hj] at hle
            dsimp only at hle
            exact le_trans hle (Finset.sum_le_sum fun j' _ ↦ by
              cases augmGreedyFix inst j' <;> exact le_rfl)
          have hs_k : inst.size ⟨k, by omega⟩ = (k : ℝ) := by
            simp [inst, P]
          have hs_i : 0 < inst.size i := hP.size_pos i
          have hcap_le := hG_feas.2
          have hcap_eq : inst.cap = (k : ℝ) := rfl
          linarith
      have hwg_eq : welfare inst (augmGreedyFix inst) = ((k : ℝ) + 1) * P.ctr j₀ := by
        rw [welfare_eq_sum, Finset.sum_eq_single j₀]
        · rw [hj₀]
          simp [inst, b]
        · intro j _ hne; rw [hother j hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      have hctr_le : P.ctr j₀ ≤ 1 := by
        dsimp [P]
        have : 0 ≤ (j₀.val : ℝ) / (10 * (k : ℝ) ^ 2) := by positivity
        linarith
      have h1 : welfare inst (augmGreedyFix inst) ≤ (k : ℝ) + 1 := by
        rw [hwg_eq]; nlinarith
      nlinarith
    · push Not at hheavy
      rw [hM_val]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      cases hj : augmGreedyFix inst j with
      | none => exact mul_nonneg hk_pos.le (hP.ctr_pos j).le
      | some i =>
        have hi_lt : i.val < k := by
          have hi_ub := i.isLt
          by_contra hge
          have heq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          exact hheavy j (heq ▸ hj)
        simp [inst, b, hi_lt]
  -- Compute `welfare inst (gVMax inst) ≤ k + 1`:
  have hvmax_le : welfare inst (gVMax inst) ≤ (k : ℝ) + 1 := by
    rw [welfare_gVMax inst (hP.toValid.toValidMatchingInstance (fun i ↦ (hb i).le)).val_nonneg]
    refine maxFeasibleSingleValue_le inst (by linarith) fun i j _ ↦ ?_
    have hctr_le : P.ctr j ≤ 1 := by
      dsimp [P]
      have : 0 ≤ (j.val : ℝ) / (10 * (k : ℝ) ^ 2) := by positivity
      linarith
    have hb_le : b i ≤ (k : ℝ) + 1 := by
      dsimp [b]; split_ifs <;> linarith
    have : inst.val i j = b i * P.ctr j := rfl
    rw [this]
    nlinarith [hb i, hP.ctr_pos j]
  refine ⟨k + 1, k, P, b, M, hP, hb, ⟨hM_match, hM_cap⟩, ?_⟩
  rw [expectedWelfareFinalMechFix_eq]
  have hkε : 40 < ε * (k : ℝ) := by
    rw [div_lt_iff₀ hε] at hk_eps; linarith
  by_cases h4 : 0 ≤ 4 - ε
  · have h1 : (4 - ε) * ((1 / 4 : ℝ) * welfare inst (augmGreedyFix inst) +
        (3 / 4 : ℝ) * welfare inst (gVMax inst)) ≤
        (4 - ε) * ((1 / 4 : ℝ) * welfare inst M + (3 / 4 : ℝ) * ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h4
    have h2 : (4 - ε) * ((1 / 4 : ℝ) * welfare inst M + (3 / 4 : ℝ) * ((k : ℝ) + 1)) <
        welfare inst M := by
      have h3 : 3 * ((k : ℝ) + 1) < (ε / 4) * welfare inst M := by nlinarith
      nlinarith
    linarith
  · push Not at h4
    have hG_nn : 0 ≤ welfare inst (augmGreedyFix inst) :=
      Finset.sum_nonneg fun j _ ↦ by
        cases augmGreedyFix inst j with
        | none => exact le_rfl
        | some i => exact mul_nonneg (hb i).le (hP.ctr_pos j).le
    have hv_nn : 0 ≤ welfare inst (gVMax inst) := by
      rw [welfare_gVMax inst (hP.toValid.toValidMatchingInstance (fun i ↦ (hb i).le)).val_nonneg]
      exact maxFeasibleSingleValue_nonneg inst
    nlinarith

/-- **Proposition 3 (`prop:ubfix`, `main.tex:576-578,615-638`, general-matching lower bound of 8)**:
for every `ε > 0`, there is a valid capacity-constrained matching instance (`n = 2*m, k = 2*m`)
where Mechanism 4 (`alg:final_mech_fix`) achieves expected welfare strictly less than
`OPT / (8 - ε)`. -/
theorem prop_ubfix_lower_general {ε : ℝ} (hε : 0 < ε) :
    ∃ (n k : ℕ) (inst : MatchingInstance n k) (M : Allocation n k),
      ValidMatchingInstance inst ∧ IsFeasible inst M ∧
      (8 - ε) * expectedWelfareFinalMechFix inst < welfare inst M := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (max (64 / ε) 4)
  have hm_eps : 64 / ε < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm4 : (4 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  -- `n = 2*m` agents, `k = 2*m` positions, `s_i = 1/2`, `W = 2*m`, `V = m`.
  -- For `i` even (`2*r`): `v(2*r, 2*r) = m`, `v(2*r, 2*r+1) = m + 1`, else `0`.
  -- For `i` odd (`2*r+1`): `v(2*r+1, 2*r+1) = m`, else `0`.
  let inst : MatchingInstance (2 * m) (2 * m) :=
    { val := fun i j ↦
        if i.val % 2 = 0 then
          if j.val = i.val then (m : ℝ)
          else if j.val = i.val + 1 then (m : ℝ) + 1
          else 0
        else
          if j.val = i.val then (m : ℝ) else 0
      size := fun _ ↦ 1 / 2
      cap := 2 * (m : ℝ) }
  have hvalid : ValidMatchingInstance inst := by
    refine ⟨fun i j ↦ ?_, fun _ ↦ by norm_num [inst], by positivity, fun _ ↦ ?_⟩
    · dsimp [inst]; split_ifs <;> positivity
    · dsimp [inst]; linarith
  have hval_le : ∀ i j, inst.val i j ≤ (m : ℝ) + 1 := fun i j ↦ by
    dsimp [inst]; split_ifs <;> linarith
  have hval_top : ∀ r (hr : r < m),
      inst.val ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ = (m : ℝ) + 1 := by
    intro r hr
    have hmod : (2 * r) % 2 = 0 := by omega
    simp [inst, hmod]
  have hval_lt_top : ∀ i j : Fin (2 * m),
      (∀ r (hr : r < m), (i, j) ≠ (⟨2 * r, by omega⟩, ⟨2 * r + 1, by omega⟩)) →
      inst.val i j ≤ (m : ℝ) := by
    intro i j hne
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    dsimp [inst]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exfalso
      have hr : i.val / 2 < m := by omega
      apply hne (i.val / 2) hr
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · linarith
    · exact le_rfl
    · linarith
  -- No capacity stop ever occurs because `∑_j size ≤ 2*m * (1/2) = m ≤ 2*m - 1/2`.
  have hfit_all : ∀ t, (1 / 2 : ℝ) ≤ (augmGreedyTrace .mech3Fix inst t).remCap := by
    intro t
    have hrem := augmGreedyTrace_remCap_add_usedCapacity .mech3Fix inst t
    have hused : usedCapacity inst (augmGreedyTrace .mech3Fix inst t).occ ≤ (m : ℝ) := by
      rw [usedCapacity_eq_sum]
      refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (1 / 2 : ℝ)) fun j _ ↦ ?_) ?_
      · cases (augmGreedyTrace .mech3Fix inst t).occ j <;> norm_num [inst]
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; linarith
    have hcap_eq : inst.cap = 2 * (m : ℝ) := rfl
    linarith
  -- Key invariant on `augmGreedyTrace .mech3Fix inst t`:
  -- (1) Every even agent `2*r` can only occupy position `2*r + 1`.
  -- (2) Every odd position `2*r + 1` can only be occupied by `2*r`.
  -- (3) Once `(2*r, 2*r+1)` is examined, `2*r` occupies `2*r + 1` permanently.
  have hinv : ∀ t : ℕ,
      let st := augmGreedyTrace .mech3Fix inst t
      (∀ r (hr : r < m) j, st.occ j = some ⟨2 * r, by omega⟩ → j = ⟨2 * r + 1, by omega⟩) ∧
      (∀ r (hr : r < m) a, st.occ ⟨2 * r + 1, by omega⟩ = some a → a = ⟨2 * r, by omega⟩) ∧
      (∀ r (hr : r < m),
        (⟨2 * r, by omega⟩, ⟨2 * r + 1, by omega⟩) ∈ st.examined →
        st.occ ⟨2 * r + 1, by omega⟩ = some ⟨2 * r, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      exact ⟨fun _ _ _ h ↦ by simp [emptyAllocation_eq_none] at h,
        fun _ _ _ h ↦ by simp [emptyAllocation_eq_none] at h,
        fun _ _ h ↦ by simp at h⟩
    | succ t ih =>
      rcases ih with ⟨h1, h2, h3⟩
      dsimp only
      rw [augmGreedyTrace_succ]
      set st := augmGreedyTrace .mech3Fix inst t
      have hact := (augmGreedyTrace_active_and_matching .mech3Fix inst t).2.1
      cases hhalt : st.halted with
      | true =>
        rw [augmGreedyStep_of_halted .mech3Fix inst hhalt]
        exact ⟨h1, h2, h3⟩
      | false =>
        by_cases hne : st.active.Nonempty
        · set p := minPair inst st.active hne
          have hp_def : minPair inst st.active hne = p := rfl
          have hp_mem : p ∈ st.active := minPair_mem inst st.active hne
          have hp_unass : ∀ j', st.occ j' ≠ some p.1 := (hact p).1 hp_mem |>.2
          have hp_fit : inst.size p.1 ≤ st.remCap := hfit_all t
          by_cases htop : ∃ r, ∃ hr : r < m,
              p = (⟨2 * r, by omega⟩, ⟨2 * r + 1, by omega⟩)
          · obtain ⟨r₀, hr₀, hpeq⟩ := htop
            have hp1 : p.1 = ⟨2 * r₀, by omega⟩ := congrArg Prod.fst hpeq
            have hp2 : p.2 = ⟨2 * r₀ + 1, by omega⟩ := congrArg Prod.snd hpeq
            have hj_none : st.occ p.2 = none := by
              cases hocc : st.occ p.2 with
              | none => rfl
              | some a =>
                have ha : a = ⟨2 * r₀, by omega⟩ := h2 r₀ hr₀ a (hp2 ▸ hocc)
                exact absurd (ha ▸ hocc) (hp1 ▸ hp_unass p.2)
            rw [augmGreedyStep_none_fit .mech3Fix inst hhalt hne hp_def hj_none hp_fit]
            dsimp only
            refine ⟨fun r hr j hocc ↦ ?_, fun r hr a hocc ↦ ?_, fun r hr hex ↦ ?_⟩
            · by_cases hj : j = p.2
              · subst hj
                simp only [Function.update_self, Option.some.injEq] at hocc
                have hrr : r = r₀ := by
                  have := congrArg Fin.val (hp1.symm.trans hocc)
                  dsimp at this; omega
                subst hrr; exact hp2
              · rw [Function.update_of_ne hj] at hocc
                exact h1 r hr j hocc
            · by_cases hj : (⟨2 * r + 1, by omega⟩ : Fin (2 * m)) = p.2
              · rw [hj, Function.update_self] at hocc
                have hrr : r = r₀ := by
                  have := congrArg Fin.val (hj.trans hp2)
                  dsimp at this; omega
                subst hrr
                exact (Option.some.inj hocc).symm.trans hp1
              · rw [Function.update_of_ne hj] at hocc
                exact h2 r hr a hocc
            · rcases Finset.mem_insert.1 hex with heq | hex'
              · have hrr : r = r₀ := by
                  have := congrArg (fun q ↦ q.1.val) (heq.trans hpeq)
                  dsimp at this; omega
                subst hrr
                rw [← hp2, Function.update_self, hp1]
              · by_cases hj : (⟨2 * r + 1, by omega⟩ : Fin (2 * m)) = p.2
                · have hrr : r = r₀ := by
                    have := congrArg Fin.val (hj.trans hp2)
                    dsimp at this; omega
                  subst hrr
                  rw [← hp2, Function.update_self, hp1]
                · rw [Function.update_of_ne hj]
                  exact h3 r hr hex'
          · push Not at htop
            have hp_val_le : inst.val p.1 p.2 ≤ (m : ℝ) := hval_lt_top p.1 p.2 htop
            -- Every `2*r` MUST already occupy `2*r + 1`, else `(2*r, 2*r+1) ∈ active` beats `p`!
            have hall_top : ∀ r (hr : r < m),
                st.occ ⟨2 * r + 1, by omega⟩ = some ⟨2 * r, by omega⟩ := by
              intro r hr
              by_contra hnot
              have hnot_ex : (⟨2 * r, by omega⟩, ⟨2 * r + 1, by omega⟩) ∉ st.examined :=
                fun hex ↦ hnot (h3 r hr hex)
              have hunass_r : ∀ j', st.occ j' ≠ some ⟨2 * r, by omega⟩ := fun j' hj' ↦ by
                have hj'_eq := h1 r hr j' hj'
                exact hnot (hj'_eq ▸ hj')
              have hmem_act : (⟨2 * r, by omega⟩, ⟨2 * r + 1, by omega⟩) ∈ st.active :=
                (hact _).2 ⟨hnot_ex, hunass_r⟩
              have hdens_lt : inst.density p.1 p.2 <
                  inst.density ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ := by
                rw [MatchingInstance.density_eq, MatchingInstance.density_eq, hval_top r hr]
                change inst.val p.1 p.2 / (1 / 2) < ((m : ℝ) + 1) / (1 / 2)
                linarith
              rcases minPair_le inst st.active hne hmem_act with heq | hlt
              · exact htop r hr heq.symm
              · exact pairLt_asymm inst (Or.inl hdens_lt) hlt
            -- Hence `p.1` must be odd!
            have hp1_odd : p.1.val % 2 = 1 := by
              have hp1_lt := p.1.isLt
              by_contra hev
              set r₁ := p.1.val / 2
              have hr₁ : r₁ < m := by omega
              have hp1_eq : p.1 = ⟨2 * r₁, by omega⟩ := Fin.ext (by dsimp; omega)
              have hocc1 := hall_top r₁ hr₁
              rw [← hp1_eq] at hocc1
              exact hp_unass ⟨2 * r₁ + 1, by omega⟩ hocc1
            -- Now case split on `p.2` odd vs even:
            by_cases hp2_odd : p.2.val % 2 = 1
            · -- `p.2 = 2*r₂ + 1` is occupied by `2*r₂` with value `m + 1 > m ≥ val p.1 p.2`!
              have hp2_lt := p.2.isLt
              set r₂ := p.2.val / 2
              have hr₂ : r₂ < m := by omega
              have hp2_eq : p.2 = ⟨2 * r₂ + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hocc_p2 : st.occ p.2 = some ⟨2 * r₂, by omega⟩ := by
                rw [hp2_eq]; exact hall_top r₂ hr₂
              have hfit_occ : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p.1)
                  (inst.size ⟨2 * r₂, by omega⟩) := hp_fit
              have hval_r2 : inst.val ⟨2 * r₂, by omega⟩ p.2 = (m : ℝ) + 1 := by
                rw [hp2_eq]; exact hval_top r₂ hr₂
              have hnrep : ¬ AugmGreedyMode.mech3Fix.replaces inst p.1
                  ⟨2 * r₂, by omega⟩ p.2 := by
                rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
              rw [augmGreedyStep_some_reject .mech3Fix inst hhalt hne hp_def hocc_p2 hfit_occ hnrep]
              dsimp only
              refine ⟨h1, h2, fun r hr' hex ↦ ?_⟩
              rcases Finset.mem_insert.1 hex with heq | hex'
              · exact absurd heq.symm (htop r hr')
              · exact h3 r hr' hex'
            · -- `p.2` is even, `p.1` is odd; updating `p.2` preserves `(h1, h2, h3)`!
              have hp2_ne_odd : ∀ r (hr : r < m),
                  (⟨2 * r + 1, by omega⟩ : Fin (2 * m)) ≠ p.2 := fun r _ heq ↦ by
                have := congrArg Fin.val heq; dsimp at this; omega
              have hp1_ne_even : ∀ r (hr : r < m),
                  p.1 ≠ (⟨2 * r, by omega⟩ : Fin (2 * m)) := fun r _ heq ↦ by
                have := congrArg Fin.val heq; dsimp at this; omega
              cases hocc_p2 : st.occ p.2 with
              | none =>
                rw [augmGreedyStep_none_fit .mech3Fix inst hhalt hne hp_def hocc_p2 hp_fit]
                dsimp only
                refine ⟨fun r hr j hocc ↦ ?_, fun r hr a hocc ↦ ?_, fun r hr hex ↦ ?_⟩
                · by_cases hj : j = p.2
                  · subst hj
                    simp only [Function.update_self, Option.some.injEq] at hocc
                    exact absurd hocc (hp1_ne_even r hr)
                  · rw [Function.update_of_ne hj] at hocc; exact h1 r hr j hocc
                · rw [Function.update_of_ne (hp2_ne_odd r hr)] at hocc; exact h2 r hr a hocc
                · rw [Function.update_of_ne (hp2_ne_odd r hr)]
                  rcases Finset.mem_insert.1 hex with heq | hex'
                  · exact absurd heq.symm (htop r hr)
                  · exact h3 r hr hex'
              | some i' =>
                have hfit_occ : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p.1)
                    (inst.size i') := hp_fit
                by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst p.1 i' p.2
                · rw [augmGreedyStep_some_replace .mech3Fix inst hhalt hne hp_def hocc_p2 hfit_occ
                    hrep]
                  dsimp only
                  refine ⟨fun r hr j hocc ↦ ?_, fun r hr a hocc ↦ ?_, fun r hr hex ↦ ?_⟩
                  · by_cases hj : j = p.2
                    · subst hj
                      simp only [Function.update_self, Option.some.injEq] at hocc
                      exact absurd hocc (hp1_ne_even r hr)
                    · rw [Function.update_of_ne hj] at hocc; exact h1 r hr j hocc
                  · rw [Function.update_of_ne (hp2_ne_odd r hr)] at hocc; exact h2 r hr a hocc
                  · rw [Function.update_of_ne (hp2_ne_odd r hr)]
                    rcases Finset.mem_insert.1 hex with heq | hex'
                    · exact absurd heq.symm (htop r hr)
                    · exact h3 r hr hex'
                · rw [augmGreedyStep_some_reject .mech3Fix inst hhalt hne hp_def hocc_p2 hfit_occ
                    hrep]
                  dsimp only
                  refine ⟨h1, h2, fun r hr hex ↦ ?_⟩
                  rcases Finset.mem_insert.1 hex with heq | hex'
                  · exact absurd heq.symm (htop r hr)
                  · exact h3 r hr hex'
        · rw [augmGreedyStep_of_empty .mech3Fix inst hhalt hne]
          exact ⟨h1, h2, h3⟩
  -- Deduce `welfare inst (augmGreedyFix inst) ≤ m * (m + 1)`:
  have hG_bound : welfare inst (augmGreedyFix inst) ≤ (m : ℝ) * ((m : ℝ) + 1) := by
    obtain ⟨h1, _, _⟩ := hinv ((2 * m) * (2 * m) + 1)
    -- Every even position contributes `0`, every odd position contributes `≤ m + 1`!
    have hpt : ∀ j : Fin (2 * m),
        (match augmGreedyFix inst j with | none => (0 : ℝ) | some i => inst.val i j) ≤
        if j.val % 2 = 0 then 0 else (m : ℝ) + 1 := by
      intro j
      split_ifs with hj_ev
      · cases hocc : augmGreedyFix inst j with
        | none => exact le_rfl
        | some i =>
          have hi_odd : i.val % 2 = 1 := by
            have hi_lt := i.isLt
            by_contra hi_ev
            set r := i.val / 2
            have hr : r < m := by omega
            have hi_eq : i = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp; omega)
            have hocc' : (augmGreedyTrace .mech3Fix inst ((2 * m) * (2 * m) + 1)).occ j =
                some ⟨2 * r, by omega⟩ := by
              rw [← hi_eq]; exact hocc
            have hj_eq := h1 r hr j hocc'
            have := congrArg Fin.val hj_eq; dsimp at this; omega
          have hne : j.val ≠ i.val := by omega
          have hi_ne0 : ¬ (i.val % 2 = 0) := by omega
          simp [inst, hi_ne0, hne]
      · cases augmGreedyFix inst j with
        | none => linarith
        | some i => exact hval_le i j
    have hodd_set : (Finset.univ.filter fun j : Fin (2 * m) ↦ ¬ j.val % 2 = 0).card = m := by
      refine Finset.card_bij (fun j _ ↦ (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1' := (Finset.mem_filter.1 hj₁).2
        have h2' := (Finset.mem_filter.1 hj₂).2
        have hdiv := congrArg Fin.val heq; dsimp at hdiv
        exact Fin.ext (by omega)
      · intro r _
        have hr_lt := r.isLt
        exact ⟨⟨2 * r.val + 1, by omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
    rw [welfare_eq_sum]
    refine le_trans (Finset.sum_le_sum
      (g := fun j : Fin (2 * m) ↦ if j.val % 2 = 0 then (0 : ℝ) else (m : ℝ) + 1)
      fun j _ ↦ ?_) ?_
    · exact le_trans (by cases augmGreedyFix inst j <;> exact le_rfl) (hpt j)
    · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hodd_set,
        nsmul_eq_mul]
  -- Bound `welfare inst (gVMax inst) ≤ m + 1`:
  have hvmax_le : welfare inst (gVMax inst) ≤ (m : ℝ) + 1 := by
    rw [welfare_gVMax inst hvalid.val_nonneg]
    exact maxFeasibleSingleValue_le inst (by linarith) fun i j _ ↦ hval_le i j
  -- Optimal matching `M_opt j = some j`: feasible, welfare = `2 * m^2`!
  let M : Allocation (2 * m) (2 * m) := fun j ↦ some j
  have hM_match : IsMatching M := fun _ _ _ h₁ h₂ ↦ Option.some.inj (h₁.trans h₂.symm)
  have hM_cap : usedCapacity inst M ≤ inst.cap := by
    rw [usedCapacity_eq_sum]
    have hsum : ∑ j : Fin (2 * m), (match M j with | none => (0 : ℝ) | some i => inst.size i) =
        (m : ℝ) := by
      simp only [M, inst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum]; dsimp [inst]; linarith
  have hM_val : welfare inst M = 2 * (m : ℝ) ^ 2 := by
    rw [welfare_eq_sum]
    have hterm : ∀ j : Fin (2 * m), inst.val j j = (m : ℝ) := fun j ↦ by
      dsimp [inst]; simp
    simp only [M, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  -- Conclude `(8 - ε) * expectedWelfareFinalMechFix inst < 2 * m^2`!
  refine ⟨2 * m, 2 * m, inst, M, hvalid, ⟨hM_match, hM_cap⟩, ?_⟩
  rw [expectedWelfareFinalMechFix_eq, hM_val]
  have hmε : 64 < ε * (m : ℝ) := by rw [div_lt_iff₀ hε] at hm_eps; linarith
  by_cases h8 : 0 ≤ 8 - ε
  · have h1 : (8 - ε) * ((1 / 4 : ℝ) * welfare inst (augmGreedyFix inst) +
        (3 / 4 : ℝ) * welfare inst (gVMax inst)) ≤
        (8 - ε) * ((1 / 4 : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) + (3 / 4 : ℝ) * ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h8
    have h2 : (8 - ε) * ((1 / 4 : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) + (3 / 4 : ℝ) * ((m : ℝ) + 1)) <
        2 * (m : ℝ) ^ 2 := by
      have h3 : 8 * (m : ℝ) + 6 < (ε / 4) * ((m : ℝ) + 3) * ((m : ℝ) + 1) := by nlinarith
      nlinarith
    linarith
  · push Not at h8
    have hG_nn : 0 ≤ welfare inst (augmGreedyFix inst) :=
      Finset.sum_nonneg fun j _ ↦ by
        cases augmGreedyFix inst j with
        | none => exact le_rfl
        | some i => exact hvalid.val_nonneg i j
    have hv_nn : 0 ≤ welfare inst (gVMax inst) := by
      rw [welfare_gVMax inst hvalid.val_nonneg]
      exact maxFeasibleSingleValue_nonneg inst
    nlinarith

end Papers.arxiv_2605_12040

