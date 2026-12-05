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
import Papers.arxiv_2605_12040.ConcreteEval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A (Limitations of Max-Greedy) and Appendix B (No-Stop Relaxation)

Formalizes Appendix A and Appendix B of `arXiv:2605.12040`:

* **Appendix A (`app:limitation-existing`, `main.tex:661-705`)**: standard greedy matching
  subroutines `greedyByDensity` (`G(r_d)`), `greedyByValue` (`G(r_v)`), and **Definition 3**
  `maxGreedy` (`max(G(r_d), G(r_v))`), together with **Proposition 4 (`prp:bad_instance`)**:
  `maxGreedy` is a `k`-approximation (`prop_max_greedy_approx_upper`), achieves linear ratio
  `(3ℓ + 1) / (4(1 + ε))` on the paper's exact `k = 2ℓ` position-auction family
  (`prop_max_greedy_lower_paper`), and is asymptotically tight up to `1 + o(1)` (well within a
  factor of 2) on a sharp `k`-position family (`prop_max_greedy_lower_sharp`).
* **Appendix B (`app:examp`, `main.tex:750-763`)**: **Proposition 5 (`prop:stop`)**, showing on the
  exact 4-agent, 2-position auction (`W = 10, a = [1, 0.45]`) that removing the stopping rule of
  Mechanism 3 (`augmGreedyFixNoStop`) yields a non-monotone allocation rule.

## Main definitions

* `greedyByDensity`, `greedyByValue`, `maxGreedy`: `G(r_d)`, `G(r_v)`, and Definition 3.
* `prop5Auction`, `prop5Bids₁`, `prop5Bids₂`: Appendix B 4-agent, 2-position auction.

## Main results

* `greedyByDensity_isFeasible`, `greedyByValue_isFeasible`, `maxGreedy_isFeasible`: feasibility.
* `prop_max_greedy_approx_upper`: `maxGreedy` achieves a `k`-approximation (`prp:bad_instance`).
* `prop_max_greedy_lower_paper`: paper's `k = 2ℓ` position-auction family (`main.tex:687-705`).
* `prop_max_greedy_lower_sharp`: sharp `k`-position family (`ratio > k - η`).
* `prop_no_stop_not_monotone`: **Proposition 5 (`prop:stop`, `main.tex:754-763`)**.
-/

public section

namespace Papers.arxiv_2605_12040

/-! ### Appendix A: Standard Greedy Matching Algorithms and Definition 3 -/

/-- Execution state of a standard single-pass greedy matching algorithm (`main.tex:667-669`). -/
@[ext] structure GreedyState (n k : ℕ) where
  /-- Current partial matching. -/
  occ : Allocation n k
  /-- Unprocessed agent-position pairs. -/
  remaining : Finset (Fin n × Fin k)
  /-- Remaining capacity `w`. -/
  remCap : ℝ

/-- Minimum pair of a nonempty finset under a transitive, trichotomous relation `r`. -/
@[expose] noncomputable def greedyMin {n k : ℕ}
    (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (S : Finset (Fin n × Fin k)) (hS : S.Nonempty) : Fin n × Fin k :=
  Classical.choose (exists_min_of_strictLinear r htrans htrich S hS)

private theorem greedyMin_mem {n k : ℕ} (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z) (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (S : Finset (Fin n × Fin k)) (hS : S.Nonempty) :
    greedyMin r htrans htrich S hS ∈ S :=
  (Classical.choose_spec (exists_min_of_strictLinear r htrans htrich S hS)).1

private theorem greedyMin_le {n k : ℕ} (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z) (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (S : Finset (Fin n × Fin k)) (hS : S.Nonempty) {q : Fin n × Fin k} (hq : q ∈ S) :
    q = greedyMin r htrans htrich S hS ∨ r (greedyMin r htrans htrich S hS) q :=
  (Classical.choose_spec (exists_min_of_strictLinear r htrans htrich S hS)).2 q hq

/-- Single step of a standard greedy matching algorithm ordered by a strict linear order `r`. -/
@[expose] noncomputable def greedyStep {n k : ℕ} (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (inst : MatchingInstance n k) (st : GreedyState n k) : GreedyState n k := by
  classical
  exact if hne : st.remaining.Nonempty then
    let p := greedyMin r htrans htrich st.remaining hne
    if st.occ p.2 = none ∧ (∀ j, st.occ j ≠ some p.1) ∧ inst.size p.1 ≤ st.remCap then
      { occ := Function.update st.occ p.2 (some p.1)
        remaining := (st.remaining.erase p).filter (fun q ↦ q.1 ≠ p.1 ∧ q.2 ≠ p.2)
        remCap := st.remCap - inst.size p.1 }
    else
      { st with remaining := st.remaining.erase p }
  else st

/-- Iterate `greedyStep` for `t` steps from the empty matching with all pairs remaining. -/
@[expose] noncomputable def greedyTrace {n k : ℕ} (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (inst : MatchingInstance n k) : ℕ → GreedyState n k
  | 0 => { occ := emptyAllocation n k, remaining := Finset.univ, remCap := inst.cap }
  | t + 1 => greedyStep r htrans htrich inst (greedyTrace r htrans htrich inst t)

/-- Final allocation produced by standard greedy matching after `n * k` steps. -/
@[expose] noncomputable def greedyAlloc {n k : ℕ} (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (inst : MatchingInstance n k) : Allocation n k :=
  (greedyTrace r htrans htrich inst (n * k)).occ

/-- **Greedy-by-Density (`G(r_d)`, `main.tex:667`)**: single-pass greedy matching in decreasing
density order `pairLt inst`. -/
@[expose] noncomputable def greedyByDensity {n k : ℕ} (inst : MatchingInstance n k) :
    Allocation n k :=
  greedyAlloc (pairLt inst) (fun a b ↦ pairLt_trans inst a b) (pairLt_trichotomy inst) inst

/-- **Greedy-by-Value (`G(r_v)`, `main.tex:669`)**: single-pass greedy matching in decreasing value
order `valPairLt inst`. -/
@[expose] noncomputable def greedyByValue {n k : ℕ} (inst : MatchingInstance n k) :
    Allocation n k :=
  greedyAlloc (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b) (valPairLt_trichotomy inst) inst

/-- **Definition 3 (`main.tex:672-674`)**: `max(G(r_d), G(r_v))` outputs whichever of
Greedy-by-Density and Greedy-by-Value achieves higher social welfare. -/
@[expose] noncomputable def maxGreedy {n k : ℕ} (inst : MatchingInstance n k) : Allocation n k := by
  classical
  exact if welfare inst (greedyByDensity inst) ≥ welfare inst (greedyByValue inst) then
    greedyByDensity inst
  else
    greedyByValue inst

/-- Welfare of `maxGreedy` equals the maximum of the welfares of `G(r_d)` and `G(r_v)`. -/
theorem welfare_maxGreedy {n k : ℕ} (inst : MatchingInstance n k) :
    welfare inst (maxGreedy inst) =
      max (welfare inst (greedyByDensity inst)) (welfare inst (greedyByValue inst)) := by
  classical
  unfold maxGreedy
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

private theorem greedyTrace_invariants {n k : ℕ}
    (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) (t : ℕ) :
    let st := greedyTrace r htrans htrich inst t
    IsMatching st.occ ∧
    st.remCap + usedCapacity inst st.occ = inst.cap ∧
    0 ≤ st.remCap ∧
    (st.remaining.card + t ≤ n * k ∨ st.remaining = ∅) := by
  classical
  induction t with
  | zero =>
    refine ⟨isMatching_empty n k, by simp [greedyTrace, usedCapacity_empty], hcap, Or.inl ?_⟩
    simp [greedyTrace]
  | succ t ih =>
    rcases ih with ⟨hm, hacc, hnn, hcard⟩
    dsimp only
    rw [greedyTrace]
    set st := greedyTrace r htrans htrich inst t
    unfold greedyStep
    by_cases hne : st.remaining.Nonempty
    · simp only [hne, ↓reduceDIte]
      set p := greedyMin r htrans htrich st.remaining hne
      have hp_mem : p ∈ st.remaining := greedyMin_mem r htrans htrich st.remaining hne
      have hcard_lt : (st.remaining.erase p).card + 1 = st.remaining.card :=
        Finset.card_erase_add_one hp_mem
      have hcard_er : (st.remaining.erase p).card + (t + 1) ≤ n * k := by
        rcases hcard with hle | hemp
        · omega
        · rw [hemp] at hp_mem; exact absurd hp_mem (Finset.notMem_empty _)
      split_ifs with hcond
      · dsimp only
        rcases hcond with ⟨hnone, hunass, hfit⟩
        refine ⟨?_, ?_, by linarith, Or.inl ?_⟩
        · intro j₁ j₂ i h₁ h₂
          by_cases hj₁ : j₁ = p.2 <;> by_cases hj₂ : j₂ = p.2
          · exact hj₁.trans hj₂.symm
          · rw [hj₁, Function.update_self] at h₁
            rw [Function.update_of_ne hj₂] at h₂
            have hi : i = p.1 := (Option.some.inj h₁).symm
            exact absurd (hi ▸ h₂) (hunass j₂)
          · rw [Function.update_of_ne hj₁] at h₁
            rw [hj₂, Function.update_self] at h₂
            have hi : i = p.1 := (Option.some.inj h₂).symm
            exact absurd (hi ▸ h₁) (hunass j₁)
          · rw [Function.update_of_ne hj₁] at h₁
            rw [Function.update_of_ne hj₂] at h₂
            exact hm j₁ j₂ i h₁ h₂
        · have hupd : usedCapacity inst (Function.update st.occ p.2 (some p.1)) =
              usedCapacity inst st.occ + inst.size p.1 := by
            rw [usedCapacity_eq_sum, usedCapacity_eq_sum]
            have h1 := Finset.add_sum_erase Finset.univ
              (fun j : Fin k ↦ match Function.update st.occ p.2 (some p.1) j with
                | none => (0 : ℝ) | some u => inst.size u) (Finset.mem_univ p.2)
            have h2 := Finset.add_sum_erase Finset.univ
              (fun j : Fin k ↦ match st.occ j with
                | none => (0 : ℝ) | some u => inst.size u) (Finset.mem_univ p.2)
            have heq : ∑ j ∈ Finset.univ.erase p.2,
                (match Function.update st.occ p.2 (some p.1) j with
                  | none => (0 : ℝ) | some u => inst.size u) =
                ∑ j ∈ Finset.univ.erase p.2,
                (match st.occ j with | none => (0 : ℝ) | some u => inst.size u) :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have h1' : ∑ x : Fin k,
                (match Function.update st.occ p.2 (some p.1) x with
                  | none => (0 : ℝ) | some u => inst.size u) =
                inst.size p.1 + ∑ x ∈ Finset.univ.erase p.2,
                  (match st.occ x with | none => (0 : ℝ) | some u => inst.size u) := by
              rw [← h1, heq, Function.update_self]
            have h2' : ∑ x : Fin k,
                (match st.occ x with | none => (0 : ℝ) | some u => inst.size u) =
                ∑ x ∈ Finset.univ.erase p.2,
                  (match st.occ x with | none => (0 : ℝ) | some u => inst.size u) := by
              rw [← h2, hnone, zero_add]
            change ∑ x : Fin k, (match Function.update st.occ p.2 (some p.1) x with
                | none => (0 : ℝ) | some u => inst.size u) =
              (∑ x : Fin k, match st.occ x with | none => (0 : ℝ) | some u => inst.size u) +
                inst.size p.1
            rw [h1', h2']; ring
          linarith
        · have hfilt : ((st.remaining.erase p).filter (fun q ↦ q.1 ≠ p.1 ∧ q.2 ≠ p.2)).card ≤
              (st.remaining.erase p).card := Finset.card_filter_le _ _
          omega
      · exact ⟨hm, hacc, hnn, Or.inl hcard_er⟩
    · simp only [hne, ↓reduceDIte]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨hm, hacc, hnn, Or.inr hne⟩

private theorem greedyTrace_remaining_empty {n k : ℕ}
    (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) :
    (greedyTrace r htrans htrich inst (n * k)).remaining = ∅ := by
  rcases (greedyTrace_invariants r htrans htrich inst hcap (n * k)).2.2.2 with hle | hemp
  · exact Finset.card_eq_zero.1 (by omega)
  · exact hemp

private theorem greedyTrace_occ_mono {n k : ℕ}
    (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (inst : MatchingInstance n k) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {j : Fin k} {i : Fin n}
    (h : (greedyTrace r htrans htrich inst t₁).occ j = some i) :
    (greedyTrace r htrans htrich inst t₂).occ j = some i := by
  classical
  induction t₂ with
  | zero =>
    have ht : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst ht; exact h
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact h
    · have hprev := ih (Nat.lt_succ_iff.1 hlt)
      rw [greedyTrace]
      set st := greedyTrace r htrans htrich inst t₂
      unfold greedyStep
      by_cases hne : st.remaining.Nonempty
      · simp only [hne, ↓reduceDIte]
        split_ifs with hcond
        · dsimp only
          have hjne : j ≠ (greedyMin r htrans htrich st.remaining hne).2 := fun heq ↦ by
            rw [heq, hcond.1] at hprev; cases hprev
          rw [Function.update_of_ne hjne]; exact hprev
        · exact hprev
      · simp only [hne, ↓reduceDIte]; exact hprev

/-- Every single-pass greedy matching produces a feasible allocation when `0 ≤ inst.cap`. -/
theorem greedyAlloc_isFeasible {n k : ℕ}
    (r : (Fin n × Fin k) → (Fin n × Fin k) → Prop)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) :
    IsFeasible inst (greedyAlloc r htrans htrich inst) := by
  obtain ⟨hm, hacc, hnn, _⟩ := greedyTrace_invariants r htrans htrich inst hcap (n * k)
  exact ⟨hm, by unfold greedyAlloc; linarith⟩

/-- `greedyByDensity` produces a feasible allocation. -/
theorem greedyByDensity_isFeasible {n k : ℕ} (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) :
    IsFeasible inst (greedyByDensity inst) :=
  greedyAlloc_isFeasible _ _ _ inst hcap

/-- `greedyByValue` produces a feasible allocation. -/
theorem greedyByValue_isFeasible {n k : ℕ} (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) :
    IsFeasible inst (greedyByValue inst) :=
  greedyAlloc_isFeasible _ _ _ inst hcap

/-- `maxGreedy` produces a feasible allocation. -/
theorem maxGreedy_isFeasible {n k : ℕ} (inst : MatchingInstance n k) (hcap : 0 ≤ inst.cap) :
    IsFeasible inst (maxGreedy inst) := by
  classical
  unfold maxGreedy
  split_ifs
  · exact greedyByDensity_isFeasible inst hcap
  · exact greedyByValue_isFeasible inst hcap

/-- **Proposition 4 (`prp:bad_instance`, `main.tex:679-686`, upper bound)**: for every valid
matching instance and every allocation `M` (in particular, every feasible allocation),
`max(G(r_d), G(r_v))` achieves a `k`-approximation:
`welfare inst M ≤ k · welfare inst (maxGreedy inst)`. -/
theorem prop_max_greedy_approx_upper {n k : ℕ} (inst : MatchingInstance n k)
    (hvalid : ValidMatchingInstance inst) (M : Allocation n k) :
    welfare inst M ≤ (k : ℝ) * welfare inst (maxGreedy inst) := by
  classical
  by_cases hne : (Finset.univ : Finset (Fin n × Fin k)).Nonempty
  · set p₀ := greedyMin (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
      (valPairLt_trichotomy inst) Finset.univ hne
    have hp₀_max : ∀ i j, inst.val i j ≤ inst.val p₀.1 p₀.2 := fun i j ↦ by
      rcases greedyMin_le (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
        (valPairLt_trichotomy inst) Finset.univ hne (Finset.mem_univ (i, j)) with heq | hlt
      · have heq' : (i, j) = p₀ := heq
        rw [← congrArg Prod.fst heq', ← congrArg Prod.snd heq']
      · rcases hlt with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.ge
    have hnk_pos : 1 ≤ n * k := by
      have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ p₀.1))
      have hk : 0 < k := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ p₀.2))
      exact Nat.mul_pos hn hk
    -- At step 1 of `greedyByValue`, `p₀` is placed at `p₀.2` (since `size p₀.1 ≤ cap`), and stays!
    have hstep1 : (greedyTrace (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
        (valPairLt_trichotomy inst) inst 1).occ p₀.2 = some p₀.1 := by
      rw [greedyTrace, greedyTrace]
      unfold greedyStep
      dsimp only
      simp only [hne, ↓reduceDIte]
      have hcond : emptyAllocation n k p₀.2 = none ∧ (∀ j, emptyAllocation n k j ≠ some p₀.1) ∧
          inst.size p₀.1 ≤ inst.cap :=
        ⟨rfl, fun _ h ↦ (by rw [emptyAllocation_eq_none] at h; cases h), hvalid.size_le_cap p₀.1⟩
      split_ifs with h
      · exact Function.update_self p₀.2 (some p₀.1) (emptyAllocation n k)
      · exact absurd hcond h
    have hocc_fin : greedyByValue inst p₀.2 = some p₀.1 :=
      greedyTrace_occ_mono _ _ _ inst hnk_pos hstep1
    have hv_lb : inst.val p₀.1 p₀.2 ≤ welfare inst (greedyByValue inst) := by
      rw [welfare_eq_sum]
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin k ↦ match greedyByValue inst j with
          | none => (0 : ℝ) | some i => inst.val i j)
        (fun j _ ↦ by cases greedyByValue inst j with
          | none => exact le_rfl | some i => exact hvalid.val_nonneg i j)
        (Finset.mem_univ p₀.2)
      rw [hocc_fin] at hsingle
      exact hsingle
    have hM_le : welfare inst M ≤ (k : ℝ) * inst.val p₀.1 p₀.2 := by
      rw [welfare_eq_sum]
      refine le_trans (Finset.sum_le_sum (g := fun _ ↦ inst.val p₀.1 p₀.2) fun j _ ↦ ?_) ?_
      · cases M j with
        | none => exact hvalid.val_nonneg p₀.1 p₀.2
        | some i => exact hp₀_max i j
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    rw [welfare_maxGreedy]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc welfare inst M
        ≤ (k : ℝ) * inst.val p₀.1 p₀.2 := hM_le
      _ ≤ (k : ℝ) * welfare inst (greedyByValue inst) := mul_le_mul_of_nonneg_left hv_lb hk_nn
      _ ≤ (k : ℝ) * max (welfare inst (greedyByDensity inst))
            (welfare inst (greedyByValue inst)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hk_nn
  · -- Empty product `Fin n × Fin k`: every position is unoccupied, so `welfare inst M = 0`.
    have hM0 : welfare inst M = 0 := by
      rw [welfare_eq_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      cases h : M j with
      | none => rfl
      | some i => exact absurd ⟨(i, j), Finset.mem_univ _⟩ hne
    have hG_nn : 0 ≤ welfare inst (maxGreedy inst) := by
      rw [welfare_eq_sum]
      exact Finset.sum_nonneg fun j _ ↦ by
        cases maxGreedy inst j with
        | none => exact le_rfl | some i => exact hvalid.val_nonneg i j
    rw [hM0]
    exact mul_nonneg (Nat.cast_nonneg k) hG_nn

-- Shared helper 1: unique maximum-value pair of size `cap` forces `greedyByValue = single`.
private theorem greedyByValue_eq_single_of_unique_full {n k : ℕ} (inst : MatchingInstance n k)
    (hsize : ∀ i, 0 < inst.size i) {p₀ : Fin n × Fin k} (hfull : inst.size p₀.1 = inst.cap)
    (htop : ∀ q : Fin n × Fin k, q ≠ p₀ → inst.val q.1 q.2 < inst.val p₀.1 p₀.2) :
    greedyByValue inst = singleAllocation p₀.1 p₀.2 := by
  classical
  have hnk_pos : 1 ≤ n * k := by
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ p₀.1))
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ p₀.2))
    exact Nat.mul_pos hn hk
  have hstep1 :
      let st1 := greedyTrace (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
        (valPairLt_trichotomy inst) inst 1
      st1.occ = singleAllocation p₀.1 p₀.2 ∧ st1.remCap = 0 := by
    dsimp only
    rw [greedyTrace, greedyTrace]
    unfold greedyStep
    have hne : (Finset.univ : Finset (Fin n × Fin k)).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
    simp only [hne, ↓reduceDIte]
    set p := greedyMin (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
      (valPairLt_trichotomy inst) Finset.univ hne
    have hpp₀ : p = p₀ := by
      by_contra hne_p
      rcases greedyMin_le (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
        (valPairLt_trichotomy inst) Finset.univ hne (Finset.mem_univ p₀) with heq | hlt
      · exact hne_p heq.symm
      · exact valPairLt_irrefl inst p (valPairLt_trans inst hlt (Or.inl (htop p hne_p)))
    have hcond : emptyAllocation n k p.2 = none ∧ (∀ j, emptyAllocation n k j ≠ some p.1) ∧
        inst.size p.1 ≤ inst.cap :=
      ⟨rfl, fun _ h ↦ (by rw [emptyAllocation_eq_none] at h; cases h), by rw [hpp₀, hfull]⟩
    split_ifs
    refine ⟨?_, by rw [hpp₀, hfull, sub_self]⟩
    rw [hpp₀]
    funext j
    dsimp only
    by_cases hj : j = p₀.2
    · subst hj; rw [Function.update_self, singleAllocation_self]
    · rw [Function.update_of_ne hj, singleAllocation_of_ne _ hj, emptyAllocation_eq_none]
  have hconst : ∀ t : ℕ, 1 ≤ t →
      let st := greedyTrace (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
        (valPairLt_trichotomy inst) inst t
      st.occ = singleAllocation p₀.1 p₀.2 ∧ st.remCap = 0 := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le ht with h1 | hgt
      · injection h1 with ht0; subst ht0; exact hstep1
      · obtain ⟨hocc, hrc⟩ := ih (Nat.lt_succ_iff.1 hgt)
        dsimp only
        rw [greedyTrace]
        set st := greedyTrace (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
          (valPairLt_trichotomy inst) inst t
        unfold greedyStep
        by_cases hne : st.remaining.Nonempty
        · simp only [hne, ↓reduceDIte]
          set p := greedyMin (valPairLt inst) (fun a b ↦ valPairLt_trans inst a b)
            (valPairLt_trichotomy inst) st.remaining hne
          have hnfit : ¬ inst.size p.1 ≤ st.remCap := by rw [hrc]; linarith [hsize p.1]
          have hcond : ¬ (st.occ p.2 = none ∧ (∀ j, st.occ j ≠ some p.1) ∧
              inst.size p.1 ≤ st.remCap) := fun h ↦ hnfit h.2.2
          simp only [hcond, ↓reduceIte]
          exact ⟨hocc, hrc⟩
        · simp only [hne, ↓reduceDIte]; exact ⟨hocc, hrc⟩
  exact (hconst (n * k) hnk_pos).1

-- Shared helper 2: high-density `S₂` fills the first `m` positions under `greedyByDensity`.
private theorem greedyByDensity_prefix_mem {n k : ℕ} (inst : MatchingInstance n k)
    (hcap : 0 ≤ inst.cap) (hsize : ∀ i, 0 < inst.size i)
    (m : ℕ) (hm : m ≤ k) (S₂ : Finset (Fin n)) (hcard : S₂.card = m) (D : ℝ)
    (hhi : ∀ i ∈ S₂, ∀ j : Fin k, j.val < m → D ≤ inst.density i j)
    (hlo : ∀ i : Fin n, ∀ j : Fin k, ¬ (i ∈ S₂ ∧ j.val < m) → inst.density i j < D)
    (hsum_cap : ∑ i ∈ S₂, inst.size i ≤ inst.cap) :
    ∀ j : Fin k, j.val < m → ∃ i ∈ S₂, greedyByDensity inst j = some i := by
  classical
  have hfree_of_empty : ∀ (occ : Allocation n k) (j₁ : Fin k),
      j₁.val < m → occ j₁ = none →
      (∀ j' i', occ j' = some i' → i' ∈ S₂ ∧ j'.val < m) →
      ∃ i₁ ∈ S₂, ∀ j', occ j' ≠ some i₁ := by
    intro occ j₁ hj₁_lt hj₁_none honly
    let assigned := S₂.filter fun i ↦ ∃ j' : Fin k, occ j' = some i
    let occPos := (Finset.univ : Finset (Fin k)).filter fun j' ↦ j'.val < m ∧ occ j' ≠ none
    have hcard_le : assigned.card ≤ occPos.card := by
      refine Finset.card_le_card_of_injOn
        (fun i ↦ if h : ∃ j', occ j' = some i then Classical.choose h else j₁) ?_ ?_
      · intro i hi
        have hex := (Finset.mem_filter.1 hi).2
        simp only [hex, ↓reduceDIte]
        have hspec := Classical.choose_spec hex
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (honly _ _ hspec).2, by rw [hspec]; exact Option.some_ne_none i⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have hex₁ := (Finset.mem_filter.1 hi₁).2
        have hex₂ := (Finset.mem_filter.1 hi₂).2
        simp only [hex₁, hex₂, ↓reduceDIte] at heq
        have h1 := Classical.choose_spec hex₁
        have h2 := Classical.choose_spec hex₂
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
    let pref := (Finset.univ : Finset (Fin k)).filter fun j' ↦ j'.val < m
    have hss_pos : occPos ⊂ pref := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j' hj' ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hj').2.1⟩, fun heq ↦ ?_⟩
      have hj₁_mem : j₁ ∈ pref := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₁_lt⟩
      rw [← heq] at hj₁_mem
      exact (Finset.mem_filter.1 hj₁_mem).2.2 hj₁_none
    have hpref_card : pref.card = m := by
      refine Finset.card_bij (fun j' hj' ↦ (⟨j'.val, (Finset.mem_filter.1 hj').2⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro r _
        exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hm⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
    have hass_lt : assigned.card < S₂.card := by
      have hlt_m : occPos.card < m := calc
        occPos.card < pref.card := Finset.card_lt_card hss_pos
        _ = m := hpref_card
      omega
    have hss : assigned ⊂ S₂ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h ↦ by
        rw [h] at hass_lt; exact lt_irrefl _ hass_lt⟩
    obtain ⟨i₁, hi₁_S2, hi₁_not⟩ := Finset.exists_of_ssubset hss
    exact ⟨i₁, hi₁_S2, fun j' hj' ↦ hi₁_not (Finset.mem_filter.2 ⟨hi₁_S2, j', hj'⟩)⟩
  have hinv : ∀ t : ℕ,
      let st := greedyTrace (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
        (pairLt_trichotomy inst) inst t
      (∀ j : Fin k, j.val < m → ∀ i, st.occ j = some i → i ∈ S₂) ∧
      ((∃ j₁ : Fin k, j₁.val < m ∧ st.occ j₁ = none) →
        (∀ j' : Fin k, ∀ i', st.occ j' = some i' → i' ∈ S₂ ∧ j'.val < m) ∧
        (∀ i ∈ S₂, ∀ j : Fin k, j.val < m → st.occ j = none →
          (∀ j', st.occ j' ≠ some i) → (i, j) ∈ st.remaining)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ _ _ h ↦ ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [greedyTrace] at h; dsimp at h; rw [emptyAllocation_eq_none] at h; cases h
      · intro _ _ h
        rw [greedyTrace] at h; dsimp at h; rw [emptyAllocation_eq_none] at h; cases h
      · intro _ _ _ _ _ _; exact Finset.mem_univ _
    | succ t ih =>
      rcases ih with ⟨hI1, hI2⟩
      dsimp only
      rw [greedyTrace]
      set st := greedyTrace (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
        (pairLt_trichotomy inst) inst t
      have hm_st := (greedyTrace_invariants (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
        (pairLt_trichotomy inst) inst hcap t).1
      have hacc_st := (greedyTrace_invariants (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
        (pairLt_trichotomy inst) inst hcap t).2.1
      by_cases hfull : ∀ j₁ : Fin k, j₁.val < m → st.occ j₁ ≠ none
      · have hfull_next : ∀ j₁ : Fin k, j₁.val < m →
            (greedyStep (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
              (pairLt_trichotomy inst) inst st).occ j₁ ≠ none := by
          intro j₁ hj₁
          cases hocc : st.occ j₁ with
          | none => exact absurd hocc (hfull j₁ hj₁)
          | some i =>
            have hnext := greedyTrace_occ_mono (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
              (pairLt_trichotomy inst) inst (Nat.le_succ t) hocc
            rw [greedyTrace] at hnext
            rw [hnext]; exact Option.some_ne_none i
        have hI1_next : ∀ j : Fin k, j.val < m → ∀ i,
            (greedyStep (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
              (pairLt_trichotomy inst) inst st).occ j = some i → i ∈ S₂ := by
          intro j hj i hi
          cases hocc : st.occ j with
          | none => exact absurd hocc (hfull j hj)
          | some i₀ =>
            have hnext := greedyTrace_occ_mono (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
              (pairLt_trichotomy inst) inst (Nat.le_succ t) hocc
            rw [greedyTrace] at hnext
            have heq : i = i₀ := Option.some.inj (hi.symm.trans hnext)
            exact heq ▸ hI1 j hj i₀ hocc
        exact ⟨hI1_next, fun ⟨j₁, hj₁, hnone⟩ ↦ absurd hnone (hfull_next j₁ hj₁)⟩
      · push Not at hfull
        obtain ⟨j₁, hj₁_lt, hj₁_none⟩ := hfull
        obtain ⟨honly, hrem_S2⟩ := hI2 ⟨j₁, hj₁_lt, hj₁_none⟩
        obtain ⟨i₁, hi₁_S2, hi₁_free⟩ := hfree_of_empty st.occ j₁ hj₁_lt hj₁_none honly
        have hpair_rem : (i₁, j₁) ∈ st.remaining := hrem_S2 i₁ hi₁_S2 j₁ hj₁_lt hj₁_none hi₁_free
        have hne : st.remaining.Nonempty := ⟨(i₁, j₁), hpair_rem⟩
        unfold greedyStep
        simp only [hne, ↓reduceDIte]
        set p := greedyMin (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
          (pairLt_trichotomy inst) st.remaining hne
        have hp_dens : D ≤ inst.density p.1 p.2 := by
          have h1 := hhi i₁ hi₁_S2 j₁ hj₁_lt
          rcases greedyMin_le (pairLt inst) (fun a b ↦ pairLt_trans inst a b)
            (pairLt_trichotomy inst) st.remaining hne hpair_rem with heq | hlt
          · have heq' : (i₁, j₁) = p := heq
            rw [← heq']; exact h1
          · exact le_trans h1 (pairLt_density_le hlt)
        have hp_good : p.1 ∈ S₂ ∧ p.2.val < m := by
          by_contra hnot
          exact not_lt_of_ge hp_dens (hlo p.1 p.2 hnot)
        have hp_fit_if : (∀ j', st.occ j' ≠ some p.1) → inst.size p.1 ≤ st.remCap := by
          intro hfree
          let assigned := S₂.filter fun i ↦ ∃ j' : Fin k, st.occ j' = some i
          have hused_eq : usedCapacity inst st.occ = ∑ i ∈ assigned, inst.size i := by
            rw [usedCapacity_eq_sum]
            let J := (Finset.univ : Finset (Fin k)).filter fun j' ↦ (st.occ j').isSome
            trans ∑ j' ∈ J, (match st.occ j' with | none => (0 : ℝ) | some u => inst.size u)
            · exact (Finset.sum_subset (Finset.subset_univ _) fun j' _ hj' ↦ by
                cases h : st.occ j' with
                | none => rfl
                | some u =>
                  exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [h]⟩) hj').symm
            refine Finset.sum_nbij'
              (fun j' ↦ match st.occ j' with | none => p.1 | some u => u)
              (fun i ↦ if h : ∃ j', st.occ j' = some i then Classical.choose h else j₁)
              ?_ ?_ ?_ ?_ ?_
            · intro j' hj'
              have hs := (Finset.mem_filter.1 hj').2
              cases h : st.occ j' with
              | none => simp [h] at hs
              | some u => exact Finset.mem_filter.2 ⟨(honly j' u h).1, j', h⟩
            · intro i hi
              have hex := (Finset.mem_filter.1 hi).2
              simp only [hex, ↓reduceDIte]
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Classical.choose_spec hex]; rfl⟩
            · intro j' hj'
              have hs := (Finset.mem_filter.1 hj').2
              cases h : st.occ j' with
              | none => simp [h] at hs
              | some u =>
                have hex : ∃ j'', st.occ j'' = some u := ⟨j', h⟩
                simp only [hex, ↓reduceDIte]
                exact hm_st _ j' u (Classical.choose_spec hex) h
            · intro i hi
              have hex := (Finset.mem_filter.1 hi).2
              simp only [hex, ↓reduceDIte, Classical.choose_spec hex]
            · intro j' hj'
              have hs := (Finset.mem_filter.1 hj').2
              cases h : st.occ j' with
              | none => simp [h] at hs
              | some u => rfl
          have hp_not_ass : p.1 ∉ assigned := fun h ↦ by
            obtain ⟨j', hj'⟩ := (Finset.mem_filter.1 h).2
            exact hfree j' hj'
          have hsub_S2 : insert p.1 assigned ⊆ S₂ :=
            Finset.insert_subset hp_good.1 (Finset.filter_subset _ _)
          have hsum_le : inst.size p.1 + ∑ i ∈ assigned, inst.size i ≤ ∑ i ∈ S₂, inst.size i := by
            rw [← Finset.sum_insert hp_not_ass]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_S2 fun u _ _ ↦ (hsize u).le
          linarith
        split_ifs with hcond
        · dsimp only
          refine ⟨fun j hj i hi ↦ ?_, fun _ ↦ ⟨fun j' i' hi' ↦ ?_, fun i hi j hj hnone hfree ↦ ?_⟩⟩
          · by_cases hjp : j = p.2
            · subst hjp; simp only [Function.update_self, Option.some.injEq] at hi
              exact hi ▸ hp_good.1
            · rw [Function.update_of_ne hjp] at hi; exact hI1 j hj i hi
          · by_cases hjp : j' = p.2
            · subst hjp; simp only [Function.update_self, Option.some.injEq] at hi'
              exact hi' ▸ hp_good
            · rw [Function.update_of_ne hjp] at hi'; exact honly j' i' hi'
          · have hjp : j ≠ p.2 := fun h ↦ by
              rw [h, Function.update_self] at hnone; cases hnone
            have hip : i ≠ p.1 := fun h ↦ hfree p.2 (by rw [Function.update_self, h])
            have hnone_old : st.occ j = none := by rwa [Function.update_of_ne hjp] at hnone
            have hfree_old : ∀ j', st.occ j' ≠ some i := fun j' hj' ↦ by
              by_cases h' : j' = p.2
              · rw [h', hcond.1] at hj'; cases hj'
              · exact hfree j' (by rw [Function.update_of_ne h']; exact hj')
            refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun h ↦ hip (congrArg Prod.fst h),
              hrem_S2 i hi j hj hnone_old hfree_old⟩, hip, hjp⟩
        · dsimp only
          have hp_unavail : st.occ p.2 ≠ none ∨ ∃ j', st.occ j' = some p.1 := by
            by_contra hboth; push Not at hboth
            exact hcond ⟨hboth.1, hboth.2, hp_fit_if hboth.2⟩
          refine ⟨hI1, fun _ ↦ ⟨honly, fun i hi j hj hnone hfree ↦ ?_⟩⟩
          refine Finset.mem_erase.2 ⟨fun heq ↦ ?_, hrem_S2 i hi j hj hnone hfree⟩
          rcases hp_unavail with hne_occ | ⟨j', hj'⟩
          · have hjeq : j = p.2 := congrArg Prod.snd heq
            rw [← hjeq] at hne_occ; exact hne_occ hnone
          · have hieq : i = p.1 := congrArg Prod.fst heq
            rw [← hieq] at hj'; exact hfree j' hj'
  intro j hj
  obtain ⟨hI1, hI2⟩ := hinv (n * k)
  cases hocc : greedyByDensity inst j with
  | some i => exact ⟨i, hI1 j hj i hocc, rfl⟩
  | none =>
    exfalso
    obtain ⟨honly, hrem_S2⟩ := hI2 ⟨j, hj, hocc⟩
    obtain ⟨i₁, hi₁_S2, hfree⟩ := hfree_of_empty (greedyByDensity inst) j hj hocc honly
    have hmem := hrem_S2 i₁ hi₁_S2 j hj hocc hfree
    rw [greedyTrace_remaining_empty _ _ _ inst hcap] at hmem
    exact Finset.notMem_empty _ hmem

/-- **Proposition 4 (`prp:bad_instance`, `main.tex:687-705`, paper's `k = 2ℓ` family)**: for every
`ℓ ≥ 2`, the paper's `k = 2ℓ` position-auction instance (`n = 2ℓ + 1`, `W = ℓ`) satisfies
`StrictPositionAuction`, has strictly positive bids, and yields approximation ratio
`welfare M_opt / welfare (maxGreedy inst) = (3ℓ + 1) / (4(1 + ε))`
(with `ε = 1 / (10 ℓ²)`). -/
theorem prop_max_greedy_lower_paper (l : ℕ) (hl : 2 ≤ l) :
    ∃ (P : PositionAuction (2 * l + 1) (2 * l)) (b : Fin (2 * l + 1) → ℝ)
      (M : Allocation (2 * l + 1) (2 * l)),
      StrictPositionAuction P ∧ (∀ i, 0 < b i) ∧
      IsFeasible (P.toMatchingInstance b) M ∧
      ((3 * (l : ℝ) + 1) / (4 * (1 + 1 / (10 * (l : ℝ) ^ 2)))) *
          welfare (P.toMatchingInstance b) (maxGreedy (P.toMatchingInstance b)) ≤
        welfare (P.toMatchingInstance b) M := by
  classical
  set ε : ℝ := 1 / (10 * (l : ℝ) ^ 2)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 40 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let P : PositionAuction (2 * l + 1) (2 * l) :=
    { ctr := fun j ↦
        if j.val < l then (2 * l - j.val : ℝ) else ε * (2 * l - j.val : ℝ)
      size := fun i ↦ if i.val = 0 then (l : ℝ) else if i.val ≤ l then 1 else ε
      cap := (l : ℝ) }
  let b : Fin (2 * l + 1) → ℝ :=
    fun i ↦ if i.val = 0 then 1 + ε else if i.val ≤ l then 1 else 2 * ε
  let inst := P.toMatchingInstance b
  have hP : StrictPositionAuction P := by
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, hl_pos, fun i ↦ ?_⟩
    · intro j₁ j₂ hlt
      have hltR : (j₁.val : ℝ) < (j₂.val : ℝ) := by exact_mod_cast hlt
      have hj₂_lt : (j₂.val : ℝ) < 2 * (l : ℝ) := by exact_mod_cast j₂.isLt
      dsimp only [P]
      split_ifs with h2 h1 h1
      · linarith
      · exfalso; exact absurd (Nat.lt_trans (Fin.lt_def.1 hlt) h2) h1
      · have hj₂_ge : (l : ℝ) ≤ (j₂.val : ℝ) := Nat.cast_le.2 (Nat.le_of_not_lt h2)
        have h_rhs : ε * (2 * (l : ℝ) - (j₂.val : ℝ)) ≤ 1 / (10 * (l : ℝ)) := by
          have h1' : 2 * (l : ℝ) - (j₂.val : ℝ) ≤ (l : ℝ) := by linarith
          have h2' : ε * (l : ℝ) = 1 / (10 * (l : ℝ)) := by dsimp [ε]; field_simp
          nlinarith
        have h_lhs : (l : ℝ) < 2 * (l : ℝ) - (j₁.val : ℝ) := by
          have : (j₁.val : ℝ) < (l : ℝ) := Nat.cast_lt.2 h1
          linarith
        have hsmall : (1 : ℝ) / (10 * (l : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      · exact mul_lt_mul_of_pos_left (by linarith) hε_pos
    · have hj_lt : (j.val : ℝ) < 2 * (l : ℝ) := by exact_mod_cast j.isLt
      dsimp only [P]; split_ifs <;> nlinarith
    · dsimp only [P]; split_ifs <;> linarith
    · dsimp only [P]; split_ifs <;> linarith
  have hb : ∀ i, 0 < b i := fun i ↦ by dsimp only [b]; split_ifs <;> linarith
  let i₀ : Fin (2 * l + 1) := ⟨0, by omega⟩
  let j₀ : Fin (2 * l) := ⟨0, by omega⟩
  have hl0 : 0 < l := by omega
  have hgv : greedyByValue inst = singleAllocation i₀ j₀ := by
    refine greedyByValue_eq_single_of_unique_full inst hP.size_pos (p₀ := (i₀, j₀))
      (by simp [inst, P, i₀]) fun q hne ↦ ?_
    rcases q with ⟨i, j⟩
    have hval00 : inst.val i₀ j₀ = (1 + ε) * (2 * (l : ℝ)) := by
      simp [inst, P, b, i₀, j₀, hl0]
    rw [hval00]
    have hctr_le : P.ctr j ≤ 2 * (l : ℝ) := by
      have hj_lt : (j.val : ℝ) < 2 * (l : ℝ) := by exact_mod_cast j.isLt
      dsimp only [P]; split_ifs <;> nlinarith
    by_cases hi0 : i = i₀
    · subst hi0
      have hjne : j ≠ j₀ := fun h ↦ hne (Prod.ext rfl h)
      have hj_pos : j₀ < j :=
        lt_of_le_of_ne (show j₀ ≤ j from Nat.zero_le j.val) hjne.symm
      have hctr_lt : P.ctr j < P.ctr j₀ := hP.ctr_strictAnti hj_pos
      have hctr0 : P.ctr j₀ = 2 * (l : ℝ) := by simp [P, j₀, hl0]
      change b i₀ * P.ctr j < _
      have hb0 : b i₀ = 1 + ε := by simp [b, i₀]
      rw [hb0]; nlinarith
    · have hb_le : b i ≤ 1 := by
        have hiv : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        dsimp only [b]; simp only [hiv, ↓reduceIte]; split_ifs <;> linarith
      change b i * P.ctr j < _
      nlinarith [hP.ctr_pos j]
  have hgv_w : welfare inst (greedyByValue inst) = (1 + ε) * (2 * (l : ℝ)) := by
    rw [hgv, welfare_single]
    simp [inst, P, b, i₀, j₀, hl0]
  let S₂ : Finset (Fin (2 * l + 1)) := Finset.univ.filter fun i ↦ l < i.val
  have hS₂_card : S₂.card = l := by
    refine Finset.card_bij (fun i hi ↦ (⟨i.val - (l + 1), by
      have := i.isLt; have := (Finset.mem_filter.1 hi).2; omega⟩ : Fin l))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
    · intro a ha b' hb' h
      have ha' := (Finset.mem_filter.1 ha).2
      have hb'' := (Finset.mem_filter.1 hb').2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
    · intro r _
      have hr := r.isLt
      exact ⟨⟨l + 1 + r.val, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  have hgd_pref : ∀ j : Fin (2 * l), j.val < l → ∃ i ∈ S₂, greedyByDensity inst j = some i := by
    refine greedyByDensity_prefix_mem inst hP.cap_pos.le hP.size_pos l (by omega)
      S₂ hS₂_card (2 * (l : ℝ) + 2) ?_ ?_ ?_
    · intro i hi j hjl
      have hi_gt : l < i.val := (Finset.mem_filter.1 hi).2
      have hi0 : i.val ≠ 0 := by omega
      have hile : ¬ i.val ≤ l := by omega
      have hj_le : (j.val : ℝ) ≤ (l : ℝ) - 1 := by
        have : ((j.val + 1 : ℕ) : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 hjl
        push_cast at this; linarith
      rw [MatchingInstance.density_eq]
      simp only [inst, PositionAuction.toMatchingInstance_val,
        PositionAuction.toMatchingInstance_size, P, b, hi0, hile, hjl, ↓reduceIte]
      have heq : 2 * ε * (2 * (l : ℝ) - (j.val : ℝ)) / ε = 2 * (2 * (l : ℝ) - (j.val : ℝ)) := by
        field_simp
      rw [heq]; linarith
    · intro i j hnot
      rw [MatchingInstance.density_eq]
      simp only [inst, PositionAuction.toMatchingInstance_val,
        PositionAuction.toMatchingInstance_size, P, b]
      by_cases hjl : j.val < l
      · have hi_le : i.val ≤ l := by
          by_contra hgt; exact hnot ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, hjl⟩
        by_cases hi0 : i.val = 0
        · simp only [hi0, hjl, ↓reduceIte]
          have hle : (1 + ε) * (2 * (l : ℝ) - (j.val : ℝ)) / (l : ℝ) ≤ 2 * (1 + ε) := by
            rw [div_le_iff₀ hl_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
          linarith
        · simp only [hi0, hi_le, hjl, ↓reduceIte, one_mul, div_one]
          linarith [Nat.cast_nonneg (α := ℝ) j.val]
      · have hj_ge : (l : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.2 (Nat.le_of_not_lt hjl)
        have hj_lt : (j.val : ℝ) < 2 * (l : ℝ) := by exact_mod_cast j.isLt
        have hsmall : ε * (2 * (l : ℝ) - (j.val : ℝ)) ≤ 1 / (10 * (l : ℝ)) := by
          have h2' : ε * (l : ℝ) = 1 / (10 * (l : ℝ)) := by dsimp [ε]; field_simp
          nlinarith
        have hlt1 : (1 : ℝ) / (10 * (l : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        by_cases hi0 : i.val = 0
        · simp only [hi0, hjl, ↓reduceIte]
          rw [div_lt_iff₀ hl_pos]; nlinarith
        · by_cases hi_le : i.val ≤ l
          · simp only [hi0, hi_le, hjl, ↓reduceIte, one_mul, div_one]; linarith
          · simp only [hi0, hi_le, hjl, ↓reduceIte]
            have heq : 2 * ε * (ε * (2 * (l : ℝ) - (j.val : ℝ))) / ε =
                2 * ε * (2 * (l : ℝ) - (j.val : ℝ)) := by field_simp
            rw [heq]; linarith
    · have hterm : ∀ i ∈ S₂, inst.size i = ε := fun i hi ↦ by
        have hi_gt : l < i.val := (Finset.mem_filter.1 hi).2
        have hi0 : i.val ≠ 0 := by omega
        have hile : ¬ i.val ≤ l := by omega
        simp only [inst, PositionAuction.toMatchingInstance_size, P, hi0, hile, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS₂_card, nsmul_eq_mul]
      have hprod : (l : ℝ) * ε = 1 / (10 * (l : ℝ)) := by dsimp [ε]; field_simp
      rw [hprod]
      have h1 : (1 : ℝ) / (10 * (l : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      simp only [inst, PositionAuction.toMatchingInstance_cap, P]; linarith
  have hgd_w : welfare inst (greedyByDensity inst) ≤ (1 + ε) * (2 * (l : ℝ)) := by
    rw [welfare_eq_sum]
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 4 * ε * (l : ℝ)) fun j _ ↦ ?_) ?_
    · by_cases hjl : j.val < l
      · obtain ⟨i, hi_S2, hocc⟩ := hgd_pref j hjl
        rw [hocc]
        have hi_gt : l < i.val := (Finset.mem_filter.1 hi_S2).2
        have hi0 : i.val ≠ 0 := by omega
        have hile : ¬ i.val ≤ l := by omega
        have hbi : b i = 2 * ε := by dsimp only [b]; simp only [hi0, hile, ↓reduceIte]
        have hctr : P.ctr j ≤ 2 * (l : ℝ) := by
          dsimp only [P]; simp only [hjl, ↓reduceIte]; linarith [Nat.cast_nonneg (α := ℝ) j.val]
        change b i * P.ctr j ≤ _
        rw [hbi]; nlinarith
      · cases hocc : greedyByDensity inst j with
        | none => positivity
        | some i =>
          have hbi : b i ≤ 2 := by dsimp only [b]; split_ifs <;> linarith
          have hj_ge : (l : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.2 (Nat.le_of_not_lt hjl)
          have hctr : P.ctr j ≤ ε * (l : ℝ) := by
            dsimp only [P]; simp only [hjl, ↓reduceIte]; nlinarith
          change b i * P.ctr j ≤ _
          nlinarith [hb i, hP.ctr_pos j]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hprod : ((2 * l : ℕ) : ℝ) * (4 * ε * (l : ℝ)) = 4 / 5 := by
        push_cast; dsimp only [ε]; field_simp; ring
      rw [hprod]; nlinarith
  let M : Allocation (2 * l + 1) (2 * l) := fun j ↦
    if h : j.val < l then some ⟨j.val + 1, by omega⟩ else none
  have hM_match : IsMatching M := by
    intro j₁ j₂ i h₁ h₂
    dsimp only [M] at h₁ h₂
    split_ifs at h₁ h₂ with c₁ c₂
    · have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp at this; exact Fin.ext (by omega)
  have hM_cap : usedCapacity inst M ≤ inst.cap := by
    rw [usedCapacity_eq_sum]
    refine le_of_eq_of_le
      (Finset.sum_congr (g := fun j : Fin (2 * l) ↦ if j.val < l then (1 : ℝ) else 0) rfl
        fun j _ ↦ ?_) ?_
    · dsimp only [M]
      split_ifs with hj
      · have h1 : ¬ (j.val + 1 = 0) := by omega
        have h2 : j.val + 1 ≤ l := by omega
        simp only [inst, PositionAuction.toMatchingInstance_size, P, h1, h2, ↓reduceIte]
      · rfl
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_pref :
          ((Finset.univ : Finset (Fin (2 * l))).filter fun j ↦ j.val < l).card = l := by
        refine Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.1 hj).2⟩ : Fin l))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
        · intro a _ b' _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro r _
          exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
      rw [hcard_pref]; exact le_rfl
  have hM_val : welfare inst M = (l : ℝ) * (3 * (l : ℝ) + 1) / 2 := by
    rw [welfare_eq_sum]
    trans (∑ j : Fin (2 * l), (if j.val < l then (2 * (l : ℝ) - (j.val : ℝ)) else 0))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [M]
      split_ifs with hj
      · have h1 : ¬ (j.val + 1 = 0) := by omega
        have h2 : j.val + 1 ≤ l := by omega
        simp only [inst, PositionAuction.toMatchingInstance_val, P, b, h1, h2, hj, ↓reduceIte,
          one_mul]
      · rfl
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hsum_eq2 : ∑ j ∈ (Finset.univ : Finset (Fin (2 * l))).filter (fun j ↦ j.val < l),
          (2 * (l : ℝ) - (j.val : ℝ)) = ∑ r : Fin l, (2 * (l : ℝ) - (r.val : ℝ)) := by
        refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.1 hj).2⟩ : Fin l))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
        · intro a _ b' _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro r _
          exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
      rw [hsum_eq2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hsum_fin : 2 * ∑ r : Fin l, (r.val : ℝ) = (l : ℝ) * ((l : ℝ) - 1) := by
        have hnat : 2 * ∑ x ∈ Finset.range l, x = l * (l - 1) := by
          clear * -
          induction l with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            cases m with
            | zero => simp
            | succ m' => simp [Nat.mul_succ, Nat.succ_mul]; ring
        have hcast : (2 : ℝ) * ∑ r : Fin l, (r.val : ℝ) =
            ((2 * ∑ x ∈ Finset.range l, x : ℕ) : ℝ) := by
          rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ (x : ℝ)) l]
          push_cast; rfl
        rw [hcast, hnat]
        cases l with
        | zero => simp
        | succ m => push_cast; ring
      linarith
  refine ⟨P, b, M, hP, hb, ⟨hM_match, hM_cap⟩, ?_⟩
  rw [welfare_maxGreedy, max_eq_right (by linarith), hgv_w, hM_val]
  have hden : 0 < 1 + ε := by linarith
  have heq : (3 * (l : ℝ) + 1) / (4 * (1 + ε)) * ((1 + ε) * (2 * (l : ℝ))) =
      (l : ℝ) * (3 * (l : ℝ) + 1) / 2 := by
    field_simp; ring
  rw [heq]

/-- **Proposition 4 (`prp:bad_instance`, `main.tex:679-681`, sharp tightness up to `1 + o(1)`)**:
for every `k ≥ 2` and every `η > 0`, there is a strictly positive `k`-position auction with
positive bids where `max(G(r_d), G(r_v))` achieves welfare strictly less than `OPT / (k - η)`
(tight up to `1 + o(1)`, well within the factor of 2 stated in Proposition 4). -/
theorem prop_max_greedy_lower_sharp (k : ℕ) (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ (P : PositionAuction (2 * k + 1) k) (b : Fin (2 * k + 1) → ℝ)
      (M : Allocation (2 * k + 1) k),
      StrictPositionAuction P ∧ (∀ i, 0 < b i) ∧
      IsFeasible (P.toMatchingInstance b) M ∧
      ((k : ℝ) - η) * welfare (P.toMatchingInstance b) (maxGreedy (P.toMatchingInstance b)) <
        welfare (P.toMatchingInstance b) M := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set ε : ℝ := min (1 / (4 * (k : ℝ))) (η / (4 * (k : ℝ)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_k : ε ≤ 1 / (4 * (k : ℝ)) := min_le_left _ _
  have hε_η : ε ≤ η / (4 * (k : ℝ)) := min_le_right _ _
  have hε_mul_k : ε * (k : ℝ) ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))).1 hε_k; linarith
  have hε_mul_k_η : ε * (k : ℝ) ≤ η / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))).1 hε_η; linarith
  have hε_le1 : ε ≤ 1 := by nlinarith
  set δ : ℝ := ε / (2 * (k : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_k : δ * (k : ℝ) = ε / 2 := by dsimp [δ]; field_simp
  have hδ_k2 : δ * (k : ℝ) ^ 2 ≤ η / 8 := by
    have : δ * (k : ℝ) ^ 2 = (ε * (k : ℝ)) / 2 := by dsimp [δ]; field_simp
    linarith
  let P : PositionAuction (2 * k + 1) k :=
    { ctr := fun j ↦ 1 - (j.val : ℝ) * δ
      size := fun i ↦ if i.val = 0 then (k : ℝ) else if i.val ≤ k then 1 else ε
      cap := (k : ℝ) }
  let b : Fin (2 * k + 1) → ℝ :=
    fun i ↦ if i.val = 0 then 1 + ε else if i.val ≤ k then 1 else 2 * ε
  let inst := P.toMatchingInstance b
  have hP : StrictPositionAuction P := by
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, hk_pos, fun i ↦ ?_⟩
    · intro j₁ j₂ hlt
      have : (j₁.val : ℝ) < (j₂.val : ℝ) := by exact_mod_cast hlt
      dsimp only [P]; nlinarith
    · have hj : (j.val : ℝ) < (k : ℝ) := by exact_mod_cast j.isLt
      dsimp only [P]; nlinarith
    · dsimp only [P]; split_ifs <;> linarith
    · dsimp only [P]; split_ifs <;> linarith
  have hb : ∀ i, 0 < b i := fun i ↦ by dsimp only [b]; split_ifs <;> linarith
  let i₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  have hgv : greedyByValue inst = singleAllocation i₀ j₀ := by
    refine greedyByValue_eq_single_of_unique_full inst hP.size_pos (p₀ := (i₀, j₀))
      (by simp [inst, P, i₀]) fun q hne ↦ ?_
    rcases q with ⟨i, j⟩
    have hval00 : inst.val i₀ j₀ = 1 + ε := by
      simp [inst, P, b, i₀, j₀]
    rw [hval00]
    have hctr_le : P.ctr j ≤ 1 := by
      dsimp only [P]; nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
    by_cases hi0 : i = i₀
    · subst hi0
      have hjne : j ≠ j₀ := fun h ↦ hne (Prod.ext rfl h)
      have hj_pos : j₀ < j :=
        lt_of_le_of_ne (show j₀ ≤ j from Nat.zero_le j.val) hjne.symm
      have hctr_lt : P.ctr j < P.ctr j₀ := hP.ctr_strictAnti hj_pos
      have hctr0 : P.ctr j₀ = 1 := by simp [P, j₀]
      change b i₀ * P.ctr j < _
      have hb0 : b i₀ = 1 + ε := by simp [b, i₀]
      rw [hb0]; nlinarith
    · have hb_le : b i ≤ 1 := by
        have hiv : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        dsimp only [b]; simp only [hiv, ↓reduceIte]; split_ifs <;> nlinarith
      change b i * P.ctr j < _
      nlinarith [hP.ctr_pos j]
  have hgv_w : welfare inst (greedyByValue inst) = 1 + ε := by
    rw [hgv, welfare_single]
    simp [inst, P, b, i₀, j₀]
  let S₂ : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i ↦ k < i.val
  have hS₂_card : S₂.card = k := by
    refine Finset.card_bij (fun i hi ↦ (⟨i.val - (k + 1), by
      have := i.isLt; have := (Finset.mem_filter.1 hi).2; omega⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
    · intro a ha b' hb' h
      have ha' := (Finset.mem_filter.1 ha).2
      have hb'' := (Finset.mem_filter.1 hb').2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
    · intro r _
      have hr := r.isLt
      exact ⟨⟨k + 1 + r.val, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  have hgd_pref : ∀ j : Fin k, j.val < k → ∃ i ∈ S₂, greedyByDensity inst j = some i := by
    refine greedyByDensity_prefix_mem inst hP.cap_pos.le hP.size_pos k le_rfl
      S₂ hS₂_card (3 / 2 : ℝ) ?_ ?_ ?_
    · intro i hi j _
      have hi_gt : k < i.val := (Finset.mem_filter.1 hi).2
      have hi0 : i.val ≠ 0 := by omega
      have hile : ¬ i.val ≤ k := by omega
      have hj : (j.val : ℝ) < (k : ℝ) := by exact_mod_cast j.isLt
      rw [MatchingInstance.density_eq]
      simp only [inst, PositionAuction.toMatchingInstance_val,
        PositionAuction.toMatchingInstance_size, P, b, hi0, hile, ↓reduceIte]
      have heq : 2 * ε * (1 - (j.val : ℝ) * δ) / ε = 2 * (1 - (j.val : ℝ) * δ) := by field_simp
      rw [heq]; nlinarith
    · intro i j hnot
      have hi_le : i.val ≤ k := by
        by_contra hgt; exact hnot ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, j.isLt⟩
      have hctr_le : P.ctr j ≤ 1 := by
        dsimp only [P]; nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
      rw [MatchingInstance.density_eq]
      simp only [inst, PositionAuction.toMatchingInstance_val,
        PositionAuction.toMatchingInstance_size, P, b]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]; rw [div_lt_iff₀ hk_pos]; nlinarith
      · simp only [hi0, hi_le, ↓reduceIte, one_mul, div_one]; nlinarith
    · have hterm : ∀ i ∈ S₂, inst.size i = ε := fun i hi ↦ by
        have hi_gt : k < i.val := (Finset.mem_filter.1 hi).2
        have hi0 : i.val ≠ 0 := by omega
        have hile : ¬ i.val ≤ k := by omega
        simp only [inst, PositionAuction.toMatchingInstance_size, P, hi0, hile, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS₂_card, nsmul_eq_mul]
      simp only [inst, PositionAuction.toMatchingInstance_cap, P]; linarith
  have hgd_w : welfare inst (greedyByDensity inst) ≤ 1 + ε := by
    rw [welfare_eq_sum]
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 2 * ε) fun j _ ↦ ?_) ?_
    · obtain ⟨i, hi_S2, hocc⟩ := hgd_pref j j.isLt
      rw [hocc]
      have hi_gt : k < i.val := (Finset.mem_filter.1 hi_S2).2
      have hi0 : i.val ≠ 0 := by omega
      have hile : ¬ i.val ≤ k := by omega
      have hbi : b i = 2 * ε := by dsimp only [b]; simp only [hi0, hile, ↓reduceIte]
      have hctr : P.ctr j ≤ 1 := by
        dsimp only [P]; nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
      change b i * P.ctr j ≤ _
      rw [hbi]; nlinarith
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  let M : Allocation (2 * k + 1) k := fun j ↦ some ⟨j.val + 1, by omega⟩
  have hM_match : IsMatching M := by
    intro j₁ j₂ i h₁ h₂
    have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
    dsimp at this; exact Fin.ext (by omega)
  have hM_cap : usedCapacity inst M ≤ inst.cap := by
    rw [usedCapacity_eq_sum]
    refine le_of_eq_of_le (Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun j _ ↦ ?_) ?_
    · change (match M j with | none => (0 : ℝ) | some i => inst.size i) = (1 : ℝ)
      have h1 : ¬ (j.val + 1 = 0) := by omega
      have h2 : j.val + 1 ≤ k := by omega
      simp only [M, inst, PositionAuction.toMatchingInstance_size, P, h1, h2, ↓reduceIte]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact le_rfl
  have hM_lb : (k : ℝ) - δ * (k : ℝ) ^ 2 ≤ welfare inst M := by
    rw [welfare_eq_sum]
    have hconst : (k : ℝ) - δ * (k : ℝ) ^ 2 = ∑ _j : Fin k, (1 - (k : ℝ) * δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hconst]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : ¬ (j.val + 1 = 0) := by omega
    have h2 : j.val + 1 ≤ k := by omega
    have hj : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast j.isLt.le
    simp only [M, inst, PositionAuction.toMatchingInstance_val, P, b, h1, h2, ↓reduceIte, one_mul]
    nlinarith
  refine ⟨P, b, M, hP, hb, ⟨hM_match, hM_cap⟩, ?_⟩
  rw [welfare_maxGreedy, max_eq_right (by linarith), hgv_w]
  nlinarith

/-! ### Appendix B: Proposition 5 (`prop:stop`, `main.tex:754-763`) -/

/-- Exact 4-agent, 2-position auction from Appendix B (`main.tex:758`, `W = 10`, `a = [1, 0.45]`).
-/
@[expose] noncomputable def prop5Auction : PositionAuction 4 2 where
  ctr := ![1, 45 / 100]
  size := ![2, 3, 4, 6]
  cap := 10

/-- Base strictly positive bid profile for Appendix B (`main.tex:758`). -/
@[expose] def prop5Bids₁ : Fin 4 → ℝ := ![12, 15, 16, 18]

/-- Deviated bid profile for Appendix B where agent 0 raises her bid from `12` to `14`. -/
@[expose] def prop5Bids₂ : Fin 4 → ℝ := Function.update prop5Bids₁ 0 14

private def prop5Rat (b : Fin 4 → ℚ) : RatMatchingInstance 4 2 where
  val := fun i j ↦ b i * (![1, 45 / 100] : Fin 2 → ℚ) j
  size := ![2, 3, 4, 6]
  cap := 10

private def prop5RatBids₁ : Fin 4 → ℚ := ![12, 15, 16, 18]
private def prop5RatBids₂ : Fin 4 → ℚ := ![14, 15, 16, 18]

private theorem prop5Rat_size_pos (b : Fin 4 → ℚ) : ∀ i, 0 < (prop5Rat b).size i := fun i ↦ by
  fin_cases i <;> norm_num [prop5Rat]

private theorem prop5Rat₁_toReal :
    (prop5Rat prop5RatBids₁).toReal = prop5Auction.toMatchingInstance prop5Bids₁ := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [prop5Rat, prop5RatBids₁, prop5Auction, prop5Bids₁]
  · fin_cases i <;> simp [prop5Rat, prop5Auction]
  · simp [prop5Rat, prop5Auction]

private theorem prop5Rat₂_toReal :
    (prop5Rat prop5RatBids₂).toReal = prop5Auction.toMatchingInstance prop5Bids₂ := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [prop5Rat, prop5RatBids₂, prop5Auction, prop5Bids₂, prop5Bids₁]
  · fin_cases i <;> simp [prop5Rat, prop5Auction]
  · simp [prop5Rat, prop5Auction]

/-- **Proposition 5 (`prop:stop`, `main.tex:754-763`)**: without the capacity stopping rule of
Mechanism 3 (`augmGreedyFixNoStop`, skipping non-fitting pairs instead of halting), the allocation
rule is NOT monotone on the strictly positive 4-agent, 2-position auction `prop5Auction`
(`occ₁ = [some 3, some 0]` vs. `occ₂ = [some 2, some 1]`). -/
theorem prop_no_stop_not_monotone :
    StrictPositionAuction prop5Auction ∧ (∀ i, 0 < prop5Bids₁ i) ∧
    augmGreedyFixNoStop (prop5Auction.toMatchingInstance prop5Bids₁) = ![some 3, some 0] ∧
    augmGreedyFixNoStop (prop5Auction.toMatchingInstance prop5Bids₂) = ![some 2, some 1] ∧
    ¬ IsMonotoneRule (prop5Auction.toSingleParamRule
        (fun b ↦ augmGreedyFixNoStop (prop5Auction.toMatchingInstance b))) := by
  have hstrict : StrictPositionAuction prop5Auction := by
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, by norm_num [prop5Auction], fun i ↦ ?_⟩
    · intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [prop5Auction]; norm_num
    · fin_cases j <;> norm_num [prop5Auction]
    · fin_cases i <;> norm_num [prop5Auction]
    · fin_cases i <;> norm_num [prop5Auction]
  have hb : ∀ i, 0 < prop5Bids₁ i := fun i ↦ by fin_cases i <;> norm_num [prop5Bids₁]
  have h1 : augmGreedyFixNoStop (prop5Auction.toMatchingInstance prop5Bids₁) =
      ![some 3, some 0] := by
    rw [augmGreedyFixNoStop_eq, ← prop5Rat₁_toReal,
      augmGreedyAlloc_eq_ratFinal_occ .mech3NoStop _ (prop5Rat_size_pos _)]
    funext j; fin_cases j <;> decide +kernel
  have h2 : augmGreedyFixNoStop (prop5Auction.toMatchingInstance prop5Bids₂) =
      ![some 2, some 1] := by
    rw [augmGreedyFixNoStop_eq, ← prop5Rat₂_toReal,
      augmGreedyAlloc_eq_ratFinal_occ .mech3NoStop _ (prop5Rat_size_pos _)]
    funext j; fin_cases j <;> decide +kernel
  refine ⟨hstrict, hb, h1, h2, fun hmon ↦ ?_⟩
  have hb_nn : 0 ≤ prop5Bids₁ := fun i ↦ (hb i).le
  have hle := hmon 0 prop5Bids₁ hb_nn (hb_nn 0) (by norm_num : (0 : ℝ) ≤ 14)
    (by simp [prop5Bids₁]; norm_num)
  dsimp only at hle
  rw [Function.update_eq_self] at hle
  have he1 : prop5Auction.toSingleParamRule
      (fun b ↦ augmGreedyFixNoStop (prop5Auction.toMatchingInstance b)) prop5Bids₁ 0 =
      45 / 100 := by
    change prop5Auction.effectiveAlloc
      (augmGreedyFixNoStop (prop5Auction.toMatchingInstance prop5Bids₁)) 0 = 45 / 100
    rw [h1, PositionAuction.effectiveAlloc_eq_sum, Fin.sum_univ_two]
    simp [prop5Auction]
  have he2 : prop5Auction.toSingleParamRule
      (fun b ↦ augmGreedyFixNoStop (prop5Auction.toMatchingInstance b))
      (Function.update prop5Bids₁ 0 14) 0 = 0 := by
    change prop5Auction.effectiveAlloc
      (augmGreedyFixNoStop (prop5Auction.toMatchingInstance prop5Bids₂)) 0 = 0
    rw [h2, PositionAuction.effectiveAlloc_eq_sum, Fin.sum_univ_two]
    simp
  rw [he1, he2] at hle
  norm_num at hle

end Papers.arxiv_2605_12040
