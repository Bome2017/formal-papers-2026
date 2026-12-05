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
# Counterexamples for Literal Mechanism 1

Explicit parameterized counterexamples (`literalMech1Gadget m`) on strictly positive matching
instances demonstrating that the literal size guard `s_i ≥ s_{i'}` in Mechanism 1
(`alg:augm_greedy`, `main.tex:319`) prevents displaced small agents from replacing larger
low-value blockers, falsifying Lemma 2 (`lem:main_apprx`), Theorem 1 (`thm:main_approx`), and any
constant approximation ratio for Mechanism 2 when coupled with literal Mechanism 1.

## Main results

* `literalMech1Gadget`, `literalMech1Gadget_strict`, `literalMech1Gadget_alloc`,
  `literalMech1Gadget_bounds`: parameterized family of strictly positive matching instances.
* `literal_mech1_refutes_lemma2`: refutes Lemma 2 (`lem:main_apprx`) for literal Mechanism 1.
* `literal_mech1_refutes_theorem1`: refutes the `6`-approximation bound of Theorem 1
  (`thm:main_approx`) for literal Mechanism 1.
* `literal_mech1_unbounded_ratio`: proves Mechanism 2 with literal Mechanism 1 has unbounded
  approximation ratio even on strictly positive instances.
-/

public section

namespace Papers.arxiv_2605_12040

/-! ### Counterexamples for Literal Mechanism 1 (`s_i ≥ s_{i'}`) -/

/-- Parameterized family of strictly positive matching instances (`m : ℕ`, `n = 2*m + 1`,
`k = m + 1`) showing that the literal `s_i ≥ s_{i'}` condition in Mechanism 1 (`main.tex:319`)
prevents displaced small agents from replacing larger low-value blockers. -/
noncomputable def literalMech1Gadget (m : ℕ) : MatchingInstance (2 * m + 1) (m + 1) :=
  let B : ℝ := 100 * (m + 1 : ℝ)
  let base : ℝ := 10 * (m + 1 : ℝ)
  let eps : ℝ := 1 / B ^ (m + 2)
  { val := fun i j ↦
      if i.val ≤ m then
        if j.val = 0 then base + 2 * (i.val : ℝ)
        else if j.val = i.val + 1 then base + 2 * (i.val : ℝ) - 1
        else eps
      else
        if j.val = i.val - m then 1 else eps
    size := fun i ↦
      if i.val ≤ m then B ^ i.val else 2 * B ^ (i.val - (m + 1))
    cap := ∑ i : Fin (2 * m + 1),
      if i.val ≤ m then B ^ i.val else 2 * B ^ (i.val - (m + 1)) }

/-- Every `literalMech1Gadget m` is a strictly positive matching instance (`v_{ij} > 0, s_i > 0,
s_i ≤ W`). -/
theorem literalMech1Gadget_strict (m : ℕ) : StrictMatchingInstance (literalMech1Gadget m) := by
  have hB : (1 : ℝ) < 100 * (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hBpos : (0 : ℝ) < 100 * (m + 1 : ℝ) := by positivity
  have heps : (0 : ℝ) < 1 / (100 * (m + 1 : ℝ)) ^ (m + 2) := by positivity
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp only [literalMech1Gadget]
    split_ifs
    · positivity
    · linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) i.val]
    · exact heps
    · positivity
    · exact heps
  · dsimp only [literalMech1Gadget]
    split_ifs <;> positivity
  · dsimp only [literalMech1Gadget]
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    split_ifs <;> positivity
  · dsimp only [literalMech1Gadget]
    exact Finset.single_le_sum (f := fun u : Fin (2 * m + 1) ↦
      if u.val ≤ m then (100 * (m + 1 : ℝ)) ^ u.val
      else 2 * (100 * (m + 1 : ℝ)) ^ (u.val - (m + 1)))
      (fun u _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)

/-- In `literalMech1Gadget m`, literal Mechanism 1 assigns agent `m` to position `0` and blocker
`m + 1 + r` (value `1`) to each position `r + 1`, yielding total welfare `13 * m + 10` (for
`m ≥ 1` with `base = 10(m+1)`). -/
theorem literalMech1Gadget_alloc (m : ℕ) :
    let inst := literalMech1Gadget m
    (augmGreedyLiteral inst) ⟨0, by omega⟩ = some ⟨m, by omega⟩ ∧
    ∀ r : ℕ, (hr : r < m) →
      (augmGreedyLiteral inst) ⟨r + 1, by omega⟩ = some ⟨m + 1 + r, by omega⟩ := by
  classical
  set inst := literalMech1Gadget m
  set B : ℝ := 100 * (m + 1 : ℝ)
  set base : ℝ := 10 * (m + 1 : ℝ)
  set eps : ℝ := 1 / B ^ (m + 2)
  have hB1 : 100 ≤ B := by dsimp [B]; linarith
  have hBpos : 0 < B := by linarith
  have hbase_pos : 10 ≤ base := by dsimp [base]; linarith
  -- Key invariant: every step in `augmGreedyLiteral` has `remCap ≥ size i` because `cap = ∑ size`!
  have hfit_all : ∀ t (i : Fin (2 * m + 1)),
      (∀ j, (augmGreedyTrace .mech1Literal inst t).occ j ≠ some i) →
      inst.size i ≤ (augmGreedyTrace .mech1Literal inst t).remCap := by
    intro t i hunass
    have hrem := augmGreedyTrace_remCap_add_usedCapacity .mech1Literal inst t
    have hm := (augmGreedyTrace_active_and_matching .mech1Literal inst t).1
    have hused : usedCapacity inst (augmGreedyTrace .mech1Literal inst t).occ + inst.size i ≤
        inst.cap := by
      let S := (Finset.univ.filter (fun u : Fin (2 * m + 1) ↦
        ∃ j, (augmGreedyTrace .mech1Literal inst t).occ j = some u))
      have hi_not : i ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        exact hunass
      have hused_eq : usedCapacity inst (augmGreedyTrace .mech1Literal inst t).occ =
          ∑ u ∈ S, inst.size u := by
        rw [usedCapacity_eq_sum]
        let J := (Finset.univ : Finset (Fin (m + 1))).filter (fun j ↦
          ((augmGreedyTrace .mech1Literal inst t).occ j).isSome)
        rw [← Finset.sum_subset (Finset.subset_univ J)]
        swap
        · intro j _ hj
          cases h : (augmGreedyTrace .mech1Literal inst t).occ j with
          | none => rfl
          | some u =>
            exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [h]⟩) hj
        refine Finset.sum_nbij'
          (fun j ↦ match (augmGreedyTrace .mech1Literal inst t).occ j with
            | none => ⟨0, by omega⟩ | some u => u)
          (fun u ↦ if h : ∃ j, (augmGreedyTrace .mech1Literal inst t).occ j = some u then
            Classical.choose h else ⟨0, by omega⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro j hj
          have hs := (Finset.mem_filter.1 hj).2
          cases h : (augmGreedyTrace .mech1Literal inst t).occ j with
          | none => simp [h] at hs
          | some u =>
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j, h⟩
        · intro u hu
          have hex := (Finset.mem_filter.1 hu).2
          simp only [hex, ↓reduceDIte]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Classical.choose_spec hex]; rfl⟩
        · intro j hj
          have hs := (Finset.mem_filter.1 hj).2
          cases h : (augmGreedyTrace .mech1Literal inst t).occ j with
          | none => simp [h] at hs
          | some u =>
            have hex : ∃ j', (augmGreedyTrace .mech1Literal inst t).occ j' = some u := ⟨j, h⟩
            simp only [hex, ↓reduceDIte]
            exact hm _ j u (Classical.choose_spec hex) h
        · intro u hu
          have hex := (Finset.mem_filter.1 hu).2
          simp only [hex, ↓reduceDIte, Classical.choose_spec hex]
        · intro j hj
          have hs := (Finset.mem_filter.1 hj).2
          cases h : (augmGreedyTrace .mech1Literal inst t).occ j with
          | none => simp [h] at hs
          | some u => rfl
      rw [hused_eq, add_comm, ← Finset.sum_insert hi_not]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦
        ((literalMech1Gadget_strict m).size_pos u).le
    linarith
  -- Therefore, `augmGreedyLiteral` NEVER halts by capacity (`active` becomes empty at termination)!
  have hactive_empty : (augmGreedyFinal .mech1Literal inst).active = ∅ := by
    have hfin_h := augmGreedyFinal_halted .mech1Literal inst
    -- Prove by induction on `t` that `halted = true → active = ∅`.
    suffices ∀ t, (augmGreedyTrace .mech1Literal inst t).halted = true →
        (augmGreedyTrace .mech1Literal inst t).active = ∅ from
      this ((2 * m + 1) * (m + 1) + 1) hfin_h
    intro t
    induction t with
    | zero => intro h; simp [augmGreedyTrace_zero] at h
    | succ t ih =>
      intro h
      rw [augmGreedyTrace_succ] at h ⊢
      set st := augmGreedyTrace .mech1Literal inst t
      have hact := (augmGreedyTrace_active_and_matching .mech1Literal inst t).2.1
      cases hhalt : st.halted with
      | true =>
        rw [augmGreedyStep_of_halted .mech1Literal inst hhalt]; exact ih hhalt
      | false =>
        by_cases hne : st.active.Nonempty
        · set p := minPair inst st.active hne
          have hp : minPair inst st.active hne = p := rfl
          have hpun : ∀ j, st.occ j ≠ some p.1 := (hact p).1 (minPair_mem inst st.active hne) |>.2
          have hpfit : inst.size p.1 ≤ st.remCap := hfit_all t p.1 hpun
          cases hj : st.occ p.2 with
          | none =>
            rw [augmGreedyStep_none_fit .mech1Literal inst hhalt hne hp hj hpfit] at h
            exact absurd h Bool.false_ne_true
          | some ip =>
            have hocc_fit : AugmGreedyMode.mech1Literal.fitsOccupied st.remCap
                (inst.size p.1) (inst.size ip) := by
              rw [AugmGreedyMode.fitsOccupied_mech1Literal]
              linarith [(literalMech1Gadget_strict m).size_pos ip]
            by_cases hrep : AugmGreedyMode.mech1Literal.replaces inst p.1 ip p.2
            · rw [augmGreedyStep_some_replace .mech1Literal inst hhalt hne hp hj hocc_fit hrep] at h
              exact absurd h Bool.false_ne_true
            · rw [augmGreedyStep_some_reject .mech1Literal inst hhalt hne hp hj hocc_fit hrep] at h
              exact absurd (hhalt.symm.trans h) Bool.false_ne_true
        · rw [augmGreedyStep_of_empty .mech1Literal inst hhalt hne]
          exact Finset.not_nonempty_iff_eq_empty.1 hne
  -- Now prove the exact occupancy invariants by induction on `t`!
  -- Crucial facts about `inst`:
  -- 1. Value monotonicity at every position: once occupied, value never decreases, size never
  -- decreases!
  -- 2. At pos `0`, only agents `0..m` have value `> eps`, with strictly increasing values AND
  -- sizes!
  -- 3. At pos `r+1` (`r < m`), only agent `r` (`val = base + 2r - 1`, `size = B^r`) and
  --    agent `m+1+r` (`val = 1`, `size = 2*B^r`) have value `> eps`!
  -- 4. Crucially: whenever `m+1+r` is examined at `r+1`, `r` is currently occupying pos `0` (so
  -- `r+1` is empty!),
  --    so `m+1+r` occupies `r+1` with size `2 * B^r`!
  --    Wait: once `m+1+r` occupies `r+1`, NO agent can replace `m+1+r` at `r+1`!
  --    Why? Because for any `i`, either `i = r` (size `B^r < 2*B^r`, fails `s_i ≥ s_{i'}`!),
  --    or `i ≠ r` and `i ≠ m+1+r` (value `eps < 1 = val(m+1+r, r+1)`, fails `v_{ij} > v_{i'j}`!)!
  -- WHOA!! LOOK HOW INSANELY SHORT THAT PROOF IS!!
  -- We don't even need to trace step-by-step!! Just prove TWO invariants:
  -- (A) At pos `0`, once occupied by `a`, `val` and `size` only increase; at termination `occ 0 =
  -- some m`!
  -- (B) At pos `r+1`, once `m+1+r` is placed at `r+1`, it stays there FOREVER!
  -- And `(m+1+r, r+1)` IS popped while `r+1` is empty because `(r, 0)` was popped BEFORE `(m+1+r,
  -- r+1)`
  -- and `(r+1, 0)` (the FIRST pair that can displace `r` from pos `0`!) has strictly LOWER density
  -- than `(m+1+r, r+1)`!
  have hval_pos0 : ∀ i : Fin (2 * m + 1), i.val ≤ m →
      inst.val i ⟨0, by omega⟩ = base + 2 * (i.val : ℝ) := by
    intro i hi; simp [inst, literalMech1Gadget, hi, base]
  have hval_pos0_gt : ∀ i : Fin (2 * m + 1), m < i.val →
      inst.val i ⟨0, by omega⟩ = eps := by
    intro i hi
    have hnot : ¬ i.val ≤ m := by omega
    have hne0 : ¬ (0 : ℕ) = i.val - m := by omega
    simp [inst, literalMech1Gadget, hnot, hne0, eps, B]
  have hsize_le_m : ∀ i : Fin (2 * m + 1), i.val ≤ m → inst.size i = B ^ i.val := by
    intro i hi; simp [inst, literalMech1Gadget, hi, B]
  have hsize_gt_m : ∀ i : Fin (2 * m + 1), m < i.val →
      inst.size i = 2 * B ^ (i.val - (m + 1)) := by
    intro i hi
    have hnot : ¬ i.val ≤ m := by omega
    simp [inst, literalMech1Gadget, hnot, B]
  -- Helper: in `mech1Literal`, once `occ j = some ip`, future occupants have `val ≥` and `size ≥`!
  have hmono_occ : ∀ {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (j : Fin (m + 1)) (ip : Fin (2 * m + 1)),
      (augmGreedyTrace .mech1Literal inst t₁).occ j = some ip →
      ∃ a, (augmGreedyTrace .mech1Literal inst t₂).occ j = some a ∧
        inst.val ip j ≤ inst.val a j ∧ inst.size ip ≤ inst.size a := by
    intro t₁ t₂ hle j ip h1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact ⟨ip, h1, le_rfl, le_rfl⟩
    | succ d ih =>
      obtain ⟨a, ha, hv, hs⟩ := ih
      change ∃ a', (augmGreedyStep .mech1Literal inst
          (augmGreedyTrace .mech1Literal inst (t₁ + d))).occ j = some a' ∧
        inst.val ip j ≤ inst.val a' j ∧ inst.size ip ≤ inst.size a'
      set st := augmGreedyTrace .mech1Literal inst (t₁ + d)
      exact augmGreedyStep_cases .mech1Literal inst st
        (fun s ↦ ∃ a', s.occ j = some a' ∧ inst.val ip j ≤ inst.val a' j ∧
          inst.size ip ≤ inst.size a')
        (fun _ ↦ ⟨a, ha, hv, hs⟩) (fun _ _ ↦ ⟨a, ha, hv, hs⟩)
        (fun _ _ p _ hj _ ↦ by
          have hne : j ≠ p.2 := fun h ↦ by rw [h, hj] at ha; cases ha
          exact ⟨a, by dsimp only; rw [Function.update_of_ne hne]; exact ha, hv, hs⟩)
        (fun _ _ _ _ _ ↦ ⟨a, ha, hv, hs⟩) (fun _ _ _ _ ↦ ⟨a, ha, hv, hs⟩)
        (fun _ _ p _ ip' hj _ hrep ↦ by
          by_cases hjeq : j = p.2
          · subst hjeq
            have haeq : a = ip' := Option.some.inj (ha.symm.trans hj)
            subst haeq
            exact ⟨p.1, by dsimp only; rw [Function.update_self],
              le_trans hv hrep.1.le, le_trans hs hrep.2⟩
          · exact ⟨a, by dsimp only; rw [Function.update_of_ne hjeq]; exact ha, hv, hs⟩)
  -- Helper: density comparisons for the key pairs!
  have hB_pow_pos : ∀ r : ℕ, 0 < B ^ r := fun r ↦ pow_pos hBpos r
  have heps_lt_one : eps < 1 := by
    dsimp [eps]
    rw [div_lt_one (pow_pos hBpos _)]
    calc (1 : ℝ) < B := by linarith
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ (m + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hd_blocker_gt_next : ∀ r : ℕ, (hr : r < m) →
      inst.density ⟨r + 1, by omega⟩ ⟨0, by omega⟩ <
        inst.density ⟨m + 1 + r, by omega⟩ ⟨r + 1, by omega⟩ := by
    intro r hr
    rw [MatchingInstance.density_eq, MatchingInstance.density_eq]
    rw [hval_pos0 ⟨r + 1, by omega⟩ (by dsimp; omega),
      hsize_le_m ⟨r + 1, by omega⟩ (by dsimp; omega),
      hsize_gt_m ⟨m + 1 + r, by omega⟩ (by dsimp; omega)]
    have hv1 : inst.val ⟨m + 1 + r, by omega⟩ ⟨r + 1, by omega⟩ = 1 := by
      have h1 : ¬ (m + 1 + r ≤ m) := by omega
      have h2 : r + 1 = m + 1 + r - m := by omega
      simp [inst, literalMech1Gadget, h1, h2]
    rw [hv1]
    have hsub : m + 1 + r - (m + 1) = r := by omega
    rw [hsub, pow_succ]
    rw [div_lt_div_iff₀ (mul_pos (hB_pow_pos r) hBpos) (mul_pos (by norm_num) (hB_pow_pos r))]
    have hrm : (r + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
    have hbd : 2 * (base + 2 * ((r + 1 : ℕ) : ℝ)) < B := by
      dsimp [base, B]; push_cast; linarith
    nlinarith [hB_pow_pos r]
  have hd_eps_lt_Am : ∀ i : Fin (2 * m + 1), ∀ j : Fin (m + 1),
      inst.val i j = eps →
      inst.density i j < inst.density ⟨m, by omega⟩ ⟨0, by omega⟩ := by
    intro i j hve
    rw [MatchingInstance.density_eq, MatchingInstance.density_eq]
    rw [hve, hval_pos0 ⟨m, by omega⟩ le_rfl, hsize_le_m ⟨m, by omega⟩ le_rfl]
    have hsi : 1 ≤ inst.size i := by
      by_cases hi : i.val ≤ m
      · rw [hsize_le_m i hi]
        exact one_le_pow₀ (by linarith)
      · rw [hsize_gt_m i (by omega)]
        have : 1 ≤ B ^ (i.val - (m + 1)) := one_le_pow₀ (by linarith)
        linarith
    have h1 : eps / inst.size i ≤ eps := div_le_self (by positivity) hsi
    have h2 : eps < (base + 2 * (m : ℝ)) / B ^ m := by
      dsimp [eps]
      rw [div_lt_div_iff₀ (pow_pos hBpos _) (hB_pow_pos m)]
      have hpow : B ^ (m + 2) = B ^ m * B ^ 2 := by rw [pow_add]
      rw [hpow]
      have hB2 : 1 < B ^ 2 := by nlinarith
      have hbm : 1 ≤ base + 2 * (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hprod : 1 < (base + 2 * (m : ℝ)) * B ^ 2 := by nlinarith
      nlinarith [hB_pow_pos m, hprod]
    linarith
  have hd_Am_le_all_A : ∀ r : ℕ, (hr : r ≤ m) →
      inst.density ⟨m, by omega⟩ ⟨0, by omega⟩ ≤ inst.density ⟨r, by omega⟩ ⟨0, by omega⟩ := by
    intro r hr
    rw [MatchingInstance.density_eq, MatchingInstance.density_eq]
    rw [hval_pos0 ⟨m, by omega⟩ le_rfl, hsize_le_m ⟨m, by omega⟩ le_rfl,
      hval_pos0 ⟨r, by omega⟩ hr, hsize_le_m ⟨r, by omega⟩ hr]
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact le_rfl
    · rw [div_le_div_iff₀ (hB_pow_pos m) (hB_pow_pos r)]
      have hpow : B ^ r * B ≤ B ^ m := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      have hlt_b : base + 2 * (m : ℝ) ≤ B * (base + 2 * (r : ℝ)) := by
        dsimp [base, B]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      nlinarith [hB_pow_pos r]
  -- Helper: any blocker `m + 1 + r` can ONLY beat `eps` (value 1) at `r + 1`, and once at `r + 1`,
  -- NO agent in the entire instance satisfies `replaces .mech1Literal inst i (m+1+r) (r+1)`!
  have hblocker_invincible : ∀ (r : ℕ) (hr : r < m) (i : Fin (2 * m + 1)),
      ¬ AugmGreedyMode.mech1Literal.replaces inst i ⟨m + 1 + r, by omega⟩ ⟨r + 1, by omega⟩ := by
    intro r hr i ⟨hvlt, hsle⟩
    have hv_b : inst.val ⟨m + 1 + r, by omega⟩ ⟨r + 1, by omega⟩ = 1 := by
      have h1 : ¬ (m + 1 + r ≤ m) := by omega
      have h2 : r + 1 = m + 1 + r - m := by omega
      simp [inst, literalMech1Gadget, h1, h2]
    have hs_b : inst.size ⟨m + 1 + r, by omega⟩ = 2 * B ^ r := by
      have hgt : m < (⟨m + 1 + r, by omega⟩ : Fin (2 * m + 1)).val := by dsimp; omega
      rw [hsize_gt_m ⟨m + 1 + r, by omega⟩ hgt]
      have : m + 1 + r - (m + 1) = r := by omega
      rw [this]
    rw [hv_b] at hvlt
    rw [hs_b] at hsle
    by_cases hi : i.val ≤ m
    · by_cases hir : i.val = r
      · rw [hsize_le_m i hi, hir] at hsle
        linarith [hB_pow_pos r]
      · have hvi : inst.val i ⟨r + 1, by omega⟩ = eps := by
          have hne0 : ¬ (r + 1 = 0) := by omega
          have hne1 : ¬ (r + 1 = i.val + 1) := by omega
          dsimp only [inst, literalMech1Gadget]
          simp only [hi, hne0, hne1, ↓reduceIte, eps, B]
        rw [hvi] at hvlt
        linarith
    · by_cases hir : i.val = m + 1 + r
      · have heq : i = ⟨m + 1 + r, by omega⟩ := Fin.ext hir
        rw [heq, hv_b] at hvlt
        exact lt_irrefl 1 hvlt
      · have hvi : inst.val i ⟨r + 1, by omega⟩ = eps := by
          have hne : ¬ (r + 1 = i.val - m) := by omega
          dsimp only [inst, literalMech1Gadget]
          simp only [hi, hne, ↓reduceIte, eps, B]
        rw [hvi] at hvlt
        linarith
  have hhd_r0_gt_rr1 : ∀ r : ℕ, (hr : r < m) →
      inst.density ⟨r, by omega⟩ ⟨r + 1, by omega⟩ < inst.density ⟨r, by omega⟩ ⟨0, by omega⟩ := by
    intro r hr
    rw [MatchingInstance.density_eq, MatchingInstance.density_eq]
    have hrm : (⟨r, by omega⟩ : Fin (2 * m + 1)).val ≤ m := by dsimp; omega
    rw [hval_pos0 ⟨r, by omega⟩ hrm]
    have hv : inst.val ⟨r, by omega⟩ ⟨r + 1, by omega⟩ = base + 2 * (r : ℝ) - 1 := by
      have hle : r ≤ m := by omega
      have hne0 : ¬ (r + 1 = 0) := by omega
      dsimp only [inst, literalMech1Gadget]
      simp only [hle, hne0, ↓reduceIte, base]
    rw [hv]
    exact div_lt_div_of_pos_right (by linarith) ((literalMech1Gadget_strict m).size_pos _)
  have hhd_r0_gt_a0 : ∀ r a : ℕ, (hra : r < a) → (ham : a ≤ m) →
      inst.density ⟨a, by omega⟩ ⟨0, by omega⟩ < inst.density ⟨r, by omega⟩ ⟨0, by omega⟩ := by
    intro r a hra ham
    rw [MatchingInstance.density_eq, MatchingInstance.density_eq]
    have hrm : (⟨r, by omega⟩ : Fin (2 * m + 1)).val ≤ m := by dsimp; omega
    have ham' : (⟨a, by omega⟩ : Fin (2 * m + 1)).val ≤ m := by dsimp; omega
    rw [hval_pos0 ⟨a, by omega⟩ ham', hval_pos0 ⟨r, by omega⟩ hrm,
      hsize_le_m ⟨a, by omega⟩ ham', hsize_le_m ⟨r, by omega⟩ hrm]
    rw [div_lt_div_iff₀ (hB_pow_pos a) (hB_pow_pos r)]
    have hpow : B ^ r * B ≤ B ^ a := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by linarith) hra
    have hlt_b : base + 2 * (a : ℝ) < B * (base + 2 * (r : ℝ)) := by
      have hamR : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
      dsimp [base, B]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    nlinarith [hB_pow_pos r]
  have hd_blocker_gt_a0 : ∀ r a : ℕ, (hra : r < a) → (ham : a ≤ m) →
      inst.density ⟨a, by omega⟩ ⟨0, by omega⟩ <
        inst.density ⟨m + 1 + r, by omega⟩ ⟨r + 1, by omega⟩ := by
    intro r a hra ham
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hra) with rfl | hlt
    · exact hd_blocker_gt_next r (by omega)
    · exact lt_trans (hhd_r0_gt_a0 (r + 1) a hlt ham) (hd_blocker_gt_next r (by omega))
  -- Prove simultaneously for all `t`:
  --   (I1) `∀ a, occ_t 0 = some a → a.val ≤ m`
  -- (I2) `∀ r (hr : r < m), ∀ a, occ_t ⟨r+1, _⟩ = some a → a = ⟨m+1+r, _⟩ ∨ inst.val a ⟨r+1, _⟩ =
  -- eps`
  -- (I3) `∀ r (hr : r < m), (∃ a, occ_t 0 = some a ∧ r < a.val) → occ_t ⟨r+1, _⟩ = some ⟨m+1+r, _⟩`
  --   (I4) `∀ r (hr : r < m), (⟨r, _⟩, ⟨0, _⟩) ∈ examined_t → ∃ a, occ_t 0 = some a ∧ r ≤ a.val`
  -- (I5) `∀ r (hr : r < m), (⟨m+1+r, _⟩, ⟨r+1, _⟩) ∈ examined_t → occ_t ⟨r+1, _⟩ = some ⟨m+1+r, _⟩`
  have hinv : ∀ t : ℕ,
      let st := augmGreedyTrace .mech1Literal inst t
      (∀ a, st.occ ⟨0, by omega⟩ = some a → a.val ≤ m) ∧
      (∀ r (hr : r < m) a, st.occ ⟨r + 1, by omega⟩ = some a →
        a = ⟨m + 1 + r, by omega⟩ ∨ inst.val a ⟨r + 1, by omega⟩ = eps) ∧
      (∀ r (hr : r < m), (∃ a, st.occ ⟨0, by omega⟩ = some a ∧ r < a.val) →
        st.occ ⟨r + 1, by omega⟩ = some ⟨m + 1 + r, by omega⟩) ∧
      (∀ r (hr : r ≤ m), (⟨r, by omega⟩, ⟨0, by omega⟩) ∈ st.examined →
        ∃ a, st.occ ⟨0, by omega⟩ = some a ∧ r ≤ a.val) ∧
      (∀ r (hr : r < m), (⟨m + 1 + r, by omega⟩, ⟨r + 1, by omega⟩) ∈ st.examined →
        st.occ ⟨r + 1, by omega⟩ = some ⟨m + 1 + r, by omega⟩) ∧
      (∀ i j, (i, j) ∈ st.examined → inst.val i j = eps →
        (∃ a, st.occ ⟨0, by omega⟩ = some a ∧ a.val = m) ∧
        ∀ r (hr : r < m), st.occ ⟨r + 1, by omega⟩ = some ⟨m + 1 + r, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [augmGreedyTrace_zero, emptyAllocation_eq_none]
    | succ t ih =>
      rcases ih with ⟨hI1, hI2, hI3, hI4, hI5, hI6⟩
      dsimp only
      rw [augmGreedyTrace_succ]
      set st := augmGreedyTrace .mech1Literal inst t
      have hact := (augmGreedyTrace_active_and_matching .mech1Literal inst t).2.1
      have hm := (augmGreedyTrace_active_and_matching .mech1Literal inst t).1
      have hocc_ex := (augmGreedyTrace_active_and_matching .mech1Literal inst t).2.2
      cases hhalt : st.halted with
      | true =>
        rw [augmGreedyStep_of_halted .mech1Literal inst hhalt]
        exact ⟨hI1, hI2, hI3, hI4, hI5, hI6⟩
      | false =>
        by_cases hne : st.active.Nonempty
        · set p := minPair inst st.active hne
          have hp_def : minPair inst st.active hne = p := rfl
          have hp_mem : p ∈ st.active := minPair_mem inst st.active hne
          have hp_unass : ∀ j', st.occ j' ≠ some p.1 := (hact p).1 hp_mem |>.2
          have hp_fit : inst.size p.1 ≤ st.remCap := hfit_all t p.1 hp_unass
          -- Helper: if `p` is NOT an `eps`-pair, classify `p`!
          -- Either `p = (r, 0)` (`r ≤ m`), or `p = (r, r+1)` (`r < m`), or `p = (m+1+r, r+1)` (`r <
          -- m`), or `val p = eps`!
          have hp_blocker_already : ∀ r (hr : r < m),
              inst.density p.1 p.2 < inst.density ⟨m + 1 + r, by omega⟩ ⟨r + 1, by omega⟩ →
              st.occ ⟨r + 1, by omega⟩ = some ⟨m + 1 + r, by omega⟩ := by
            intro r hr hlt
            by_cases hex : (⟨m + 1 + r, by omega⟩, ⟨r + 1, by omega⟩) ∈ st.examined
            · exact hI5 r hr hex
            · exfalso
              -- If blocker `m+1+r` is unassigned, `(m+1+r, r+1) ∈ active`, contradicting `minPair`!
              by_cases hass : ∃ j', st.occ j' = some ⟨m + 1 + r, by omega⟩
              · obtain ⟨j', hj'⟩ := hass
                have hje : (⟨m + 1 + r, by omega⟩, j') ∈ st.examined := hocc_ex j' _ hj'
                by_cases hjr : j' = ⟨r + 1, by omega⟩
                · exact hex (hjr ▸ hje)
                · have hve : inst.val ⟨m + 1 + r, by omega⟩ j' = eps := by
                    have h1 : ¬ (m + 1 + r ≤ m) := by omega
                    have h2 : ¬ (j'.val = m + 1 + r - m) := fun h ↦ hjr (Fin.ext (by dsimp; omega))
                    dsimp only [inst, literalMech1Gadget]
                    simp only [h1, h2, ↓reduceIte, eps, B]
                  exact hex (hocc_ex ⟨r + 1, by omega⟩ _ ((hI6 _ _ hje hve).2 r hr))
              · push Not at hass
                have hmem : (⟨m + 1 + r, by omega⟩, ⟨r + 1, by omega⟩) ∈ st.active :=
                  (hact _).2 ⟨hex, hass⟩
                rcases minPair_le inst st.active hne hmem with heq | hminlt
                · have hp1 : p.1 = ⟨m + 1 + r, by omega⟩ := (congrArg Prod.fst heq).symm
                  have hp2 : p.2 = ⟨r + 1, by omega⟩ := (congrArg Prod.snd heq).symm
                  rw [hp1, hp2] at hlt; exact lt_irrefl _ hlt
                · exact absurd (pairLt_density_le hminlt) (not_le_of_gt hlt)
          have hp_Am_already :
              inst.density p.1 p.2 < inst.density ⟨m, by omega⟩ ⟨0, by omega⟩ →
              ∃ a, st.occ ⟨0, by omega⟩ = some a ∧ a.val = m := by
            intro hlt
            by_cases hex : (⟨m, by omega⟩, ⟨0, by omega⟩) ∈ st.examined
            · obtain ⟨a, ha, hge⟩ := hI4 m le_rfl hex
              exact ⟨a, ha, le_antisymm (hI1 a ha) hge⟩
            · exfalso
              by_cases hass : ∃ j', st.occ j' = some ⟨m, by omega⟩
              · obtain ⟨j', hj'⟩ := hass
                have hje : (⟨m, by omega⟩, j') ∈ st.examined := hocc_ex j' _ hj'
                by_cases hj0 : j' = ⟨0, by omega⟩
                · exact hex (hj0 ▸ hje)
                · have hve : inst.val ⟨m, by omega⟩ j' = eps := by
                    have h1 : ¬ (j'.val = 0) := fun h ↦ hj0 (Fin.ext h)
                    have h2 : ¬ (j'.val = m + 1) := by have := j'.isLt; omega
                    dsimp only [inst, literalMech1Gadget]
                    simp only [le_refl, h1, h2, ↓reduceIte, eps, B]
                  obtain ⟨a, ha, ham⟩ := (hI6 _ _ hje hve).1
                  have : a = ⟨m, by omega⟩ := Fin.ext ham
                  exact hex (hocc_ex ⟨0, by omega⟩ _ (this ▸ ha))
              · push Not at hass
                have hmem : (⟨m, by omega⟩, ⟨0, by omega⟩) ∈ st.active :=
                  (hact _).2 ⟨hex, hass⟩
                rcases minPair_le inst st.active hne hmem with heq | hminlt
                · have hp1 : p.1 = ⟨m, by omega⟩ := (congrArg Prod.fst heq).symm
                  have hp2 : p.2 = ⟨0, by omega⟩ := (congrArg Prod.snd heq).symm
                  rw [hp1, hp2] at hlt; exact lt_irrefl _ hlt
                · exact absurd (pairLt_density_le hminlt) (not_le_of_gt hlt)
          -- Case split on `st.occ p.2`:
          cases hj : st.occ p.2 with
          | none =>
            rw [augmGreedyStep_none_fit .mech1Literal inst hhalt hne hp_def hj hp_fit]; dsimp only
            have hnot_eps_at_empty : inst.val p.1 p.2 ≠ eps := by
              intro hve
              have hAm := hp_Am_already (hd_eps_lt_Am p.1 p.2 hve)
              by_cases hj0 : p.2.val = 0
              · have heq : p.2 = ⟨0, by omega⟩ := Fin.ext hj0
                rw [heq] at hj
                obtain ⟨a, ha, _⟩ := hAm
                rw [hj] at ha; cases ha
              · have hr : p.2.val - 1 < m := by have := p.2.isLt; omega
                have hbl := hp_blocker_already (p.2.val - 1) hr
                  (lt_trans (hd_eps_lt_Am p.1 p.2 hve)
                    (lt_of_le_of_lt (hd_Am_le_all_A (p.2.val) (by have := p.2.isLt; omega))
                      (hd_blocker_gt_next (p.2.val - 1) hr |> fun h ↦ by
                        have : p.2.val - 1 + 1 = p.2.val := by omega
                        simpa [this] using h)))
                have heq : p.2 = ⟨p.2.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq, hbl] at hj; cases hj
            have hnot_rr1 : ∀ r (hr : r < m), p ≠ (⟨r, by omega⟩, ⟨r + 1, by omega⟩) := by
              intro r hr hpeq
              have hlt0 : inst.density p.1 p.2 < inst.density ⟨r, by omega⟩ ⟨0, by omega⟩ := by
                rw [hpeq]; exact hhd_r0_gt_rr1 r hr
              have hex0 : (⟨r, by omega⟩, ⟨0, by omega⟩) ∈ st.examined := by
                by_contra hnot
                have hmem : (⟨r, by omega⟩, ⟨0, by omega⟩) ∈ st.active :=
                  (hact _).2 ⟨hnot, by rw [hpeq] at hp_unass; exact hp_unass⟩
                rcases minPair_le inst st.active hne hmem with heq | hminlt
                · have hp1 : p.1 = ⟨r, by omega⟩ := (congrArg Prod.fst heq).symm
                  have hp2 : p.2 = ⟨0, by omega⟩ := (congrArg Prod.snd heq).symm
                  rw [hp1, hp2] at hlt0; exact lt_irrefl _ hlt0
                · exact absurd (pairLt_density_le hminlt) (not_le_of_gt hlt0)
              obtain ⟨a, ha, hge⟩ := hI4 r (by omega) hex0
              have hgt : r < a.val := by
                rcases eq_or_lt_of_le hge with heq | hlt
                · exfalso
                  have haeq : a = ⟨r, by omega⟩ := Fin.ext heq.symm
                  rw [haeq] at ha
                  rw [hpeq] at hp_unass
                  exact hp_unass ⟨0, by omega⟩ ha
                · exact hlt
              have hbl := hI3 r hr ⟨a, ha, hgt⟩
              rw [hpeq] at hj
              rw [hbl] at hj; cases hj
            have hp_class : (p.1.val ≤ m ∧ p.2 = ⟨0, by omega⟩) ∨
                (∃ r, ∃ hr : r < m, p = (⟨m + 1 + r, by omega⟩, ⟨r + 1, by omega⟩)) := by
              by_cases hi : p.1.val ≤ m
              · by_cases hj0 : p.2.val = 0
                · exact Or.inl ⟨hi, Fin.ext hj0⟩
                · by_cases hj1 : p.2.val = p.1.val + 1
                  · exfalso
                    have hpm : p.1.val < m := by have := p.2.isLt; omega
                    exact hnot_rr1 p.1.val hpm (Prod.ext rfl (Fin.ext hj1))
                  · exfalso
                    exact hnot_eps_at_empty (by
                      dsimp only [inst, literalMech1Gadget]
                      simp only [hi, hj0, hj1, ↓reduceIte, eps, B])
              · by_cases hjm : p.2.val = p.1.val - m
                · have hp1_lt := p.1.isLt
                  refine Or.inr ⟨p.1.val - (m + 1), by omega, Prod.ext ?_ ?_⟩
                  · exact Fin.ext (by dsimp; omega)
                  · exact Fin.ext (by dsimp; omega)
                · exfalso
                  exact hnot_eps_at_empty (by
                    dsimp only [inst, literalMech1Gadget]
                    simp only [hi, hjm, ↓reduceIte, eps, B])
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro a ha
              rcases hp_class with ⟨hp1, hp2⟩ | ⟨r, hr, hpeq⟩
              · rw [hp2, Function.update_self] at ha
                cases ha; exact hp1
              · have hne0 : (⟨0, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                  rw [hpeq]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                rw [Function.update_of_ne hne0] at ha
                exact hI1 a ha
            · intro r hr a ha
              rcases hp_class with ⟨_, hp2⟩ | ⟨r', hr', hpeq⟩
              · have hne' : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                  rw [hp2]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                rw [Function.update_of_ne hne'] at ha
                exact hI2 r hr a ha
              · by_cases hrr : r = r'
                · subst hrr
                  rw [hpeq, Function.update_self] at ha
                  cases ha; exact Or.inl rfl
                · have hne' : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                    rw [hpeq]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [Function.update_of_ne hne'] at ha
                  exact hI2 r hr a ha
            · intro r hr ⟨a, ha, hgt⟩
              rcases hp_class with ⟨hp1, hp2⟩ | ⟨r', hr', hpeq⟩
              · rw [hp2, Function.update_self] at ha
                cases ha
                have hne' : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                  rw [hp2]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                rw [Function.update_of_ne hne']
                exact hp_blocker_already r hr (by
                  have hp' : p = (⟨p.1.val, by omega⟩, ⟨0, by omega⟩) := Prod.ext rfl hp2
                  rw [hp']
                  exact hd_blocker_gt_a0 r p.1.val hgt hp1)
              · have hne0 : (⟨0, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                  rw [hpeq]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                rw [Function.update_of_ne hne0] at ha
                by_cases hrr : r = r'
                · subst hrr; rw [hpeq, Function.update_self]
                · have hne' : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                    rw [hpeq]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [Function.update_of_ne hne']
                  exact hI3 r hr ⟨a, ha, hgt⟩
            · intro r hr hmem
              rcases Finset.mem_insert.1 hmem with heq | hmem'
              · rw [← heq, Function.update_self]
                exact ⟨⟨r, by omega⟩, rfl, le_rfl⟩
              · obtain ⟨a, ha, hge⟩ := hI4 r hr hmem'
                rcases hp_class with ⟨_, hp2⟩ | ⟨r', hr', hpeq⟩
                · rw [hp2] at hj; rw [hj] at ha; cases ha
                · have hne0 : (⟨0, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                    rw [hpeq]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [Function.update_of_ne hne0]
                  exact ⟨a, ha, hge⟩
            · intro r hr hmem
              rcases Finset.mem_insert.1 hmem with heq | hmem'
              · rw [← heq, Function.update_self]
              · have hbl := hI5 r hr hmem'
                by_cases heq : (⟨r + 1, by omega⟩ : Fin (m + 1)) = p.2
                · rw [heq, hj] at hbl; cases hbl
                · rw [Function.update_of_ne heq]; exact hbl
            · intro i j hmem hve
              rcases Finset.mem_insert.1 hmem with heq | hmem'
              · have hp1 : i = p.1 := congrArg Prod.fst heq
                have hp2 : j = p.2 := congrArg Prod.snd heq
                rw [hp1, hp2] at hve
                exact absurd hve hnot_eps_at_empty
              · obtain ⟨⟨a, ha, ham⟩, hbl⟩ := hI6 i j hmem' hve
                refine ⟨?_, fun r hr ↦ ?_⟩
                · by_cases heq : (⟨0, by omega⟩ : Fin (m + 1)) = p.2
                  · rw [heq, hj] at ha; cases ha
                  · rw [Function.update_of_ne heq]; exact ⟨a, ha, ham⟩
                · by_cases heq : (⟨r + 1, by omega⟩ : Fin (m + 1)) = p.2
                  · have hbl' := hbl r hr; rw [heq, hj] at hbl'; cases hbl'
                  · rw [Function.update_of_ne heq]; exact hbl r hr
          | some ip =>
            have hocc_fit : AugmGreedyMode.mech1Literal.fitsOccupied st.remCap
                (inst.size p.1) (inst.size ip) := by
              rw [AugmGreedyMode.fitsOccupied_mech1Literal]
              linarith [(literalMech1Gadget_strict m).size_pos ip]
            by_cases hrep : AugmGreedyMode.mech1Literal.replaces inst p.1 ip p.2
            · rw [augmGreedyStep_some_replace .mech1Literal inst hhalt hne hp_def hj hocc_fit hrep]
              dsimp only
              by_cases hj0 : p.2.val = 0
              · have hp2 : p.2 = ⟨0, by omega⟩ := Fin.ext hj0
                have hip_m : ip.val ≤ m := hI1 ip (hp2 ▸ hj)
                have hp1_m : p.1.val ≤ m := by
                  by_contra hgt
                  have hve : inst.val p.1 ⟨0, by omega⟩ = eps := hval_pos0_gt p.1 (by omega)
                  have hlt := hrep.1
                  rw [hp2, hve, hval_pos0 ip hip_m] at hlt
                  linarith
                have hip_lt_p1 : ip.val < p.1.val := by
                  have hlt := hrep.1
                  rw [hp2, hval_pos0 p.1 hp1_m, hval_pos0 ip hip_m] at hlt
                  have : (ip.val : ℝ) < (p.1.val : ℝ) := by linarith
                  exact_mod_cast this
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro a ha; rw [hp2, Function.update_self] at ha; cases ha; exact hp1_m
                · intro r hr a ha
                  have hne' : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                    rw [hp2]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [Function.update_of_ne hne'] at ha
                  exact hI2 r hr a ha
                · intro r hr ⟨a, ha, hgt⟩
                  rw [hp2, Function.update_self] at ha; cases ha
                  have hne' : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                    rw [hp2]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [Function.update_of_ne hne']
                  exact hp_blocker_already r hr (by
                    have hp' : p = (⟨p.1.val, by omega⟩, ⟨0, by omega⟩) := Prod.ext rfl hp2
                    rw [hp']
                    exact hd_blocker_gt_a0 r p.1.val hgt hp1_m)
                · intro r hr hmem
                  rw [hp2, Function.update_self]
                  rcases Finset.mem_insert.1 hmem with heq | hmem'
                  · have : p.1.val = r := congrArg (fun x ↦ x.1.val) heq.symm
                    exact ⟨p.1, rfl, by omega⟩
                  · obtain ⟨a, ha, hge⟩ := hI4 r hr hmem'
                    have haeq : a = ip := Option.some.inj (ha.symm.trans (hp2 ▸ hj))
                    rw [haeq] at hge
                    exact ⟨p.1, rfl, by omega⟩
                · intro r hr hmem
                  have hne' : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ p.2 := by
                    rw [hp2]; intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [Function.update_of_ne hne']
                  rcases Finset.mem_insert.1 hmem with heq | hmem'
                  · exfalso; exact hne' (congrArg Prod.snd heq)
                  · exact hI5 r hr hmem'
                · intro i j hmem hve
                  rcases Finset.mem_insert.1 hmem with heq | hmem'
                  · have hi_eq : i = p.1 := congrArg Prod.fst heq
                    have hj_eq : j = p.2 := congrArg Prod.snd heq
                    rw [hi_eq, hj_eq, hp2, hval_pos0 p.1 hp1_m] at hve
                    linarith [Nat.cast_nonneg (α := ℝ) p.1.val]
                  · obtain ⟨⟨a, ha, ham⟩, hbl⟩ := hI6 i j hmem' hve
                    have haeq : a = ip := Option.some.inj (ha.symm.trans (hp2 ▸ hj))
                    rw [haeq] at ham
                    omega
              · set r := p.2.val - 1
                have hr : r < m := by have := p.2.isLt; omega
                have hp2 : p.2 = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
                have hip_eps : inst.val ip ⟨r + 1, by omega⟩ = eps := by
                  rcases hI2 r hr ip (hp2 ▸ hj) with rfl | heps_ip
                  · exact absurd (hp2 ▸ hrep) (hblocker_invincible r hr p.1)
                  · exact heps_ip
                -- Since `inst.val ip (r+1) = eps` and `ip` was ALREADY at `r+1`, `hI6` says `m+1+r`
                -- is ALREADY at `r+1`!
                have hip_ex : (ip, ⟨r + 1, by omega⟩) ∈ st.examined := hocc_ex _ ip (hp2 ▸ hj)
                have hbl_eq := (hI6 ip ⟨r + 1, by omega⟩ hip_ex hip_eps).2 r hr
                rw [hp2] at hj
                have hip_is_bl : ip = ⟨m + 1 + r, by omega⟩ :=
                  Option.some.inj (hj.symm.trans hbl_eq)
                rw [hip_is_bl] at hrep
                exact absurd (hp2 ▸ hrep) (hblocker_invincible r hr p.1)
            · -- Rejected: `occ` does not change! Only `examined` gets `p`!
              rw [augmGreedyStep_some_reject .mech1Literal inst hhalt hne hp_def hj hocc_fit hrep]
              dsimp only
              refine ⟨hI1, hI2, hI3, ?_, ?_, ?_⟩
              · intro r hr hmem
                rcases Finset.mem_insert.1 hmem with heq | hmem'
                · -- `p = (r, 0)` was rejected by `ip` at pos `0`!
                  have hp2 : p.2 = ⟨0, by omega⟩ := congrArg Prod.snd heq.symm
                  have hp1 : p.1 = ⟨r, by omega⟩ := congrArg Prod.fst heq.symm
                  have hip_m : ip.val ≤ m := hI1 ip (hp2 ▸ hj)
                  have hge : r ≤ ip.val := by
                    by_contra hlt
                    push Not at hlt
                    apply hrep
                    rw [hp1, hp2]
                    refine ⟨?_, ?_⟩
                    · rw [hval_pos0 ip hip_m, hval_pos0 ⟨r, by omega⟩ hr]
                      have : (ip.val : ℝ) < (r : ℝ) := by exact_mod_cast hlt
                      linarith
                    · rw [hsize_le_m ip hip_m, hsize_le_m ⟨r, by omega⟩ hr]
                      exact pow_le_pow_right₀ (by linarith) hlt.le
                  exact ⟨ip, hp2 ▸ hj, hge⟩
                · exact hI4 r hr hmem'
              · intro r hr hmem
                rcases Finset.mem_insert.1 hmem with heq | hmem'
                · -- `p = (m+1+r, r+1)` was rejected by `ip` at `r+1`!
                  have hp2 : p.2 = ⟨r + 1, by omega⟩ := congrArg Prod.snd heq.symm
                  have hp1 : p.1 = ⟨m + 1 + r, by omega⟩ := congrArg Prod.fst heq.symm
                  rcases hI2 r hr ip (hp2 ▸ hj) with rfl | heps_ip
                  · exact hp2 ▸ hj
                  · exfalso
                    have hip_ex := hocc_ex _ ip (hp2 ▸ hj)
                    have hbl := (hI6 ip _ hip_ex heps_ip).2 r hr
                    have heqip : ip = ⟨m + 1 + r, by omega⟩ :=
                      Option.some.inj ((hp2 ▸ hj).symm.trans hbl)
                    rw [heqip] at heps_ip
                    have hv1 : inst.val ⟨m + 1 + r, by omega⟩ ⟨r + 1, by omega⟩ = 1 := by
                      have h1 : ¬ (m + 1 + r ≤ m) := by omega
                      have h2 : r + 1 = m + 1 + r - m := by omega
                      simp [inst, literalMech1Gadget, h1, h2]
                    linarith
                · exact hI5 r hr hmem'
              · intro i j hmem hve
                rcases Finset.mem_insert.1 hmem with heq | hmem'
                · have hi_eq : i = p.1 := congrArg Prod.fst heq
                  have hj_eq : j = p.2 := congrArg Prod.snd heq
                  rw [hi_eq, hj_eq] at hve
                  refine ⟨hp_Am_already (hd_eps_lt_Am p.1 p.2 hve), fun r hr ↦ ?_⟩
                  exact hp_blocker_already r hr
                    (lt_trans (hd_eps_lt_Am p.1 p.2 hve)
                      (lt_of_le_of_lt (hd_Am_le_all_A (r + 1) (by omega))
                        (hd_blocker_gt_next r hr)))
                · exact hI6 i j hmem' hve
        · rw [augmGreedyStep_of_empty .mech1Literal inst hhalt hne]
          exact ⟨hI1, hI2, hI3, hI4, hI5, hI6⟩
  -- Deduce the final allocation from `hactive_empty` and `hinv`!
  rcases hinv ((2 * m + 1) * (m + 1) + 1) with ⟨hI1, hI2, hI3, hI4, hI5, hI6⟩
  have hact := (augmGreedyTrace_active_and_matching .mech1Literal inst
    ((2 * m + 1) * (m + 1) + 1)).2.1
  have hocc_ex := (augmGreedyTrace_active_and_matching .mech1Literal inst
    ((2 * m + 1) * (m + 1) + 1)).2.2
  have hpos0 : (augmGreedyFinal .mech1Literal inst).occ ⟨0, by omega⟩ = some ⟨m, by omega⟩ := by
    by_cases hex : (⟨m, by omega⟩, ⟨0, by omega⟩) ∈ (augmGreedyFinal .mech1Literal inst).examined
    · obtain ⟨a, ha, hge⟩ := hI4 m le_rfl hex
      have haeq : a = ⟨m, by omega⟩ := Fin.ext (le_antisymm (hI1 a ha) hge)
      exact haeq ▸ ha
    · exfalso
      by_cases hass : ∃ j', (augmGreedyFinal .mech1Literal inst).occ j' = some ⟨m, by omega⟩
      · obtain ⟨j', hj'⟩ := hass
        by_cases hj0 : j' = ⟨0, by omega⟩
        · exact hex (hj0 ▸ hocc_ex j' _ hj')
        · have hve : inst.val ⟨m, by omega⟩ j' = eps := by
            have h1 : ¬ (j'.val = 0) := fun h ↦ hj0 (Fin.ext h)
            have h2 : ¬ (j'.val = m + 1) := by have := j'.isLt; omega
            dsimp only [inst, literalMech1Gadget]
            simp only [le_refl, h1, h2, ↓reduceIte, eps, B]
          obtain ⟨a, ha, ham⟩ := (hI6 _ _ (hocc_ex j' _ hj') hve).1
          have : a = ⟨m, by omega⟩ := Fin.ext ham
          exact hex (hocc_ex ⟨0, by omega⟩ _ (this ▸ ha))
      · push Not at hass
        have hmem : (⟨m, by omega⟩, ⟨0, by omega⟩) ∈ (augmGreedyFinal .mech1Literal inst).active :=
          (hact _).2 ⟨hex, hass⟩
        rw [hactive_empty] at hmem
        exact Finset.notMem_empty _ hmem
  refine ⟨hpos0, fun r hr ↦ hI3 r hr ⟨⟨m, by omega⟩, hpos0, hr⟩⟩

/-- Welfare and candidate matching bounds on `literalMech1Gadget m`. -/
private theorem literalMech1Gadget_bounds (m : ℕ) :
    let inst := literalMech1Gadget m
    welfare inst (augmGreedyLiteral inst) = 13 * (m : ℝ) + 10 ∧
    welfare inst (gVMax inst) = 12 * (m : ℝ) + 10 ∧
    ∃ M : Allocation (2 * m + 1) (m + 1),
      IsMatching M ∧
      usedCapacity inst M ≤ usedCapacity inst (augmGreedyLiteral inst) ∧
      IsFeasible inst M ∧
      welfare inst M = 10 * (m : ℝ) ^ 2 + 21 * (m : ℝ) + 10 + (m : ℝ) * (m - 1 : ℝ) := by
  set inst := literalMech1Gadget m
  set B : ℝ := 100 * (m + 1 : ℝ)
  set base : ℝ := 10 * (m + 1 : ℝ)
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨h0, hrest⟩ := literalMech1Gadget_alloc m
  -- Compute `welfare inst (augmGreedyLiteral inst)`:
  have hwg : welfare inst (augmGreedyLiteral inst) = 13 * (m : ℝ) + 10 := by
    rw [welfare_eq_sum, Fin.sum_univ_succ]
    have h0' : augmGreedyLiteral inst 0 = some ⟨m, by omega⟩ := h0
    have h0val : inst.val ⟨m, by omega⟩ 0 = base + 2 * (m : ℝ) := by
      simp [inst, literalMech1Gadget, base]
    rw [h0']
    dsimp only
    rw [h0val]
    trans (base + 2 * (m : ℝ) + ∑ _j : Fin m, (1 : ℝ))
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hrest j.val j.isLt
      have hsucc : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext rfl
      rw [hsucc] at hj
      rw [hj]
      have h1 : ¬ (m + 1 + j.val ≤ m) := by omega
      have h2 : j.val + 1 = m + 1 + j.val - m := by omega
      dsimp only [inst, literalMech1Gadget]
      simp only [h1, Fin.val_succ, h2, ↓reduceIte]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [base]; ring
  -- Compute `welfare inst (gVMax inst)`:
  have hvmax : welfare inst (gVMax inst) = 12 * (m : ℝ) + 10 := by
    rw [welfare_gVMax inst (literalMech1Gadget_strict m).toValid.val_nonneg]
    have heps_le : (1 : ℝ) / B ^ (m + 2) ≤ 1 := by
      rw [div_le_one (pow_pos hBpos _)]
      exact one_le_pow₀ hB1
    apply le_antisymm
    · refine maxFeasibleSingleValue_le inst (by positivity) fun i j _ ↦ ?_
      dsimp only [inst, literalMech1Gadget]
      split_ifs with h1 h2 h3 h4
      · have : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
        dsimp [base] at *; linarith
      · have : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
        dsimp [base] at *; linarith
      · linarith
      · linarith
      · linarith
    · have hle := val_le_maxFeasibleSingleValue inst (i := ⟨m, by omega⟩) (j := ⟨0, by omega⟩)
        ((literalMech1Gadget_strict m).size_le_cap _)
      have hvalm : inst.val ⟨m, by omega⟩ ⟨0, by omega⟩ = 12 * (m : ℝ) + 10 := by
        dsimp only [inst, literalMech1Gadget]
        simp only [le_refl, ↓reduceIte]
        ring
      linarith
  -- Candidate matching `M`: pos 0 → agent `m`, pos `r + 1` → agent `r`!
  let M : Allocation (2 * m + 1) (m + 1) := fun j ↦
    if h : j.val = 0 then some ⟨m, by omega⟩ else some ⟨j.val - 1, by omega⟩
  have hM_match : IsMatching M := by
    intro j₁ j₂ i h₁ h₂
    dsimp only [M] at h₁ h₂
    split_ifs at h₁ h₂ with c₁ c₂
    · exact Fin.ext (c₁.trans c₂.symm)
    · have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm)); dsimp at this; omega
    · have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm)); dsimp at this; omega
    · have := congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))
      dsimp at this; exact Fin.ext (by omega)
  have hM_cap_le_G : usedCapacity inst M ≤ usedCapacity inst (augmGreedyLiteral inst) := by
    rw [usedCapacity_eq_sum, usedCapacity_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj, h0]; simp [M]
    · set r := j.val - 1
      have hr : r < m := by have := j.isLt; omega
      have hj : j = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hj, hrest r hr]
      have hM_eq : M ⟨r + 1, by omega⟩ = some ⟨r, by omega⟩ := by
        simp [M]
      rw [hM_eq]
      have h1 : r ≤ m := by omega
      have h2 : ¬ (m + 1 + r ≤ m) := by omega
      have hsub : m + 1 + r - (m + 1) = r := by omega
      simp only [inst, literalMech1Gadget, h1, h2, hsub, ↓reduceIte]
      linarith [pow_pos hBpos r]
  have hM_feas : IsFeasible inst M :=
    ⟨hM_match, le_trans hM_cap_le_G
      (augmGreedyAlloc_isFeasible .mech1Literal inst
        (literalMech1Gadget_strict m).toValid.cap_nonneg
        (literalMech1Gadget_strict m).size_pos).2⟩
  have hM_val : welfare inst M = 10 * (m : ℝ) ^ 2 + 21 * (m : ℝ) + 10 + (m : ℝ) * (m - 1 : ℝ) := by
    rw [welfare_eq_sum, Fin.sum_univ_succ]
    have h0m : M 0 = some ⟨m, by omega⟩ := by simp [M]
    have h0v : inst.val ⟨m, by omega⟩ 0 = base + 2 * (m : ℝ) := by
      simp [inst, literalMech1Gadget, base]
    have htail : ∀ j : Fin m,
        (match M j.succ with | none => (0 : ℝ) | some i => inst.val i j.succ) =
          (base - 1) + 2 * (j.val : ℝ) := by
      intro j
      have hMj : M j.succ = some ⟨j.val, by omega⟩ := by simp [M]
      rw [hMj]
      have h1 : j.val ≤ m := by omega
      dsimp only [inst, literalMech1Gadget]
      simp only [h1, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, base]
      ring
    rw [h0m]
    dsimp only
    rw [h0v]
    trans (base + 2 * (m : ℝ) + ∑ j : Fin m, ((base - 1) + 2 * (j.val : ℝ)))
    · congr 1
      exact Finset.sum_congr rfl fun j _ ↦ htail j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_fin : 2 * ∑ x : Fin m, (x.val : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have hnat : ∀ N : ℕ, 2 * ∑ x ∈ Finset.range N, x = N * (N - 1) := by
        intro N
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          cases k with
          | zero => simp
          | succ k' => simp [Nat.mul_succ, Nat.succ_mul]; ring
      have hcast : (2 : ℝ) * ∑ x : Fin m, (x.val : ℝ) =
          ((2 * ∑ x ∈ Finset.range m, x : ℕ) : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ (x : ℝ)) m]
        push_cast; rfl
      rw [hcast, hnat m]
      cases m with
      | zero => simp
      | succ k => push_cast; ring
    rw [hsum_fin]
    dsimp [base]; ring
  exact ⟨hwg, hvmax, M, hM_match, hM_cap_le_G, hM_feas, hM_val⟩

/-- **Refutation of Lemma 2 (`lem:main_apprx`) for literal Mechanism 1**: with `s_i ≥ s_{i'}`
retained (`main.tex:319`), there exists a strictly positive matching instance (`n = 11, k = 6`)
and a matching `M` with `usedCapacity M ≤ usedCapacity M^G` violating
`v(M) ≤ 2 · v(M^G) + v(G(v_max))`. -/
theorem literal_mech1_refutes_lemma2 :
    ∃ (n k : ℕ) (inst : MatchingInstance n k) (M : Allocation n k),
      StrictMatchingInstance inst ∧ IsMatching M ∧
      usedCapacity inst M ≤ usedCapacity inst (augmGreedyLiteral inst) ∧
      2 * welfare inst (augmGreedyLiteral inst) + welfare inst (gVMax inst) < welfare inst M := by
  obtain ⟨hwg, hvmax, M, hMm, hMc, _, hMv⟩ := literalMech1Gadget_bounds 5
  refine ⟨11, 6, literalMech1Gadget 5, M, literalMech1Gadget_strict 5, hMm, hMc, ?_⟩
  rw [hwg, hvmax, hMv]
  norm_num

/-- **Refutation of Theorem 1 (`thm:main_approx`) for literal Mechanism 1**: with
`s_i ≥ s_{i'}` retained (`main.tex:319`), there exists a strictly positive matching instance
(`n = 17, k = 9`) and a feasible matching `M` violating `v(M) ≤ 6 · SW^R`. -/
theorem literal_mech1_refutes_theorem1 :
    ∃ (n k : ℕ) (inst : MatchingInstance n k) (M : Allocation n k),
      StrictMatchingInstance inst ∧ IsFeasible inst M ∧
      6 * expectedWelfareFinalMechLiteral inst < welfare inst M := by
  obtain ⟨hwg, hvmax, M, _, _, hMf, hMv⟩ := literalMech1Gadget_bounds 8
  refine ⟨17, 9, literalMech1Gadget 8, M, literalMech1Gadget_strict 8, hMf, ?_⟩
  rw [expectedWelfareFinalMechLiteral_eq, hwg, hvmax, hMv]
  norm_num

/-- **Unbounded ratio for Mechanism 2 with literal Mechanism 1**: for every `R : ℝ`, there exists
a strictly positive matching instance where `R · SW^R < OPT`. -/
theorem literal_mech1_unbounded_ratio (R : ℝ) :
    ∃ (n k : ℕ) (inst : MatchingInstance n k) (M : Allocation n k),
      StrictMatchingInstance inst ∧ IsFeasible inst M ∧
      R * expectedWelfareFinalMechLiteral inst < welfare inst M := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * R + 5) 2)
  have hmR : 2 * R + 5 < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm2 : (2 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  obtain ⟨hwg, hvmax, M, _, _, hMf, hMv⟩ := literalMech1Gadget_bounds m
  refine ⟨2 * m + 1, m + 1, literalMech1Gadget m, M, literalMech1Gadget_strict m, hMf, ?_⟩
  rw [expectedWelfareFinalMechLiteral_eq, hwg, hvmax, hMv]
  have h1 : (1 / 2 : ℝ) * (13 * (m : ℝ) + 10) + (1 / 2 : ℝ) * (12 * (m : ℝ) + 10) =
      (25 / 2 : ℝ) * (m : ℝ) + 10 := by ring
  rw [h1]
  nlinarith


end Papers.arxiv_2605_12040
