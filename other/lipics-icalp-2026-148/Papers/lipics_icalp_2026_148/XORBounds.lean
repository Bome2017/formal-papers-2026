module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.ThresholdReductions
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for `XOR_n` in `LDL`, `Rect-DL`, and `ELDL` (Section 4.1)

This module proves:

* **Lemma 28** (`xor_boundedLDL_size_n`, `xor_boundedLDL_half_depth`): `XOR_n` is computable by an
  `LDL̂` of size `n` (depth `≤ n`), and by an `LDL̂` of depth at most `(n + 1) / 2`
  (size `≤ n + 1`);
* **Theorem 29** (`xor_ldl_size_lower_bound_exact`, `xor_ldl_size_lower_bound`): for any constant
  `0 ≤ c < 1 / 2`, any `LDL` of alternation depth at most `c * n` computing `XOR_n` has size at
  least `(1 / 2) * exp (n * (log 2 - binEntropy c))` (exponential `2^Ω(n)`);
* **Lemma 30** (`xor_rectDL_one`, `xor_eldl_one`): `XOR_n` is computable by a `Rect-DL₁` of size 2
  and by an `ELDL₁` of size `(n + 1) / 2`.
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset

section XORBounds

private def hammingWeight {n : ℕ} (x : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

private theorem sum_bitInt_eq_hammingWeight {n : ℕ} (x : BitString n) :
    ∑ i : Fin n, bitInt (x i) = (hammingWeight x : ℤ) := by
  unfold hammingWeight
  have h1 : ∀ i : Fin n, bitInt (x i) = if x i = true then (1 : ℤ) else 0 := fun i => by
    cases x i <;> rfl
  simp_rw [h1, Finset.sum_boole]

private theorem xorFn_eq_hammingWeight {n : ℕ} (x : BitString n) :
    xorFn x = decide (hammingWeight x % 2 = 1) := rfl

private theorem countAlternations_replicate_append' (b : Bool) (n : ℕ) (l : List Bool) :
    DecisionList.countAlternations (List.replicate (n + 1) b ++ l) =
      DecisionList.countAlternations (b :: l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : DecisionList.countAlternations (b :: (List.replicate (n + 1) b ++ l)) =
        DecisionList.countAlternations (List.replicate (n + 1) b ++ l) := by
      rw [List.replicate_succ, List.cons_append, DecisionList.countAlternations_cons_cons]
      simp
    rw [List.replicate_succ, List.cons_append, h1, ih]

/-- **Lemma 28 (size `n`)**: `XOR_n` is computable by an all-true-trigger `LDL̂` of weight bound
`n`, size `n`, and alternation depth at most `n`. -/
theorem xor_boundedLDL_size_n (n : ℕ) :
    ∃ L : DecisionList (BitString n),
      L.UsesClass (IsBoundedLTF n) ∧ L.AllTriggersTrue ∧ L.Computes xorFn ∧
      L.size = n ∧ L.altDepth ≤ n := by
  let mkEntry (i : Fin n) : DecisionListEntry (BitString n) :=
    let t : ℕ := n - i.1
    ⟨fun x => decide (t ≤ hammingWeight x), true, decide (t % 2 = 1)⟩
  let L : DecisionList (BitString n) := ⟨(List.finRange n).map mkEntry, false⟩
  refine ⟨L, ?_, ?_, ?_, by simp [L, DecisionList.size_eq_length], ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    refine ⟨1 - ((n - i.1 : ℕ) : ℤ), fun _ => 1, ?_, fun _ => ?_, fun x => ?_⟩
    · rw [abs_le]; omega
    · simp only [abs_one]; exact_mod_cast (by have := i.2; omega : 1 ≤ n)
    · simp only [mkEntry, one_mul, sum_bitInt_eq_hammingWeight]
      rw [sgnInt_def]
      by_cases h : n - i.1 ≤ hammingWeight x
      · rw [decide_eq_true h, decide_eq_true (by omega)]
      · rw [decide_eq_false h, decide_eq_false (by omega)]
  · intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rfl
  · intro x
    have hhw_le : hammingWeight x ≤ n := by
      calc hammingWeight x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le ..
        _ = n := by simp
    by_cases hw0 : hammingWeight x = 0
    · have hnone : ∀ e ∈ L.entries, e.query x ≠ e.trigger := by
        intro e he
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        simp only [mkEntry, ne_eq, decide_eq_true_eq, hw0]
        omega
      rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_default_of_not_firesAny hnone]
      simp [L, xorFn_eq_hammingWeight, hw0]
    · let idx : Fin L.entries.length := ⟨n - hammingWeight x, by simp [L]; omega⟩
      have hcov : L.CoversAt idx x := by
        refine ⟨?_, ?_⟩
        · have hget : L.entries.get idx = mkEntry ⟨n - hammingWeight x, by omega⟩ := by
            simp [L, idx, List.get_eq_getElem]
          rw [hget]
          simp only [mkEntry, decide_eq_true_eq]
          omega
        · intro j hj
          have hj_lt : j.1 < n := by
            have := j.2; simp only [L, List.length_map, List.length_finRange] at this; exact this
          have hget : L.entries.get j = mkEntry ⟨j.1, hj_lt⟩ := by
            simp [L, List.get_eq_getElem]
          rw [hget]
          simp only [mkEntry, ne_eq, decide_eq_true_eq]
          dsimp only [idx] at hj
          omega
      rw [L.eval_eq_output_of_coversAt hcov]
      have hget : L.entries.get idx = mkEntry ⟨n - hammingWeight x, by omega⟩ := by
        simp [L, idx, List.get_eq_getElem]
      rw [hget]
      simp only [mkEntry, xorFn_eq_hammingWeight]
      congr 2
      omega
  · exact L.altDepth_le_size.trans (by simp [L, DecisionList.size_eq_length])

/-- **Lemma 28 (half-depth remark)**: `XOR_n` is computable by an all-true-trigger `LDL̂` of weight
bound `n + 1`, size at most `n + 1`, and alternation depth at most `(n + 1) / 2`. -/
theorem xor_boundedLDL_half_depth (n : ℕ) :
    ∃ L : DecisionList (BitString n),
      L.UsesClass (IsBoundedLTF (n + 1)) ∧ L.AllTriggersTrue ∧ L.Computes xorFn ∧
      L.size ≤ n + 1 ∧ L.altDepth ≤ (n + 1) / 2 := by
  let m : ℕ := (n + 1) / 2
  let layerEntries (r : Fin m) : List (DecisionListEntry (BitString n)) :=
    let out : Bool := decide (r.1 % 2 = 1)
    let loE : DecisionListEntry (BitString n) :=
      ⟨fun x => decide (hammingWeight x ≤ r.1), true, out⟩
    if n % 2 = 0 then
      let hiE : DecisionListEntry (BitString n) :=
        ⟨fun x => decide (n - r.1 ≤ hammingWeight x), true, out⟩
      [hiE, loE]
    else if r.1 = 0 then
      [loE]
    else
      let hiE : DecisionListEntry (BitString n) :=
        ⟨fun x => decide (n + 1 - r.1 ≤ hammingWeight x), true, out⟩
      [hiE, loE]
  let L : DecisionList (BitString n) :=
    ⟨(List.finRange m).flatMap layerEntries, decide (m % 2 = 1)⟩
  have hge_ltf : ∀ t : ℕ, t ≤ n + 1 →
      IsBoundedLTF (n + 1) (fun x : BitString n => decide (t ≤ hammingWeight x)) := by
    intro t ht
    refine ⟨1 - (t : ℤ), fun _ => 1, ?_, fun _ => by simp, fun x => ?_⟩
    · rw [abs_le]; omega
    · simp only [one_mul, sum_bitInt_eq_hammingWeight]
      rw [sgnInt_def]
      by_cases h : t ≤ hammingWeight x
      · rw [decide_eq_true h, decide_eq_true (by omega)]
      · rw [decide_eq_false h, decide_eq_false (by omega)]
  have hle_ltf : ∀ t : ℕ, t ≤ n →
      IsBoundedLTF (n + 1) (fun x : BitString n => decide (hammingWeight x ≤ t)) := by
    intro t ht
    refine ⟨(t : ℤ) + 1, fun _ => -1, ?_, fun _ => by simp, fun x => ?_⟩
    · rw [abs_le]; omega
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, sum_bitInt_eq_hammingWeight]
      rw [sgnInt_def]
      by_cases h : hammingWeight x ≤ t
      · rw [decide_eq_true h, decide_eq_true (by omega)]
      · rw [decide_eq_false h, decide_eq_false (by omega)]
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [L, List.mem_flatMap] at he
    obtain ⟨r, _, he⟩ := he
    dsimp only [layerEntries] at he
    split_ifs at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hge_ltf (n - r.1) (by omega)
      · exact hle_ltf r.1 (by omega)
    · simp only [List.mem_singleton] at he
      subst he
      exact hle_ltf r.1 (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hge_ltf (n + 1 - r.1) (by omega)
      · exact hle_ltf r.1 (by omega)
  · intro e he
    simp only [L, List.mem_flatMap] at he
    obtain ⟨r, _, he⟩ := he
    dsimp only [layerEntries] at he
    split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl <;> rfl
  · intro x
    have hhw_le : hammingWeight x ≤ n := by
      calc hammingWeight x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le ..
        _ = n := by simp
    have heval_layer : ∀ r : Fin m,
        (∃ e ∈ layerEntries r, e.query x = e.trigger) ↔
          hammingWeight x ≤ r.1 ∨
            (if n % 2 = 0 then n - r.1 ≤ hammingWeight x
             else r.1 ≠ 0 ∧ n + 1 - r.1 ≤ hammingWeight x) := by
      intro r
      dsimp only [layerEntries]
      split_ifs with hev hr0
      · constructor
        · rintro ⟨e, he, hfe⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (of_decide_eq_true hfe)
          · exact Or.inl (of_decide_eq_true hfe)
        · rintro (h | h)
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true h⟩
          · exact ⟨_, List.mem_cons_self, decide_eq_true h⟩
      · simp only [List.mem_singleton, exists_eq_left, decide_eq_true_eq, hr0, ne_eq,
          not_true_eq_false, false_and, or_false]
      · constructor
        · rintro ⟨e, he, hfe⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr ⟨hr0, of_decide_eq_true hfe⟩
          · exact Or.inl (of_decide_eq_true hfe)
        · rintro (h | ⟨_, h⟩)
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true h⟩
          · exact ⟨_, List.mem_cons_self, decide_eq_true h⟩
    have hlayer_out : ∀ r : Fin m, ∀ e ∈ layerEntries r, e.output = decide (r.1 % 2 = 1) := by
      intro r e he
      dsimp only [layerEntries] at he
      split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
        rcases he with rfl | rfl <;> rfl
    have heval_scan : ∀ (rs : List (Fin m)),
        DecisionList.evalList (rs.flatMap layerEntries) L.default x =
        match rs.find? (fun r => (layerEntries r).any fun e => decide (e.query x = e.trigger)) with
        | none => L.default
        | some r => decide (r.1 % 2 = 1) := by
      intro rs
      induction rs with
      | nil => rfl
      | cons r rest ih =>
        simp only [List.flatMap_cons, DecisionList.evalList_append, List.find?_cons]
        by_cases hf : ∃ e ∈ layerEntries r, e.query x = e.trigger
        · have hany : ((layerEntries r).any fun e => decide (e.query x = e.trigger)) = true := by
            obtain ⟨e, he, hfe⟩ := hf
            exact List.any_eq_true.mpr ⟨e, he, decide_eq_true hfe⟩
          rw [hany]
          exact DecisionList.evalList_eq_of_const_output (hlayer_out r) hf
        · have hany : ((layerEntries r).any fun e => decide (e.query x = e.trigger)) = false := by
            rw [List.any_eq_false]
            intro e he hdec
            exact hf ⟨e, he, of_decide_eq_true hdec⟩
          rw [hany, DecisionList.evalList_eq_default_of_not_firesAny]
          · exact ih
          · intro e he hfe; exact hf ⟨e, he, hfe⟩
    change DecisionList.evalList ((List.finRange m).flatMap layerEntries) L.default x = _
    rw [heval_scan (List.finRange m)]
    cases hfind : (List.finRange m).find?
        (fun r => (layerEntries r).any fun e => decide (e.query x = e.trigger)) with
    | none =>
      have hnone : ∀ r : Fin m, ¬ (∃ e ∈ layerEntries r, e.query x = e.trigger) := by
        intro r ⟨e, he, hfe⟩
        have hnot := List.find?_eq_none.mp hfind r (List.mem_finRange r)
        have hany : ((layerEntries r).any fun e => decide (e.query x = e.trigger)) = true :=
          List.any_eq_true.mpr ⟨e, he, decide_eq_true hfe⟩
        rw [hany] at hnot
        simp at hnot
      have hhw_eq : hammingWeight x = m := by
        have hge : m ≤ hammingWeight x := by
          by_contra hlt
          push Not at hlt
          have h1 := hnone ⟨hammingWeight x, hlt⟩
          rw [heval_layer] at h1
          exact h1 (Or.inl (le_refl _))
        have hle : hammingWeight x ≤ m := by
          by_contra hgt
          push Not at hgt
          by_cases hev : n % 2 = 0
          · have hlt : n - hammingWeight x < m := by omega
            have h1 := hnone ⟨n - hammingWeight x, hlt⟩
            rw [heval_layer] at h1
            simp only [hev, ↓reduceIte] at h1
            exact h1 (Or.inr (by omega))
          · have hlt : n + 1 - hammingWeight x < m := by omega
            have h1 := hnone ⟨n + 1 - hammingWeight x, hlt⟩
            rw [heval_layer] at h1
            simp only [hev, ↓reduceIte] at h1
            exact h1 (Or.inr ⟨by omega, by omega⟩)
        omega
      simp [L, xorFn_eq_hammingWeight, hhw_eq]
    | some r =>
      obtain ⟨hany, idx, hidx_lt, hidx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hf_r : ∃ e ∈ layerEntries r, e.query x = e.trigger := by
        obtain ⟨e, he, hdec⟩ := List.any_eq_true.mp hany
        exact ⟨e, he, of_decide_eq_true hdec⟩
      rw [heval_layer r] at hf_r
      have hnot_prev : ∀ (j : ℕ) (hj : j < r.1),
          ¬ (∃ e ∈ layerEntries ⟨j, lt_trans hj r.2⟩, e.query x = e.trigger) := by
        intro j hj ⟨e, he, hfe⟩
        have hj_idx : j < idx := by
          have hval := congrArg Fin.val hidx_eq
          simp only [List.getElem_finRange, Fin.val_cast] at hval
          omega
        have hp := hprev j hj_idx
        have hget : (List.finRange m)[j] = ⟨j, lt_trans hj r.2⟩ := by simp
        rw [hget] at hp
        have htrue : ((layerEntries ⟨j, lt_trans hj r.2⟩).any fun e =>
            decide (e.query x = e.trigger)) = true :=
          List.any_eq_true.mpr ⟨e, he, decide_eq_true hfe⟩
        rw [htrue] at hp
        simp at hp
      have hpar : hammingWeight x % 2 = r.1 % 2 := by
        rcases hf_r with hle | hhi
        · have hge : r.1 ≤ hammingWeight x := by
            by_contra hlt
            push Not at hlt
            have h1 := hnot_prev (hammingWeight x) hlt
            rw [heval_layer] at h1
            exact h1 (Or.inl (le_refl _))
          have heq : hammingWeight x = r.1 := by omega
          rw [heq]
        · split_ifs at hhi with hev
          · have hle : hammingWeight x ≤ n - r.1 := by
              by_contra hgt
              push Not at hgt
              have hlt : n - hammingWeight x < r.1 := by omega
              have h1 := hnot_prev (n - hammingWeight x) hlt
              rw [heval_layer] at h1
              simp only [hev, ↓reduceIte] at h1
              exact h1 (Or.inr (by omega))
            have heq : hammingWeight x = n - r.1 := by omega
            omega
          · obtain ⟨hrne, hge⟩ := hhi
            have hle : hammingWeight x ≤ n + 1 - r.1 := by
              by_contra hgt
              push Not at hgt
              have hlt : n + 1 - hammingWeight x < r.1 := by omega
              have h1 := hnot_prev (n + 1 - hammingWeight x) hlt
              rw [heval_layer] at h1
              simp only [hev, ↓reduceIte] at h1
              exact h1 (Or.inr ⟨by omega, by omega⟩)
            have heq : hammingWeight x = n + 1 - r.1 := by omega
            omega
      simp [xorFn_eq_hammingWeight, hpar]
  · have hlen_le : ∀ r : Fin m, (layerEntries r).length ≤ 2 := by
      intro r; dsimp only [layerEntries]; split_ifs <;> simp
    have hsum : ((List.finRange m).flatMap layerEntries).length ≤ 2 * m := by
      rw [List.length_flatMap]
      have h1 : ∀ rs : List (Fin m),
          (rs.map fun r => (layerEntries r).length).sum ≤ 2 * rs.length := by
        intro rs
        induction rs with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := hlen_le r
          omega
      simpa using h1 (List.finRange m)
    by_cases hev : n % 2 = 0
    · simp only [L, DecisionList.size_eq_length]
      omega
    · by_cases hm0 : m = 0
      · simp only [L, DecisionList.size_eq_length]
        omega
      · have hlen0 : (layerEntries ⟨0, Nat.pos_of_ne_zero hm0⟩).length = 1 := by
          simp [layerEntries, hev]
        have hsum_odd : ((List.finRange m).flatMap layerEntries).length ≤ 2 * m - 1 := by
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hfr : List.finRange m = ⟨0, Nat.pos_of_ne_zero hm0⟩ ::
              (List.finRange m').map (fun j : Fin m' => ⟨j.1 + 1, by omega⟩) := by
            apply List.ext_getElem
            · simp [hm']
            · intro i hi1 hi2
              cases i with
              | zero => simp
              | succ i => simp
          rw [hfr, List.flatMap_cons, List.length_append, hlen0, List.length_flatMap]
          have h1 : ∀ rs : List (Fin m),
              (rs.map fun r => (layerEntries r).length).sum ≤ 2 * rs.length := by
            intro rs
            induction rs with
            | nil => simp
            | cons r rs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have := hlen_le r
              omega
          have h2 := h1 ((List.finRange m').map fun j : Fin m' => ⟨j.1 + 1, by omega⟩)
          simp only [List.length_map, List.length_finRange] at h2
          omega
        simp only [L, DecisionList.size_eq_length]
        omega
  · have hlayer_ne : ∀ r : Fin m, layerEntries r ≠ [] := by
      intro r; dsimp only [layerEntries]; split_ifs <;> simp
    have hlayer_out : ∀ r : Fin m, ∀ e ∈ layerEntries r, e.output = decide (r.1 % 2 = 1) := by
      intro r e he
      dsimp only [layerEntries] at he
      split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
        rcases he with rfl | rfl <;> rfl
    have hcollapse : ∀ (rs : List (Fin m)),
        DecisionList.countAlternations ((rs.flatMap layerEntries).map (·.output) ++ [L.default]) =
        DecisionList.countAlternations (rs.map (fun r => decide (r.1 % 2 = 1)) ++ [L.default]) := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons,
          List.cons_append]
        have hmap : (layerEntries r).map (·.output) =
            List.replicate (layerEntries r).length (decide (r.1 % 2 = 1)) := by
          apply List.eq_replicate_iff.mpr
          refine ⟨List.length_map .., fun b hb => ?_⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
          exact hlayer_out r e he
        have hpos : 0 < (layerEntries r).length := List.length_pos_of_ne_nil (hlayer_ne r)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hmap, hk, countAlternations_replicate_append']
        cases h1 : (rs.flatMap layerEntries).map (·.output) ++ [L.default] with
        | nil => simp at h1
        | cons a as =>
          cases h2 : rs.map (fun r => decide (r.1 % 2 = 1)) ++ [L.default] with
          | nil => simp at h2
          | cons c cs =>
            have hac : a = c := by
              cases rs with
              | nil =>
                simp only [List.flatMap_nil, List.map_nil, List.nil_append] at h1 h2
                rw [h1] at h2
                exact (List.cons.inj h2).1
              | cons r' rs' =>
                simp only [List.map_cons, List.cons_append] at h2
                have hc : c = decide (r'.1 % 2 = 1) := (List.cons.inj h2).1.symm
                cases hr' : layerEntries r' with
                | nil => exact absurd hr' (hlayer_ne r')
                | cons e0 es0 =>
                  simp only [List.flatMap_cons, hr', List.map_append, List.map_cons,
                    List.cons_append] at h1
                  have ha : a = e0.output := (List.cons.inj h1).1.symm
                  rw [ha, hc]
                  exact hlayer_out r' e0 (by rw [hr']; simp)
            subst hac
            rw [h1, h2] at ih
            simp only [DecisionList.countAlternations_cons_cons, ih]
    rw [DecisionList.altDepth_eq, DecisionList.outputs_eq, hcollapse (List.finRange m)]
    have hle := DecisionList.countAlternations_le_length_sub_one
      ((List.finRange m).map (fun r => decide (r.1 % 2 = 1)) ++ [L.default])
    simpa [m] using hle

/-- Flip bit `j` of a `BitString n`. -/
private def flipBit {n : ℕ} (x : BitString n) (j : Fin n) : BitString n :=
  Function.update x j !(x j)

private theorem xorFn_flipBit {n : ℕ} (x : BitString n) (j : Fin n) :
    xorFn (flipBit x j) = !(xorFn x) := by
  have hcard : hammingWeight (flipBit x j) =
      if x j = true then hammingWeight x - 1 else hammingWeight x + 1 := by
    unfold hammingWeight
    cases hxj : x j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hset : (Finset.univ.filter fun i : Fin n => flipBit x j i = true) =
          insert j (Finset.univ.filter fun i : Fin n => x i = true) := by
        ext i
        by_cases hi : i = j
        · subst hi; simp [flipBit, hxj]
        · rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
          simp [flipBit, hi]
      have hnot : j ∉ Finset.univ.filter (fun i : Fin n => x i = true) := by simp [hxj]
      rw [hset, Finset.card_insert_of_notMem hnot]
    · simp only [↓reduceIte]
      have hset : (Finset.univ.filter fun i : Fin n => x i = true) =
          insert j (Finset.univ.filter fun i : Fin n => flipBit x j i = true) := by
        ext i
        by_cases hi : i = j
        · subst hi; simp [flipBit, hxj]
        · rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
          simp [flipBit, hi]
      have hnot : j ∉ Finset.univ.filter (fun i : Fin n => flipBit x j i = true) := by
        simp [flipBit, hxj]
      rw [hset, Finset.card_insert_of_notMem hnot]
      omega
  have hpos : x j = true → 1 ≤ hammingWeight x := by
    intro h
    unfold hammingWeight
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
  simp only [xorFn_eq_hammingWeight, hcard]
  cases hxj : x j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hpar : hammingWeight x % 2 = 1
    · simp [hpar, show (hammingWeight x + 1) % 2 ≠ 1 by omega]
    · simp [hpar, show (hammingWeight x + 1) % 2 = 1 by omega]
  · simp only [↓reduceIte]
    have h1 := hpos hxj
    by_cases hpar : hammingWeight x % 2 = 1
    · simp [hpar, show (hammingWeight x - 1) % 2 ≠ 1 by omega]
    · simp [hpar, show (hammingWeight x - 1) % 2 = 1 by omega]

private def hammingDist {n : ℕ} (x y : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

private theorem hammingDist_self {n : ℕ} (x : BitString n) : hammingDist x x = 0 := by
  simp [hammingDist]

private theorem hammingDist_flipBit_le {n : ℕ} (a g : BitString n) (j : Fin n) :
    hammingDist a g ≤ hammingDist (flipBit a j) g + 1 := by
  have hsub : (Finset.univ.filter fun i : Fin n => a i ≠ g i) ⊆
      insert j (Finset.univ.filter fun i : Fin n => flipBit a j i ≠ g i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hij : i = j
    · subst hij; exact Finset.mem_insert_self ..
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa [flipBit, hij] using hi⟩
  calc hammingDist a g
      ≤ (insert j (Finset.univ.filter fun i : Fin n => flipBit a j i ≠ g i)).card :=
        Finset.card_le_card hsub
    _ ≤ hammingDist (flipBit a j) g + 1 := Finset.card_insert_le ..

private theorem card_hammingBall {n : ℕ} (g : BitString n) (k : ℕ) :
    (Finset.univ.filter fun x : BitString n => hammingDist x g < k).card =
      ∑ j ∈ Finset.range k, n.choose j := by
  classical
  have hpart : (Finset.univ.filter fun x : BitString n => hammingDist x g < k) =
      (Finset.range k).biUnion fun j =>
        Finset.univ.filter fun x : BitString n => hammingDist x g = j := by
    ext x
    simp [Finset.mem_biUnion, Finset.mem_range]
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    let φ : {x : BitString n // hammingDist x g = j} →
        {S : Finset (Fin n) // S.card = j} :=
      fun x => ⟨Finset.univ.filter fun i : Fin n => x.1 i ≠ g i, x.2⟩
    have hbij : Function.Bijective φ := by
      constructor
      · intro x₁ x₂ heq
        have hS : (Finset.univ.filter fun i : Fin n => x₁.1 i ≠ g i) =
            Finset.univ.filter fun i : Fin n => x₂.1 i ≠ g i := congrArg Subtype.val heq
        apply Subtype.ext
        funext i
        have hi : (x₁.1 i ≠ g i) ↔ (x₂.1 i ≠ g i) := by
          have := Finset.ext_iff.mp hS i
          simpa using this
        cases hx1 : x₁.1 i <;> cases hx2 : x₂.1 i <;> cases hg : g i <;> simp_all
      · intro S
        let x : BitString n := fun i => if i ∈ S.1 then !(g i) else g i
        have hfilt : (Finset.univ.filter fun i : Fin n => x i ≠ g i) = S.1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
          by_cases hi : i ∈ S.1
          · simp [hi]
          · simp [hi]
        refine ⟨⟨x, by simpa [hammingDist, hfilt] using S.2⟩, Subtype.ext hfilt⟩
    have hc := Fintype.card_of_bijective hbij
    simp only [Fintype.card_subtype] at hc
    have hpowset : (Finset.univ.filter fun S : Finset (Fin n) => S.card = j) =
        Finset.powersetCard j Finset.univ := by
      ext S
      simp [Finset.mem_powersetCard]
    have hch : (Finset.univ.filter fun S : Finset (Fin n) => S.card = j).card = n.choose j := by
      rw [hpowset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hc, hch]
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- **Theorem 29 (combinatorial ball bound)**: Any `LDL` computing `XOR_n` (`n ≥ 1`) satisfies
`2 ^ (n - 1) ≤ L.size * ∑ j ∈ Finset.range L.altDepth, n.choose j`. -/
theorem xor_ldl_size_lower_bound_exact {n : ℕ} (hn : 1 ≤ n)
    (L : DecisionList (BitString n)) (hLTF : L.UsesClass IsLTF) (hcomp : L.Computes xorFn) :
    2 ^ (n - 1) ≤ L.size * ∑ j ∈ Finset.range L.altDepth, n.choose j := by
  classical
  let M : DecisionList (BitString n) := L.trim
  have hM_LTF : M.UsesClass IsLTF := L.trim_usesClass hLTF
  have hM_comp : M.Computes xorFn := fun x => (L.trim_eval x).trans (hcomp x)
  have hM_sz : M.size ≤ L.size := L.trim_size_le
  have hM_depth : M.altDepth = L.altDepth := L.trim_altDepth
  let layerOf (i : Fin M.entries.length) : ℕ :=
    DecisionList.countAlternations ((M.entries.take (i.1 + 1)).map (·.output))
  have hlayer_lt : ∀ i : Fin M.entries.length, layerOf i < M.altDepth := by
    intro i
    have hsplit : ∀ (u v : List Bool), u ≠ [] → v ≠ [] →
        DecisionList.countAlternations u + DecisionList.countAlternations v ≤
          DecisionList.countAlternations (u ++ v) := by
      intro u v hu hv
      induction u with
      | nil => exact absurd rfl hu
      | cons a us ih =>
        cases us with
        | nil =>
          cases v with
          | nil => exact absurd rfl hv
          | cons b bs =>
            simp only [List.singleton_append, DecisionList.countAlternations_singleton,
              DecisionList.countAlternations_cons_cons]
            split_ifs <;> omega
        | cons a' us' =>
          have ih' := ih (List.cons_ne_nil a' us')
          simp only [List.cons_append, DecisionList.countAlternations_cons_cons] at ih' ⊢
          split_ifs <;> omega
    have hne_u : (M.entries.take (i.1 + 1)).map (·.output) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_map, List.length_take]; have := i.2; omega)
    have hne_v : (M.entries.drop (i.1 + 1)).map (·.output) ++ [M.default] ≠ [] := by simp
    have happ : M.outputs =
        (M.entries.take (i.1 + 1)).map (·.output) ++
          ((M.entries.drop (i.1 + 1)).map (·.output) ++ [M.default]) := by
      rw [DecisionList.outputs_eq, ← List.append_assoc, ← List.map_append, List.take_append_drop]
    have hneM : M.entries ≠ [] :=
      List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le i.1) i.2)
    have hdrop_cases : M.entries.drop (i.1 + 1) = [] ∨
        1 ≤ DecisionList.countAlternations
          ((M.entries.drop (i.1 + 1)).map (·.output) ++ [M.default]) := by
      cases hdrop : M.entries.drop (i.1 + 1) with
      | nil => exact Or.inl rfl
      | cons e' es' =>
        right
        have hlast_ne := L.trim_last_output_ne_default hneM
        have hlast_eq : (e' :: es').getLast (List.cons_ne_nil _ _) = M.entries.getLast hneM := by
          have happ' : M.entries = M.entries.take (i.1 + 1) ++ (e' :: es') := by
            rw [← hdrop, List.take_append_drop]
          calc (e' :: es').getLast (List.cons_ne_nil _ _)
              = (M.entries.take (i.1 + 1) ++ (e' :: es')).getLast (by rw [← happ']; exact hneM) :=
                (List.getLast_append_of_ne_nil _ _).symm
            _ = M.entries.getLast hneM := by congr 1; exact happ'.symm
        have hpos_alt : ∀ (l : List Bool) (d : Bool) (hl : l ≠ []),
            l.getLast hl ≠ d → 1 ≤ DecisionList.countAlternations (l ++ [d]) := by
          intro l d hl hne
          induction l with
          | nil => exact absurd rfl hl
          | cons b bs ih =>
            cases bs with
            | nil =>
              simp only [List.getLast_singleton] at hne
              simp [DecisionList.countAlternations_cons_cons,
                DecisionList.countAlternations_singleton, hne]
            | cons b' bs' =>
              have ih' := ih (List.cons_ne_nil b' bs') (by simpa using hne)
              simp only [List.cons_append, DecisionList.countAlternations_cons_cons] at ih' ⊢
              split_ifs <;> omega
        refine hpos_alt ((e' :: es').map (·.output)) M.default (by simp) ?_
        rw [List.getLast_map (by simp), hlast_eq]
        exact hlast_ne
    rcases hdrop_cases with hnil | h1
    · have hlen_drop : (M.entries.drop (i.1 + 1)).length = 0 := by rw [hnil]; rfl
      rw [List.length_drop] at hlen_drop
      have hlast_ne := L.trim_last_output_ne_default hneM
      have hne_def : (M.entries.get i).output ≠ M.default := by
        have heq : M.entries.get i = M.entries.getLast hneM := by
          rw [List.get_eq_getElem, List.getLast_eq_getElem]
          congr 1; omega
        rw [heq]; exact hlast_ne
      rw [hnil, List.map_nil, List.nil_append] at happ
      have hstep : ∀ (l : List Bool) (d : Bool) (hl : l ≠ []),
          l.getLast hl ≠ d →
          DecisionList.countAlternations l + 1 = DecisionList.countAlternations (l ++ [d]) := by
        intro l d hl hne
        induction l with
        | nil => exact absurd rfl hl
        | cons b bs ih =>
          cases bs with
          | nil =>
            simp only [List.getLast_singleton] at hne
            simp [DecisionList.countAlternations_cons_cons,
              DecisionList.countAlternations_singleton, hne]
          | cons b' bs' =>
            have ih' := ih (List.cons_ne_nil b' bs') (by simpa using hne)
            simp only [List.cons_append, DecisionList.countAlternations_cons_cons] at ih' ⊢
            split_ifs <;> omega
      have hlast_take : ((M.entries.take (i.1 + 1)).map (·.output)).getLast hne_u =
          (M.entries.get i).output := by
        rw [List.getLast_map (by intro h; apply hne_u; simp [h])]
        simp only [List.getLast_eq_getElem, List.length_take,
          Nat.min_eq_left (by omega : i.1 + 1 ≤ M.entries.length),
          List.getElem_take, List.get_eq_getElem, Nat.add_sub_cancel]
      have heq := hstep ((M.entries.take (i.1 + 1)).map (·.output)) M.default hne_u
        (by rw [hlast_take]; exact hne_def)
      change layerOf i < DecisionList.countAlternations M.outputs
      rw [happ, ← heq]
      dsimp only [layerOf]
      omega
    · have hle := hsplit _ _ hne_u hne_v
      rw [← happ] at hle
      change layerOf i < DecisionList.countAlternations M.outputs
      dsimp only [layerOf]
      omega
  have hlayer_strict : ∀ (j i : Fin M.entries.length), j.1 < i.1 →
      (M.entries.get j).output ≠ (M.entries.get i).output → layerOf j < layerOf i := by
    intro j i hji hout_ne
    have hsplit : M.entries.take (i.1 + 1) =
        M.entries.take (j.1 + 1) ++ (M.entries.take (i.1 + 1)).drop (j.1 + 1) :=
      (List.take_append_drop (j.1 + 1) (M.entries.take (i.1 + 1))).symm.trans (by
        rw [List.take_take, Nat.min_eq_left (by omega)])
    have hcount_lt : ∀ (u v : List Bool) (hu : u ≠ []) (hv : v ≠ []),
        u.getLast hu ≠ v.getLast hv →
        DecisionList.countAlternations u < DecisionList.countAlternations (u ++ v) := by
      intro u v hu hv hne
      induction u with
      | nil => exact absurd rfl hu
      | cons a us ih =>
        cases us with
        | nil =>
          simp only [List.getLast_singleton] at hne
          have h1 : ∀ (a : Bool) (w : List Bool) (hw : w ≠ []), a ≠ w.getLast hw →
              1 ≤ DecisionList.countAlternations (a :: w) := by
            intro a w hw hne'
            induction w generalizing a with
            | nil => exact absurd rfl hw
            | cons b bs ihw =>
              cases bs with
              | nil =>
                simp only [List.getLast_singleton] at hne'
                simp [DecisionList.countAlternations_cons_cons,
                  DecisionList.countAlternations_singleton, hne']
              | cons b' bs' =>
                simp only [DecisionList.countAlternations_cons_cons] at ihw ⊢
                by_cases hab : a = b
                · subst hab
                  have := ihw a (List.cons_ne_nil b' bs') (by simpa using hne')
                  simp only [ne_self_iff_false, ↓reduceIte, zero_add]
                  exact this
                · simp [hab]
          have hpos := h1 a v hv hne
          simp only [List.singleton_append, DecisionList.countAlternations_singleton]
          omega
        | cons a' us' =>
          have ih' := ih (List.cons_ne_nil a' us') (by simpa using hne)
          simp only [List.cons_append, DecisionList.countAlternations_cons_cons] at ih' ⊢
          split_ifs <;> omega
    have hne_u : (M.entries.take (j.1 + 1)).map (·.output) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_map, List.length_take]; have := j.2; omega)
    have hne_v : ((M.entries.take (i.1 + 1)).drop (j.1 + 1)).map (·.output) ≠ [] :=
      List.ne_nil_of_length_pos (by simp; omega)
    have hlast_u : ((M.entries.take (j.1 + 1)).map (·.output)).getLast hne_u =
        (M.entries.get j).output := by
      rw [List.getLast_map (by intro h; apply hne_u; simp [h])]
      simp only [List.getLast_eq_getElem, List.length_take,
        Nat.min_eq_left (by omega : j.1 + 1 ≤ M.entries.length), List.getElem_take,
        List.get_eq_getElem, Nat.add_sub_cancel]
    have hlast_v : (((M.entries.take (i.1 + 1)).drop (j.1 + 1)).map (·.output)).getLast hne_v =
        (M.entries.get i).output := by
      rw [List.getLast_map (by intro h; apply hne_v; simp [h])]
      simp only [List.getLast_eq_getElem, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : i.1 + 1 ≤ M.entries.length), List.getElem_drop,
        List.getElem_take, List.get_eq_getElem]
      congr 2; omega
    dsimp only [layerOf]
    rw [hsplit, List.map_append]
    exact hcount_lt _ _ hne_u hne_v (by rw [hlast_u, hlast_v]; exact hout_ne)
  let IsGen (i : Fin M.entries.length) (a : BitString n) : Prop :=
    M.CoversAt i a ∧
      ∀ d : Fin n, ∀ j : Fin M.entries.length, j.1 < i.1 → ¬ M.CoversAt j (flipBit a d)
  have hgen_unique : ∀ (i : Fin M.entries.length) (a b : BitString n),
      IsGen i a → M.CoversAt i b → b = a := by
    intro i a b ⟨hcov_a, hno_nb⟩ hcov_b
    have hltf_fire :
        IsLTF (fun x => decide ((M.entries.get i).query x = (M.entries.get i).trigger)) := by
      have hq := hM_LTF _ (List.get_mem _ i)
      cases htr : (M.entries.get i).trigger
      · simpa [htr] using hq.not
      · simpa [htr] using hq
    obtain ⟨w₀, w, hqw⟩ := hltf_fire
    let val (x : BitString n) : ℤ := w₀ + ∑ k : Fin n, w k * bitInt (x k)
    have hfire_iff : ∀ x, (M.entries.get i).query x = (M.entries.get i).trigger ↔ 0 < val x := by
      intro x
      have hx := hqw x
      dsimp only at hx
      rw [sgnInt_def] at hx
      by_cases hf : (M.entries.get i).query x = (M.entries.get i).trigger
      · rw [decide_eq_true hf] at hx
        exact ⟨fun _ => of_decide_eq_true hx.symm, fun _ => hf⟩
      · rw [decide_eq_false hf] at hx
        exact ⟨fun h => absurd h hf, fun h => absurd (decide_eq_true h) (by rw [← hx]; decide)⟩
    have hval_a : 0 < val a := (hfire_iff a).mp hcov_a.1
    have hval_b : 0 < val b := (hfire_iff b).mp hcov_b.1
    have hval_nb : ∀ d : Fin n, val (flipBit a d) ≤ 0 := by
      intro d
      by_contra hpos
      push Not at hpos
      have hfire_nb : (M.entries.get i).query (flipBit a d) = (M.entries.get i).trigger :=
        (hfire_iff (flipBit a d)).mpr hpos
      have hcov_nb : M.CoversAt i (flipBit a d) := by
        refine ⟨hfire_nb, ?_⟩
        intro j hji hfj
        have hex : ∃ m, ∃ hm : m < i.1,
            (M.entries.get ⟨m, lt_trans hm i.2⟩).query (flipBit a d) =
              (M.entries.get ⟨m, lt_trans hm i.2⟩).trigger :=
          ⟨j.1, hji, hfj⟩
        let m₀ := Nat.find hex
        have hm₀ := Nat.find_spec hex
        have hcov₀ : M.CoversAt ⟨m₀, lt_trans hm₀.1 i.2⟩ (flipBit a d) := by
          refine ⟨hm₀.2, fun j' hj' hfj' => ?_⟩
          exact Nat.find_min hex hj' ⟨lt_trans hj' hm₀.1, hfj'⟩
        exact hno_nb d ⟨m₀, lt_trans hm₀.1 i.2⟩ hm₀.1 hcov₀
      have h1 : xorFn (flipBit a d) = (M.entries.get i).output := by
        rw [← hM_comp (flipBit a d), M.eval_eq_output_of_coversAt hcov_nb]
      have h2 : xorFn a = (M.entries.get i).output := by
        rw [← hM_comp a, M.eval_eq_output_of_coversAt hcov_a]
      rw [xorFn_flipBit, h2] at h1
      cases (M.entries.get i).output <;> simp at h1
    have hw_sign : ∀ d : Fin n, (a d = true → 0 < w d) ∧ (a d = false → w d < 0) := by
      intro d
      have hdiff : val a - val (flipBit a d) = w d * (bitInt (a d) - bitInt (!(a d))) := by
        dsimp only [val]
        have hsub : (∑ k : Fin n, w k * bitInt (a k)) -
            (∑ k : Fin n, w k * bitInt (flipBit a d k)) =
            ∑ k : Fin n, w k * (bitInt (a k) - bitInt (flipBit a d k)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        have hsing : ∑ k : Fin n, w k * (bitInt (a k) - bitInt (flipBit a d k)) =
            w d * (bitInt (a d) - bitInt (!(a d))) := by
          rw [Finset.sum_eq_single d]
          · simp [flipBit]
          · intro k _ hkd; simp [flipBit, Function.update_of_ne hkd]
          · intro hd; exact absurd (Finset.mem_univ d) hd
        linarith
      have hpos_d : 0 < val a - val (flipBit a d) := by linarith [hval_nb d]
      rw [hdiff] at hpos_d
      constructor
      · intro h; simp [h, bitInt_eq_ite] at hpos_d; omega
      · intro h; simp [h, bitInt_eq_ite] at hpos_d; omega
    by_contra hne
    have hex_d : ∃ d : Fin n, b d ≠ a d := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨d₀, hd₀⟩ := hex_d
    have hle : val b ≤ val (flipBit a d₀) := by
      dsimp only [val]
      refine add_le_add (le_refl w₀) (Finset.sum_le_sum fun k _ => ?_)
      by_cases hk : k = d₀
      · subst hk
        have hbeq : b k = !(a k) := by
          cases ha : a k <;> cases hb : b k <;> simp_all
        simp [flipBit, hbeq]
      · simp only [flipBit, Function.update_of_ne hk]
        cases ha : a k
        · have hwneg : w k < 0 := (hw_sign k).2 ha
          have hbn : 0 ≤ bitInt (b k) := bitInt_nonneg (b k)
          simp only [bitInt_false, mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hwneg) hbn
        · have hwpos : 0 < w k := (hw_sign k).1 ha
          have hbl : bitInt (b k) ≤ 1 := bitInt_le_one (b k)
          simp only [bitInt_true, mul_one]
          exact mul_le_of_le_one_right (le_of_lt hwpos) hbl
    linarith [hval_nb d₀]
  have hdist_ind : ∀ r : ℕ, ∀ (i : Fin M.entries.length) (a : BitString n),
      layerOf i ≤ r → M.CoversAt i a →
      ∃ j : Fin M.entries.length, ∃ g : BitString n, IsGen j g ∧ hammingDist a g ≤ r := by
    intro r
    induction r with
    | zero =>
      intro i a hlay hcov
      refine ⟨i, a, ⟨hcov, fun d j hji hcov_nb => ?_⟩, by simp [hammingDist_self]⟩
      have hout_ne : (M.entries.get j).output ≠ (M.entries.get i).output := by
        have h1 : xorFn (flipBit a d) = (M.entries.get j).output := by
          rw [← hM_comp (flipBit a d), M.eval_eq_output_of_coversAt hcov_nb]
        have h2 : xorFn a = (M.entries.get i).output := by
          rw [← hM_comp a, M.eval_eq_output_of_coversAt hcov]
        rw [← h1, ← h2, xorFn_flipBit]
        cases xorFn a <;> decide
      have hlt := hlayer_strict j i hji hout_ne
      omega
    | succ r ih =>
      intro i a hlay hcov
      by_cases hgen : IsGen i a
      · exact ⟨i, a, hgen, by simp [hammingDist_self]⟩
      · simp only [IsGen, hcov, true_and, not_forall, not_not] at hgen
        obtain ⟨d, j, hji, hcov_nb⟩ := hgen
        have hout_ne : (M.entries.get j).output ≠ (M.entries.get i).output := by
          have h1 : xorFn (flipBit a d) = (M.entries.get j).output := by
            rw [← hM_comp (flipBit a d), M.eval_eq_output_of_coversAt hcov_nb]
          have h2 : xorFn a = (M.entries.get i).output := by
            rw [← hM_comp a, M.eval_eq_output_of_coversAt hcov]
          rw [← h1, ← h2, xorFn_flipBit]
          cases xorFn a <;> decide
        have hlt := hlayer_strict j i hji hout_ne
        obtain ⟨j', g, hgen', hdist'⟩ := ih j (flipBit a d) (by omega) hcov_nb
        exact ⟨j', g, hgen', (hammingDist_flipBit_le a g d).trans (Nat.add_le_add_right hdist' 1)⟩
  let genSet : Finset (Fin M.entries.length) :=
    Finset.univ.filter fun j : Fin M.entries.length => ∃ g : BitString n, IsGen j g
  let pickGen (j : Fin M.entries.length) : BitString n :=
    if h : ∃ g : BitString n, IsGen j g then h.choose else fun _ => false
  have hpick_eq : ∀ j g, IsGen j g → pickGen j = g := by
    intro j g hg
    have hex : ∃ g', IsGen j g' := ⟨g, hg⟩
    dsimp only [pickGen]
    simp only [hex, ↓reduceDIte]
    exact hgen_unique j g hex.choose hg hex.choose_spec.1
  let needCover : Finset (BitString n) :=
    Finset.univ.filter fun x : BitString n => xorFn x ≠ M.default
  have hneed_card : needCover.card = 2 ^ (n - 1) := by
    let j₀ : Fin n := ⟨0, by omega⟩
    let flip0 (x : BitString n) : BitString n := flipBit x j₀
    have hflip_inv : ∀ x, flip0 (flip0 x) = x := by
      intro x; funext k; simp only [flip0, flipBit]
      by_cases hk : k = j₀
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    let compSet : Finset (BitString n) :=
      Finset.univ.filter fun x : BitString n => xorFn x = M.default
    have hbij : needCover.card = compSet.card := by
      refine Finset.card_bij (fun x _ => flip0 x) ?_ ?_ ?_
      · intro x hx
        have hne := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [xorFn_flipBit]
        cases hx0 : xorFn x <;> cases hd : M.default <;> simp_all
      · intro x₁ _ x₂ _ heq
        have := congrArg flip0 heq
        simpa [hflip_inv] using this
      · intro y hy
        have heq := (Finset.mem_filter.mp hy).2
        refine ⟨flip0 y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv y⟩
        rw [xorFn_flipBit, heq]
        cases M.default <;> decide
    have hsum : needCover.card + compSet.card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : needCover ∪ compSet = Finset.univ := by
          ext x
          simp only [needCover, compSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          exact ne_or_eq (xorFn x) M.default
        rw [hunion, Finset.card_univ]
        simp [Fintype.card_bool]
      · rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hsub : needCover ⊆ genSet.biUnion fun j =>
      Finset.univ.filter fun x : BitString n => hammingDist x (pickGen j) < M.altDepth := by
    intro x hx
    have hne : xorFn x ≠ M.default := (Finset.mem_filter.mp hx).2
    rcases M.exists_coversAt_or_default x with ⟨i, hcov⟩ | ⟨_, hdef⟩
    · have hlt := hlayer_lt i
      obtain ⟨j, g, hgen, hdist⟩ := hdist_ind (layerOf i) i x (le_refl _) hcov
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, g, hgen⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rw [hpick_eq j g hgen]
      omega
    · exact absurd ((hM_comp x).symm.trans hdef) hne
  have hbound : 2 ^ (n - 1) ≤ M.size * ∑ j ∈ Finset.range M.altDepth, n.choose j := by
    calc 2 ^ (n - 1)
        = needCover.card := hneed_card.symm
      _ ≤ (genSet.biUnion fun j =>
            Finset.univ.filter fun x : BitString n =>
              hammingDist x (pickGen j) < M.altDepth).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ genSet,
            (Finset.univ.filter fun x : BitString n =>
              hammingDist x (pickGen j) < M.altDepth).card :=
          Finset.card_biUnion_le
      _ = ∑ _j ∈ genSet, ∑ k ∈ Finset.range M.altDepth, n.choose k :=
          Finset.sum_congr rfl fun j _ => card_hammingBall (pickGen j) M.altDepth
      _ = genSet.card * ∑ k ∈ Finset.range M.altDepth, n.choose k := by simp
      _ ≤ M.size * ∑ k ∈ Finset.range M.altDepth, n.choose k := by
          refine Nat.mul_le_mul_right _ ?_
          calc genSet.card ≤ Fintype.card (Fin M.entries.length) := Finset.card_le_univ _
            _ = M.size := by simp [DecisionList.size_eq_length]
  rw [hM_depth] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ hM_sz)

/-- **Theorem 29 (`2^Ω(n)` bound for `XOR_n`)**: For any `0 ≤ c < 1 / 2`, any `LDL` of alternation
depth at most `c * n` computing `XOR_n` (`n ≥ 1`) has size at least
`(1 / 2) * Real.exp (n * (Real.log 2 - Real.binEntropy c))`,
where `Real.log 2 - Real.binEntropy c > 0`. -/
theorem xor_ldl_size_lower_bound {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2)
    (L : DecisionList (BitString n)) (hLTF : L.UsesClass IsLTF) (hcomp : L.Computes xorFn)
    (hdepth : (L.altDepth : ℝ) ≤ c * (n : ℝ)) :
    (1 / 2 : ℝ) * Real.exp ((n : ℝ) * (Real.log 2 - Real.binEntropy c)) ≤ (L.size : ℝ) := by
  have hexact := xor_ldl_size_lower_bound_exact hn L hLTF hcomp
  have hk_pos : 1 ≤ L.altDepth := by
    by_contra hk0
    have h0 : L.altDepth = 0 := by omega
    rw [h0, Finset.range_zero, Finset.sum_empty, mul_zero] at hexact
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  have hr : ((L.altDepth - 1 : ℕ) : ℝ) ≤ c * (n : ℝ) := by
    have : ((L.altDepth - 1 : ℕ) : ℝ) = (L.altDepth : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    linarith
  have hent := Cslib.sum_choose_le_exp_mul_binEntropy (n := n) (r := L.altDepth - 1)
    (α := c) hc0 (le_of_lt hc) hr
  have hrange : L.altDepth - 1 + 1 = L.altDepth := by omega
  rw [hrange] at hent
  have hexactR : (2 : ℝ) ^ (n - 1) ≤
      (L.size : ℝ) * ∑ j ∈ Finset.range L.altDepth, (n.choose j : ℝ) := by
    have hcast : ((2 ^ (n - 1) : ℕ) : ℝ) ≤
        ((L.size * ∑ j ∈ Finset.range L.altDepth, n.choose j : ℕ) : ℝ) := by
      exact_mod_cast hexact
    push_cast at hcast
    exact hcast
  have hmul : (2 : ℝ) ^ (n - 1) ≤ (L.size : ℝ) * Real.exp ((n : ℝ) * Real.binEntropy c) :=
    hexactR.trans (mul_le_mul_of_nonneg_left hent (Nat.cast_nonneg _))
  have h2pow : (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) * Real.exp ((n : ℝ) * Real.log 2) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hexp : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
      rw [mul_comm, Real.exp_mul, Real.exp_log h2pos, Real.rpow_natCast]
    rw [hexp]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    ring
  rw [h2pow] at hmul
  have hexp_pos : 0 < Real.exp ((n : ℝ) * Real.binEntropy c) := Real.exp_pos _
  rw [mul_sub, Real.exp_sub]
  rw [mul_div_assoc', div_le_iff₀ hexp_pos]
  linarith

end XORBounds

section Lemma30

/-- **Lemma 30 (`Rect-DL₁`)**: Two-party parity `XOR(x, y) = XOR(x) ⊕ XOR(y)` is computable by an
all-true-trigger `Rect-DL` of size `2` and alternation depth at most `1`. -/
theorem xor_rectDL_one (n₁ n₂ : ℕ) :
    ∃ L : DecisionList (BitString n₁ × BitString n₂),
      L.UsesClass IsRect ∧ L.AllTriggersTrue ∧
      L.Computes (fun p => xorFn p.1 != xorFn p.2) ∧
      L.size = 2 ∧ L.altDepth ≤ 1 := by
  let q₁ (p : BitString n₁ × BitString n₂) : Bool := xorFn p.1 && !(xorFn p.2)
  let q₂ (p : BitString n₁ × BitString n₂) : Bool := !(xorFn p.1) && xorFn p.2
  let L : DecisionList (BitString n₁ × BitString n₂) :=
    ⟨[⟨q₁, true, true⟩, ⟨q₂, true, true⟩], false⟩
  refine ⟨L, ?_, ?_, ?_, rfl, ?_⟩
  · intro e he
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨{x | xorFn x = true}, {y | xorFn y = false}, fun p => ?_⟩
      cases xorFn p.1 <;> cases xorFn p.2 <;> simp [q₁]
    · refine ⟨{x | xorFn x = false}, {y | xorFn y = true}, fun p => ?_⟩
      cases xorFn p.1 <;> cases xorFn p.2 <;> simp [q₂]
  · intro e he
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · intro p
    cases h1 : xorFn p.1 <;> cases h2 : xorFn p.2 <;>
      simp [L, DecisionList.eval_eq_evalList, DecisionList.evalList_cons,
        DecisionList.evalList_nil, q₁, q₂, h1, h2]
  · simp [L, DecisionList.altDepth_eq, DecisionList.outputs_eq,
      DecisionList.countAlternations_cons_cons, DecisionList.countAlternations_singleton]

/-- **Lemma 30 (`ELDL₁`)**: `XOR_n` is computable by an all-true-trigger `ELDL` of size
`(n + 1) / 2` and alternation depth at most `1`. -/
theorem xor_eldl_one (n : ℕ) :
    ∃ L : DecisionList (BitString n),
      L.UsesClass IsELTF ∧ L.AllTriggersTrue ∧ L.Computes xorFn ∧
      L.size = (n + 1) / 2 ∧ L.altDepth ≤ 1 := by
  let m : ℕ := (n + 1) / 2
  let mkQ (k : Fin m) (x : BitString n) : Bool := decide (hammingWeight x = 2 * k.1 + 1)
  let L : DecisionList (BitString n) := ⟨(List.finRange m).map fun k => ⟨mkQ k, true, true⟩, false⟩
  have hout : ∀ e ∈ L.entries, e.output = true := by
    intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl
  refine ⟨L, ?_, ?_, ?_, by simp [L, DecisionList.size_eq_length, m], ?_⟩
  · intro e he
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
    refine ⟨-((2 * k.1 + 1 : ℕ) : ℤ), fun _ => 1, fun x => ?_⟩
    simp only [mkQ, one_mul, sum_bitInt_eq_hammingWeight]
    by_cases h : hammingWeight x = 2 * k.1 + 1
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  · intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl
  · intro x
    have hhw_le : hammingWeight x ≤ n := by
      calc hammingWeight x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le ..
        _ = n := by simp
    by_cases hodd : hammingWeight x % 2 = 1
    · let k : Fin m := ⟨hammingWeight x / 2, by dsimp [m]; omega⟩
      have hfire : ∃ e ∈ L.entries, e.query x = e.trigger :=
        ⟨⟨mkQ k, true, true⟩, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩,
          by simp [mkQ, k]; omega⟩
      rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_of_const_output hout hfire,
        xorFn_eq_hammingWeight, decide_eq_true hodd]
    · have hnone : ∀ e ∈ L.entries, e.query x ≠ e.trigger := by
        intro e he
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
        simp only [mkQ, ne_eq, decide_eq_true_eq]
        omega
      rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_default_of_not_firesAny hnone,
        xorFn_eq_hammingWeight, decide_eq_false hodd]
  · have hmap : L.entries.map (·.output) = List.replicate m true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp [L], fun b hb => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact hout e he
    rw [DecisionList.altDepth_eq, DecisionList.outputs_eq, hmap]
    cases m with
    | zero => simp [L, DecisionList.countAlternations_singleton]
    | succ m' =>
      rw [DecisionList.countAlternations_replicate_cons]
      simp [L, DecisionList.countAlternations_singleton]

end Lemma30

end Papers.lipics_icalp_2026_148
