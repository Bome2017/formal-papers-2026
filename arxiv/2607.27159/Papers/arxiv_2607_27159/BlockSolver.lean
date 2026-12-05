module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.BlockSolverSteps

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness and completeness of `blockListColorDecide`

This module completes the functional correctness proof of `blockListColorDecide`: under
`ValidBlockLayout k d inst m`, `blockListColorDecide k d inst m = true ↔ HasListColoringAdj k inst`.

## Main results

* `Papers.arxiv_2607_27159.blockListColorDecide_eq_true_iff`: exact soundness and completeness
  of the block-product upward-closed inclusion-exclusion list-coloring solver.
-/

public section

namespace Papers.arxiv_2607_27159

private theorem realBs_spec {k d : ℕ} (hd : 1 ≤ d) {inst : ListColorInstance} {m r : ℕ}
    (hnr : m * d + r = inst.G.n) {c : Fin k} {w0 : List (List Bool)}
    (hw0 : w0 ∈ cartProdR (List.replicate m (nonemptyPatterns d) ++
      List.replicate r [[false], [true]]))
    (hval : validDecodedSet d inst m c.val w0.flatten = true) :
    let realBs := ((List.range m).flatMap fun j =>
      let allowHead := (inst.lists.getD (j * d) []).getD c.val false
      (decodeBlock d allowHead ((w0.flatten.drop (j * d)).take d)).getD []) ++
        w0.flatten.drop (m * d)
    realBs.length = inst.G.n ∧
    (∀ j < m, ∃ real, decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
        (w0.getD j []) = some real ∧
      ∀ i < d, realBs.getD (j * d + i) false = real.getD i false) ∧
    (∀ s < r, realBs.getD (m * d + s) false = (w0.getD (m + s) []).getD 0 false) := by
  rw [validDecodedSet_eq] at hval
  dsimp only at hval
  have hok : ((List.range m).all fun j =>
      (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
        ((w0.flatten.drop (j * d)).take d)).isSome) = true := by
    cases h : ((List.range m).all fun j =>
      (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
        ((w0.flatten.drop (j * d)).take d)).isSome)
    · rw [h] at hval; simp at hval
    · rfl
  have hok' : ∀ j < m, ∃ real,
      decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false) (w0.getD j []) =
        some real ∧ real.length = d := by
    intro j hj
    have hsome := List.all_eq_true.mp hok j (List.mem_range.mpr hj)
    rw [flatten_drop_take_block hw0 hj] at hsome
    obtain ⟨real, hdec⟩ := Option.isSome_iff_exists.mp hsome
    have hw0j : w0.getD j [] ∈ nonemptyPatterns d := by
      obtain ⟨hl0, hm0⟩ := mem_cartProdR_iff.mp hw0
      rw [List.length_append, List.length_replicate, List.length_replicate] at hl0
      have hmi := hm0 j (by simp; omega)
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
      rwa [List.getD_eq_getElem _ _ (by omega)]
    have hsp := decodeBlock_spec hd ((inst.lists.getD (j * d) []).getD c.val false) hw0j
    rw [hdec] at hsp
    exact ⟨real, hdec, hsp.1⟩
  have hflat_len : ∀ k' ≤ m,
      ((List.range k').flatMap fun j =>
        (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
          ((w0.flatten.drop (j * d)).take d)).getD []).length = k' * d := by
    intro k' hk'
    induction k' with
    | zero => simp
    | succ k' ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih (by omega), flatten_drop_take_block hw0 (by omega)]
      obtain ⟨real, hdec, hrl⟩ := hok' k' (by omega)
      rw [hdec, Option.getD_some, hrl]; ring
  have hw0fl := flatten_mem_cartProdR_length hw0
  refine ⟨by rw [List.length_append, hflat_len m le_rfl, List.length_drop, hw0fl]; omega,
    fun j hj => ?_, fun s hs => ?_⟩
  · obtain ⟨real, hdec, hrl⟩ := hok' j hj
    refine ⟨real, hdec, fun i hi => ?_⟩
    have hsplit : List.range m =
        List.range j ++ j :: (List.range (m - j - 1)).map (· + (j + 1)) := by
      refine List.ext_getElem (by simp; omega) fun t ht1 _ => ?_
      rw [List.getElem_range]
      by_cases htj : t < j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases hteq : t = j
        · subst hteq
          rw [List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          have hpos : t - (List.range j).length = (t - j - 1) + 1 := by simp; omega
          simp only [hpos, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
    have hfl_eq : ((List.range m).flatMap fun j' =>
          (decodeBlock d ((inst.lists.getD (j' * d) []).getD c.val false)
            ((w0.flatten.drop (j' * d)).take d)).getD []) =
        ((List.range j).flatMap fun j' =>
          (decodeBlock d ((inst.lists.getD (j' * d) []).getD c.val false)
            ((w0.flatten.drop (j' * d)).take d)).getD []) ++ real ++
        (((List.range (m - j - 1)).map (· + (j + 1))).flatMap fun j' =>
          (decodeBlock d ((inst.lists.getD (j' * d) []).getD c.val false)
            ((w0.flatten.drop (j' * d)).take d)).getD []) := by
      conv_lhs => rw [hsplit]
      simp only [List.flatMap_append, List.flatMap_cons, flatten_drop_take_block hw0 hj, hdec,
        Option.getD_some, List.append_assoc]
    dsimp only
    rw [hfl_eq, List.append_assoc, List.append_assoc]
    have hpj := hflat_len j (by omega)
    rw [List.getD_eq_getElem _ _
        (by rw [List.length_append, List.length_append, hpj, hrl]; omega),
      List.getElem_append_right (by rw [hpj]; omega),
      List.getElem_append_left (by rw [hpj, hrl]; omega),
      List.getD_eq_getElem _ _ (by omega)]
    simp only [hpj, Nat.add_sub_cancel_left]
  · dsimp only
    have hpm := hflat_len m le_rfl
    rw [List.getD_eq_getElem _ _ (by
      rw [List.length_append, hpm, List.length_drop, hw0fl]; omega),
      List.getElem_append_right (by rw [hpm]; omega), List.getElem_drop]
    have hsub : m * d + (m * d + s - ((List.range m).flatMap fun j =>
        (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
          ((w0.flatten.drop (j * d)).take d)).getD []).length) = m * d + s := by
      rw [hpm]; omega
    simp only [hsub]
    rw [← List.getD_eq_getElem _ false (by omega), flatten_getD_rem hw0 hs]

private theorem stageCount_final_eq_card {k d : ℕ} (hd : 1 ≤ d) {inst : ListColorInstance}
    {m r : ℕ} (hnr : m * d + r = inst.G.n) {w : List (List Bool)}
    (hw : w ∈ cartProdR (List.replicate m (nonemptyPatterns d) ++
      List.replicate r [[false], [true]])) (c : Fin k) :
    stageCount d inst m r r m c w =
      ((blockFamily k d inst m c).filter (· ⊆ setOfBits inst.G.n w.flatten)).card := by
  let allW := cartProdR (List.replicate m (nonemptyPatterns d) ++
    List.replicate r [[false], [true]])
  have hw_len : w.length = m + r := by
    have := (mem_cartProdR_iff.mp hw).1
    simpa [List.length_append, List.length_replicate] using this
  have hunrot_w : w.drop (m + r) ++ w.take (m + r) = w := by
    rw [List.drop_of_length_le hw_len.le, List.take_of_length_le hw_len.le, List.nil_append]
  let decodeSet (w0 : List (List Bool)) : Finset (Fin inst.G.n) :=
    setOfBits inst.G.n (((List.range m).flatMap fun j =>
      let allowHead := (inst.lists.getD (j * d) []).getD c.val false
      (decodeBlock d allowHead ((w0.flatten.drop (j * d)).take d)).getD []) ++
        w0.flatten.drop (m * d))
  have hnd_allW : allW.Nodup := nodup_cartProdR fun P hP => by
    rcases List.mem_append.mp hP with h | h
    · rw [List.eq_of_mem_replicate h]; exact nodup_nonemptyPatterns d
    · rw [List.eq_of_mem_replicate h]; decide
  -- Convert list filter length to finset card
  let filtL := allW.filter fun w0 =>
    validDecodedSet d inst m c.val w0.flatten &&
    (List.range (m - m)).all
      (fun j => decide (w0.getD j [] = (w.drop (m + r) ++ w.take (m + r)).getD j [])) &&
    (List.range m).all (fun q =>
      let j := m - m + q
      blockLe d ((inst.lists.getD (j * d) []).getD c.val false) (w0.getD j [])
        ((w.drop (m + r) ++ w.take (m + r)).getD j [])) &&
    (List.range (r - r)).all (fun s =>
      decide (w0.getD (m + s) [] = (w.drop (m + r) ++ w.take (m + r)).getD (m + s) [])) &&
    (List.range r).all (fun q =>
      let s := r - r + q
      bitLe (w0.getD (m + s) []) ((w.drop (m + r) ++ w.take (m + r)).getD (m + s) []))
  rw [stageCount_eq]
  change filtL.length = _
  rw [← List.toFinset_card_of_nodup (hnd_allW.filter _)]
  have hreal_spec := fun (w0 : List (List Bool)) hw0 hval =>
    realBs_spec hd hnr (c := c) (w0 := w0) hw0 hval
  refine Finset.card_bij (fun w0 _ => decodeSet w0) ?_ ?_ ?_
  · -- Map lands in `(blockFamily k d inst m c).filter (· ⊆ setOfBits n w.flatten)`
    intro w0 hw0
    have hw0' := List.mem_toFinset.mp hw0
    rw [List.mem_filter] at hw0'
    obtain ⟨hw0_all, hpred⟩ := hw0'
    rw [hunrot_w] at hpred
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.sub_self,
      List.range_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      zero_add] at hpred
    obtain ⟨⟨hval, hblks⟩, hrems⟩ := hpred
    obtain ⟨hreal_len, hreal_blk, hreal_rem⟩ := hreal_spec w0 hw0_all hval
    let realBs := ((List.range m).flatMap fun j =>
      (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
        ((w0.flatten.drop (j * d)).take d)).getD []) ++ w0.flatten.drop (m * d)
    have hval' := hval
    rw [validDecodedSet_eq] at hval'
    dsimp only at hval'
    have hok : ((List.range m).all fun j =>
        (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
          ((w0.flatten.drop (j * d)).take d)).isSome) = true := by
      cases h : ((List.range m).all fun j =>
        (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
          ((w0.flatten.drop (j * d)).take d)).isSome)
      · rw [h] at hval'; simp at hval'
      · rfl
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hval'
    rw [Finset.mem_filter, mem_blockFamily_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      rw [mem_setOfBits_iff] at hu
      rw [mem_colorListOf_iff]
      rcases hval'.1 u.val u.isLt with h | h
      · rw [hu] at h; exact absurd h (by decide)
      · exact h
    · intro u hu v hv hadj
      rw [mem_setOfBits_iff] at hu hv
      rcases hval'.2 u.val u.isLt with h | h
      · rw [hu] at h; exact absurd h (by decide)
      · rcases h v.val v.isLt with h' | h'
        · rw [hv] at h'; exact absurd h' (by decide)
        · rw [AdjGraph.toSimpleGraph_adj_iff] at hadj
          rw [hadj] at h'; exact absurd h' (by decide)
    · intro j hj hav
      obtain ⟨real, hdec, hget⟩ := hreal_blk j hj
      have hw0j : w0.getD j [] ∈ nonemptyPatterns d := by
        obtain ⟨hl0, hm0⟩ := mem_cartProdR_iff.mp hw0_all
        rw [List.length_append, List.length_replicate, List.length_replicate] at hl0
        have hmi := hm0 j (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
        rwa [List.getD_eq_getElem _ _ (by omega)]
      have hsp := decodeBlock_spec hd true hw0j
      rw [hav] at hdec; rw [hdec] at hsp
      obtain ⟨hrl, hT, _⟩ := hsp
      obtain ⟨_, hne0⟩ := hT rfl
      have hex_i : ∃ i < d, real.getD i false = true := by
        by_contra hall; push Not at hall
        apply hne0
        refine List.ext_getElem (by simp [hrl]) fun i hi1 _ => ?_
        rw [List.getElem_replicate]
        have := hall i (by omega)
        rw [List.getD_eq_getElem _ _ hi1] at this
        cases h : real[i]
        · rfl
        · exact absurd h this
      obtain ⟨i, hi, hit⟩ := hex_i
      have hlt : j * d + i < inst.G.n := by
        have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj
        nlinarith
      refine ⟨⟨j * d + i, hlt⟩, ?_, by dsimp only; omega, by dsimp only; nlinarith⟩
      rw [mem_setOfBits_iff, hget i hi]; exact hit
    · intro u hu
      rw [mem_setOfBits_iff] at hu ⊢
      by_cases hum : u.val < m * d
      · let j := u.val / d
        let i := u.val % d
        have hj : j < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : i < d := Nat.mod_lt _ hd
        have hji : j * d + i = u.val := by
          have := Nat.div_add_mod u.val d; dsimp only [j, i]; nlinarith
        obtain ⟨real, hdec, hget⟩ := hreal_blk j hj
        have hw0j : w0.getD j [] ∈ nonemptyPatterns d := by
          obtain ⟨hl0, hm0⟩ := mem_cartProdR_iff.mp hw0_all
          rw [List.length_append, List.length_replicate, List.length_replicate] at hl0
          have hmi := hm0 j (by simp; omega)
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
          rwa [List.getD_eq_getElem _ _ (by omega)]
        have hwj : w.getD j [] ∈ nonemptyPatterns d := by
          obtain ⟨hlw, hmw⟩ := mem_cartProdR_iff.mp hw
          rw [List.length_append, List.length_replicate, List.length_replicate] at hlw
          have hmi := hmw j (by simp; omega)
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
          rwa [List.getD_eq_getElem _ _ (by omega)]
        have hsub := (blockLe_iff_decoded_sub hd _ hw0j hwj hdec).mp (hblks j hj)
        rw [← hji, flatten_getD_block hw hj hi]
        refine hsub i hi ?_
        rw [← hget i hi, hji]; exact hu
      · let s := u.val - m * d
        have hs : s < r := by omega
        have hms : m * d + s = u.val := by omega
        rw [← hms, flatten_getD_rem hw hs]
        have hbit := hrems s hs
        rw [bitLe_eq] at hbit
        have hu' : (w0.getD (m + s) []).getD 0 false = true := by
          rw [← hreal_rem s hs, hms]; exact hu
        rw [hu'] at hbit
        simpa using hbit
  · -- Injectivity of `decodeSet` on `filtL`
    intro w1 hw1 w2 hw2 heq
    have hw1' := List.mem_filter.mp (List.mem_toFinset.mp hw1)
    have hw2' := List.mem_filter.mp (List.mem_toFinset.mp hw2)
    have hval1 : validDecodedSet d inst m c.val w1.flatten = true := by
      simp only [Bool.and_eq_true] at hw1'; exact hw1'.2.1.1.1.1
    have hval2 : validDecodedSet d inst m c.val w2.flatten = true := by
      simp only [Bool.and_eq_true] at hw2'; exact hw2'.2.1.1.1.1
    obtain ⟨_, hb1, hr1⟩ := hreal_spec w1 hw1'.1 hval1
    obtain ⟨_, hb2, hr2⟩ := hreal_spec w2 hw2'.1 hval2
    obtain ⟨hl1, hm1⟩ := mem_cartProdR_iff.mp hw1'.1
    obtain ⟨hl2, hm2⟩ := mem_cartProdR_iff.mp hw2'.1
    simp only [List.length_append, List.length_replicate] at hl1 hl2
    refine List.ext_getElem (by omega) fun idx hi1 hi2 => ?_
    by_cases him : idx < m
    · obtain ⟨r1, hd1, hg1⟩ := hb1 idx him
      obtain ⟨r2, hd2, hg2⟩ := hb2 idx him
      have hp1 : w1.getD idx [] ∈ nonemptyPatterns d := by
        have hmi := hm1 idx (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
        rwa [List.getD_eq_getElem _ _ hi1]
      have hp2 : w2.getD idx [] ∈ nonemptyPatterns d := by
        have hmi := hm2 idx (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
        rwa [List.getD_eq_getElem _ _ hi2]
      have hsp1 := decodeBlock_spec hd ((inst.lists.getD (idx * d) []).getD c.val false) hp1
      have hsp2 := decodeBlock_spec hd ((inst.lists.getD (idx * d) []).getD c.val false) hp2
      rw [hd1] at hsp1; rw [hd2] at hsp2
      have hr_eq : r1 = r2 := by
        refine List.ext_getElem (hsp1.1.trans hsp2.1.symm) fun i hi1' hi2' => ?_
        have hid : i < d := hsp1.1 ▸ hi1'
        have hlt : idx * d + i < inst.G.n := by
          have : (idx + 1) * d ≤ m * d := Nat.mul_le_mul_right d him
          nlinarith
        have hmem_eq := Finset.ext_iff.mp heq ⟨idx * d + i, hlt⟩
        simp only [decodeSet, mem_setOfBits_iff] at hmem_eq
        rw [hg1 i hid, hg2 i hid, List.getD_eq_getElem _ _ hi1',
          List.getD_eq_getElem _ _ hi2'] at hmem_eq
        exact Bool.eq_iff_iff.mpr hmem_eq
      rw [← List.getD_eq_getElem _ [] hi1, ← List.getD_eq_getElem _ [] hi2]
      cases hav : (inst.lists.getD (idx * d) []).getD c.val false with
      | true =>
        have e1 := (hsp1.2.1 hav).1
        have e2 := (hsp2.2.1 hav).1
        rw [← e1, hr_eq, e2]
      | false =>
        by_cases hz : r1 = List.replicate d false
        · have h1 := (hsp1.2.2 hav).2.1.mp hz
          have h2 := (hsp2.2.2 hav).2.1.mp (hr_eq ▸ hz)
          exact h1.trans h2.symm
        · have h1 := (hsp1.2.2 hav).2.2 hz
          have h2 := (hsp2.2.2 hav).2.2 (hr_eq ▸ hz)
          rw [← h1, hr_eq, h2]
    · let s := idx - m
      have hs : s < r := by omega
      have hms : m + s = idx := by omega
      have hlt : m * d + s < inst.G.n := by omega
      have hmem_eq := Finset.ext_iff.mp heq ⟨m * d + s, hlt⟩
      simp only [decodeSet, mem_setOfBits_iff] at hmem_eq
      rw [hr1 s hs, hr2 s hs, hms, List.getD_eq_getElem _ _ hi1,
        List.getD_eq_getElem _ _ hi2] at hmem_eq
      have hmi1 := hm1 idx (by simp; omega)
      have hmi2 := hm2 idx (by simp; omega)
      rw [List.getElem_append_right (by simp; omega)] at hmi1 hmi2
      simp only [List.length_replicate, List.getElem_replicate] at hmi1 hmi2
      rcases List.mem_cons.mp hmi1 with h1 | h1 <;>
        rcases List.mem_cons.mp hmi2 with h2 | h2
      · exact h1.trans h2.symm
      · rw [List.mem_singleton.mp h2, h1] at hmem_eq; simp at hmem_eq
      · rw [List.mem_singleton.mp h1, h2] at hmem_eq; simp at hmem_eq
      · exact (List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm
  · -- Surjectivity: construct `w0 ∈ filtL` from `I ∈ blockFamily k d inst m c` with `I ⊆ X`
    intro I hI
    rw [Finset.mem_filter, mem_blockFamily_iff] at hI
    obtain ⟨⟨hI_col, hI_ind, hI_hit⟩, hI_sub⟩ := hI
    let encBlk (j : ℕ) : List Bool :=
      let raw := (List.range d).map fun i =>
        if h : j * d + i < inst.G.n then decide (⟨j * d + i, h⟩ ∈ I) else false
      if raw == List.replicate d false then true :: List.replicate (d - 1) false else raw
    let w0 : List (List Bool) :=
      ((List.range m).map encBlk) ++
      ((List.range r).map fun s =>
        [if h : m * d + s < inst.G.n then decide (⟨m * d + s, h⟩ ∈ I) else false])
    have hw0_all : w0 ∈ allW := by
      rw [mem_cartProdR_iff]
      refine ⟨by simp [w0], fun i hi => ?_⟩
      by_cases him : i < m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
          List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
        dsimp only [encBlk]
        rw [mem_nonemptyPatterns_iff]
        split_ifs with hzero
        · refine ⟨by simp; omega, fun heq => ?_⟩
          have h0 := congrArg (fun l => l.getD 0 false) heq
          cases d with | zero => omega | succ d' => simp at h0
        · refine ⟨by simp, fun heq => hzero (beq_iff_eq.mpr heq)⟩
      · rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_replicate, List.length_map,
          List.length_range, List.getElem_map, List.getElem_range]
        split_ifs with h
        · cases decide (⟨m * d + (i - m), h⟩ ∈ I) <;> simp
        · simp
    have hdec_j : ∀ j < m,
        decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false) (w0.getD j []) =
          some ((List.range d).map fun i =>
            if h : j * d + i < inst.G.n then decide (⟨j * d + i, h⟩ ∈ I) else false) := by
      intro j hj
      have hget : w0.getD j [] = encBlk j := by
        rw [List.getD_eq_getElem _ _ (by simp [w0]; omega),
          List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
      rw [hget]
      let raw := (List.range d).map fun i =>
        if h : j * d + i < inst.G.n then decide (⟨j * d + i, h⟩ ∈ I) else false
      dsimp only [encBlk]
      rw [decodeBlock_eq]
      cases hav : (inst.lists.getD (j * d) []).getD c.val false with
      | true =>
        simp only [↓reduceIte]
        have hraw_ne : raw ≠ List.replicate d false := by
          obtain ⟨u, huI, hlo, hhi⟩ := hI_hit j hj hav
          intro heq
          have hi : u.val - j * d < d := by
            have : j * d + d = (j + 1) * d := by ring
            omega
          have hget_u := congrArg (fun l => l.getD (u.val - j * d) false) heq
          rw [List.getD_eq_getElem _ _
              (by simp only [raw, List.length_map, List.length_range]; exact hi),
            List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact hi),
            List.getElem_map, List.getElem_range, List.getElem_replicate] at hget_u
          have hadd : j * d + (u.val - j * d) = u.val := by omega
          have hlt : j * d + (u.val - j * d) < inst.G.n := hadd.symm ▸ u.isLt
          simp only [hlt, ↓reduceDIte] at hget_u
          have hu' : (⟨j * d + (u.val - j * d), hlt⟩ : Fin inst.G.n) ∈ I := by
            convert huI using 1; exact Fin.ext hadd
          simp [hu'] at hget_u
        have hbeq : (raw == List.replicate d false) = false := beq_false_of_ne hraw_ne
        simp [raw, hbeq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hraw0 : raw = List.replicate d false
        · simp [raw, hraw0]
        · have hbeq : (raw == List.replicate d false) = false := beq_false_of_ne hraw0
          have h0 : raw.getD 0 false = false := by
            rw [List.getD_eq_getElem _ _ (by simp [raw]; omega), List.getElem_map,
              List.getElem_range]
            have hjlt : j * d + 0 < inst.G.n := by
              have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj; nlinarith
            simp only [hjlt, ↓reduceDIte, decide_eq_false_iff_not]
            intro hmem
            have hc := hI_col _ hmem
            rw [mem_colorListOf_iff] at hc
            simp only [add_zero] at hc
            rw [hav] at hc; exact absurd hc (by decide)
          have hns : raw ≠ true :: List.replicate (d - 1) false := fun h => by
            have := congrArg (fun l => l.getD 0 false) h
            rw [h0, List.getD_cons_zero] at this; exact absurd this (by decide)
          have hif : (if (raw == List.replicate d false) = true then
              true :: List.replicate (d - 1) false else raw) = raw := by
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          change (if decide ((if (raw == List.replicate d false) = true then
              true :: List.replicate (d - 1) false else raw) =
              true :: List.replicate (d - 1) false) = true then
            some (List.replicate d false)
            else if !(if (raw == List.replicate d false) = true then
              true :: List.replicate (d - 1) false else raw).getD 0 false = true then
              some (if (raw == List.replicate d false) = true then
                true :: List.replicate (d - 1) false else raw)
            else none) = some raw
          simp only [hif, decide_eq_true_eq, hns, ↓reduceIte, h0]
          simp
    have hreal_eq_I : ((List.range m).flatMap fun j =>
          (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
            ((w0.flatten.drop (j * d)).take d)).getD []) ++ w0.flatten.drop (m * d) =
        bitsOfFinset I := by
      have hleft_len : ((List.range m).flatMap fun j =>
          (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
            ((w0.flatten.drop (j * d)).take d)).getD []).length = m * d := by
        have : ∀ k' ≤ m, ((List.range k').flatMap fun j =>
            (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
              ((w0.flatten.drop (j * d)).take d)).getD []).length = k' * d := by
          intro k' hk'
          induction k' with
          | zero => simp
          | succ k' ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
              ih (by omega), flatten_drop_take_block hw0_all (by omega), hdec_j k' (by omega),
              Option.getD_some, List.length_map, List.length_range]; ring
        exact this m le_rfl
      have hw0fl := flatten_mem_cartProdR_length hw0_all
      refine List.ext_getElem
        (by rw [List.length_append, hleft_len, List.length_drop, hw0fl, length_bitsOfFinset]
            omega)
        fun u hu1 hu2 => ?_
      have hun : u < inst.G.n := by rw [length_bitsOfFinset] at hu2; exact hu2
      rw [← List.getD_eq_getElem _ false hu1, ← List.getD_eq_getElem _ false hu2,
        getD_bitsOfFinset I ⟨u, hun⟩]
      by_cases hum : u < m * d
      · let j := u / d
        let i := u % d
        have hj : j < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : i < d := Nat.mod_lt _ hd
        have hji : j * d + i = u := by
          have := Nat.div_add_mod u d; dsimp only [j, i]; nlinarith
        rw [List.getD_eq_getElem _ _ hu1, List.getElem_append_left (by omega)]
        have hflat_eq : ∀ k' ≤ m, ((List.range k').flatMap fun j' =>
            (decodeBlock d ((inst.lists.getD (j' * d) []).getD c.val false)
              ((w0.flatten.drop (j' * d)).take d)).getD []) =
            (List.range k').flatMap fun j' => (List.range d).map fun i' =>
              if h : j' * d + i' < inst.G.n then decide (⟨j' * d + i', h⟩ ∈ I) else false := by
          intro k' hk'
          refine List.flatMap_congr fun j' hj' => ?_
          have hj'' : j' < m := by have := List.mem_range.mp hj'; omega
          rw [flatten_drop_take_block hw0_all hj'', hdec_j j' hj'', Option.getD_some]
        have hget_m : (((List.range m).flatMap fun j' =>
            (decodeBlock d ((inst.lists.getD (j' * d) []).getD c.val false)
              ((w0.flatten.drop (j' * d)).take d)).getD []).getD (j * d + i) false) =
            decide (⟨u, hun⟩ ∈ I) := by
          rw [hflat_eq m le_rfl]
          -- Simple prefix induction for `(range m).flatMap (fun j' => (range d).map ...)`
          have hmat : ∀ (a : ℕ), j < a →
              (((List.range a).flatMap fun j' => (List.range d).map fun i' =>
                if h : j' * d + i' < inst.G.n then decide (⟨j' * d + i', h⟩ ∈ I) else false).getD
                (j * d + i) false) = decide (⟨u, hun⟩ ∈ I) := by
            intro a ha
            induction a with
            | zero => exact absurd ha (Nat.not_lt_zero _)
            | succ a iha =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
              have hlen_a : ((List.range a).flatMap fun j' => (List.range d).map fun i' =>
                  if h : j' * d + i' < inst.G.n then decide (⟨j' * d + i', h⟩ ∈ I)
                  else false).length = a * d := by
                simp [List.length_flatMap, List.sum_replicate]
              by_cases hja : j < a
              · have hlt : j * d + i < a * d := by nlinarith
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_a]; omega),
                  List.getElem_append_left (by omega),
                  ← List.getD_eq_getElem _ _ (by omega)]
                exact iha hja
              · have hjeq : j = a := by omega
                subst hjeq
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_a]; simp; omega),
                  List.getElem_append_right (by rw [hlen_a]; omega)]
                simp only [hlen_a, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
                have hlt : j * d + i < inst.G.n := hji.symm ▸ hun
                simp only [hlt, ↓reduceDIte]
                congr 2; exact Fin.ext hji
          exact hmat m hj
        rw [← List.getD_eq_getElem _ false (by omega)]
        conv_lhs => rw [← hji]
        exact hget_m
      · let s := u - m * d
        have hs : s < r := by omega
        have hms : m * d + s = u := by omega
        rw [List.getD_eq_getElem _ _ hu1, List.getElem_append_right (by omega), List.getElem_drop]
        have hidx : m * d + (u - ((List.range m).flatMap fun j =>
            (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
              ((w0.flatten.drop (j * d)).take d)).getD []).length) = m * d + s := by omega
        rw [← List.getD_eq_getElem _ false (by omega), hidx, flatten_getD_rem hw0_all hs]
        rw [List.getD_eq_getElem w0 [] (by simp [w0]; omega),
          List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left,
          List.getElem_map, List.getElem_range, List.getD_cons_zero]
        have hlt : m * d + s < inst.G.n := hms.symm ▸ hun
        simp only [hlt, ↓reduceDIte]
        congr 2; exact Fin.ext hms
    refine ⟨w0, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hw0_all, ?_⟩), ?_⟩
    · rw [hunrot_w]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.sub_self,
        List.range_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, zero_add]
      refine ⟨⟨?_, fun j hj => ?_⟩, fun s hs => ?_⟩
      · rw [validDecodedSet_eq]
        have hok : ((List.range m).all fun j =>
            (decodeBlock d ((inst.lists.getD (j * d) []).getD c.val false)
              ((w0.flatten.drop (j * d)).take d)).isSome) = true := by
          rw [List.all_eq_true]
          intro j hj
          rw [flatten_drop_take_block hw0_all (List.mem_range.mp hj),
            hdec_j j (List.mem_range.mp hj)]
          rfl
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hreal_eq_I,
          Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true']
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · rw [getD_bitsOfFinset I ⟨u, hu⟩]
          by_cases hmem : (⟨u, hu⟩ : Fin inst.G.n) ∈ I
          · right
            exact mem_colorListOf_iff.mp (hI_col ⟨u, hu⟩ hmem)
          · left; simp [hmem]
        · rw [getD_bitsOfFinset I ⟨u, hu⟩]
          by_cases hmem : (⟨u, hu⟩ : Fin inst.G.n) ∈ I
          · right; intro v hv
            rw [getD_bitsOfFinset I ⟨v, hv⟩]
            by_cases hmv : (⟨v, hv⟩ : Fin inst.G.n) ∈ I
            · right
              have hna := hI_ind ⟨u, hu⟩ hmem ⟨v, hv⟩ hmv
              rw [AdjGraph.toSimpleGraph_adj_iff] at hna
              cases h : inst.G.adj.getD (u * inst.G.n + v) false
              · rfl
              · exact absurd h hna
            · left; simp [hmv]
          · left; simp [hmem]
      · have hw0j : w0.getD j [] ∈ nonemptyPatterns d := by
          obtain ⟨_, hm0⟩ := mem_cartProdR_iff.mp hw0_all
          have hmi := hm0 j (by simp; omega)
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
          rwa [List.getD_eq_getElem w0 [] (by simp [w0]; omega)]
        have hwj : w.getD j [] ∈ nonemptyPatterns d := by
          obtain ⟨hlw, hmw⟩ := mem_cartProdR_iff.mp hw
          rw [List.length_append, List.length_replicate, List.length_replicate] at hlw
          have hmi := hmw j (by simp; omega)
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
          rwa [List.getD_eq_getElem w [] (by omega)]
        rw [blockLe_iff_decoded_sub hd _ hw0j hwj (hdec_j j hj)]
        intro i hi hget
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hi),
          List.getElem_map, List.getElem_range] at hget
        have hlt : j * d + i < inst.G.n := by
          have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj; nlinarith
        simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at hget
        have hmemX := hI_sub hget
        rw [mem_setOfBits_iff, flatten_getD_block hw hj hi] at hmemX
        exact hmemX
      · rw [bitLe_eq]
        rw [List.getD_eq_getElem w0 [] (by simp [w0]; omega),
          List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left,
          List.getElem_map, List.getElem_range, List.getD_cons_zero]
        have hlt : m * d + s < inst.G.n := by omega
        simp only [hlt, ↓reduceDIte]
        by_cases hmem : (⟨m * d + s, hlt⟩ : Fin inst.G.n) ∈ I
        · simp only [hmem, decide_true, Bool.not_true, Bool.false_or]
          have hmemX := hI_sub hmem
          rwa [mem_setOfBits_iff, flatten_getD_rem hw hs] at hmemX
        · simp [hmem]
    · dsimp only [decodeSet]
      rw [hreal_eq_I, setOfBits_bitsOfFinset]

/-- Exact soundness and completeness of `blockListColorDecide` under `ValidBlockLayout`. -/
theorem blockListColorDecide_eq_true_iff {k d : ℕ} (hd : 1 ≤ d)
    {inst : ListColorInstance} {m : ℕ} (hlay : ValidBlockLayout k d inst m) :
    blockListColorDecide k d inst m = true ↔ HasListColoringAdj k inst := by
  obtain ⟨hmd, hhead, _, _⟩ := validBlockLayout_iff.mp hlay
  have hm' : effBlocks d inst m = m := by simp [effBlocks_eq, hmd]
  set r := inst.G.n - m * d
  have hnr : m * d + r = inst.G.n := by omega
  let allW := cartProdR (List.replicate m (nonemptyPatterns d) ++
    List.replicate r [[false], [true]])
  have hkeys : extBit^[r] ((extBlock d)^[m] [[]]) = allW.map List.flatten := by
    rw [iterate_extBlock, iterate_extBit]
  have hL2 := iterate_blockZetaStep_eq hd k inst m r m le_rfl
  have hfin_fac : stageFactors d m r r m =
      List.replicate m (nonemptyPatterns d) ++ List.replicate r [[false], [true]] := by
    simp [stageFactors_eq]
  have hstage_eq_card : ∀ w ∈ allW, ∀ c : Fin k,
      stageCount d inst m r r m c w =
        ((blockFamily k d inst m c).filter (· ⊆ setOfBits inst.G.n w.flatten)).card :=
    fun _ hw c => stageCount_final_eq_card hd hnr hw c
  -- Evaluate `blockListColorDecide` via `incExclSum_toInt` + `incExcl_eq_card_covers`
  rw [blockListColorDecide_eq]
  dsimp only
  rw [hm', hkeys, hL2, hfin_fac]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  have hne_iff : (incExclSum k inst.G.n (allW.map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r r m c w))).1 ≠
      (incExclSum k inst.G.n (allW.map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r r m c w))).2 ↔
      intPairToInt (incExclSum k inst.G.n (allW.map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r r m c w))) ≠ 0 := by
    simp [intPairToInt_eq, sub_eq_zero]
  change (incExclSum k inst.G.n (allW.map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r r m c w))).1 ≠
      (incExclSum k inst.G.n (allW.map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r r m c w))).2 ↔ _
  rw [hne_iff, incExclSum_toInt, List.map_map]
  have hnd_allW : allW.Nodup := nodup_cartProdR fun P hP => by
    rcases List.mem_append.mp hP with h | h
    · rw [List.eq_of_mem_replicate h]; exact nodup_nonemptyPatterns d
    · rw [List.eq_of_mem_replicate h]; decide
  -- Match the list sum over `allW` with the full `Finset` sum over `X : Finset (Fin inst.G.n)`
  have hterm_w : ∀ w ∈ allW,
      (-1 : ℤ) ^ (inst.G.n - bitWeight w.flatten) *
        (prodTake ((List.range k).map fun c => stageCount d inst m r r m c w) k : ℤ) =
      (-1 : ℤ) ^ (inst.G.n - (setOfBits inst.G.n w.flatten).card) *
        ∏ c : Fin k,
          (((blockFamily k d inst m c).filter (· ⊆ setOfBits inst.G.n w.flatten)).card : ℤ) := by
    intro w hw
    have hfl := flatten_mem_cartProdR_length hw
    rw [bitWeight_eq_card_setOfBits (hfl.trans hnr), prodTake_eq_finset_prod, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_range,
      hstage_eq_card w hw c]
  have hlist_to_finset : (allW.map fun w =>
        (-1 : ℤ) ^ (inst.G.n - bitWeight w.flatten) *
          (prodTake ((List.range k).map fun c => stageCount d inst m r r m c w) k : ℤ)).sum =
      ∑ X : Finset (Fin inst.G.n),
        (-1 : ℤ) ^ (inst.G.n - X.card) *
          ∏ c : Fin k, (((blockFamily k d inst m c).filter (· ⊆ X)).card : ℤ) := by
    rw [List.map_congr_left (fun w hw => hterm_w w hw), ← List.sum_toFinset _ hnd_allW]
    let validX : Finset (Finset (Fin inst.G.n)) := Finset.univ.filter fun X =>
      ∀ j < m, ∃ u ∈ X, j * d ≤ u.val ∧ u.val < (j + 1) * d
    have hzero_outside : ∀ X : Finset (Fin inst.G.n), X ∉ validX →
        (-1 : ℤ) ^ (inst.G.n - X.card) *
          ∏ c : Fin k, (((blockFamily k d inst m c).filter (· ⊆ X)).card : ℤ) = 0 := by
      intro X hX
      simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hX
      obtain ⟨j, hj, hmiss⟩ := hX
      obtain ⟨c0, hc0k, hc0av⟩ := hhead j hj
      have hemp : (blockFamily k d inst m ⟨c0, hc0k⟩).filter (· ⊆ X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro I hI hIX
        have hhit := (mem_blockFamily_iff.mp hI).2.2 j hj hc0av
        obtain ⟨u, huI, hlo, hhi⟩ := hhit
        exact hmiss ⟨u, hIX huI, hlo, hhi⟩
      have hprod0 : ∏ c : Fin k, (((blockFamily k d inst m c).filter (· ⊆ X)).card : ℤ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨c0, hc0k⟩) (by simp [hemp])
      rw [hprod0, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ validX) (fun X _ hX => hzero_outside X hX)]
    refine Finset.sum_bij (fun w _ => setOfBits inst.G.n w.flatten) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      have hw' := List.mem_toFinset.mp hw
      simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      obtain ⟨hlw, hmw⟩ := mem_cartProdR_iff.mp hw'
      rw [List.length_append, List.length_replicate, List.length_replicate] at hlw
      have hmi := hmw j (by simp; omega)
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
      obtain ⟨hjl, hne0⟩ := mem_nonemptyPatterns_iff.mp hmi
      have hex_i : ∃ i < d, (w.getD j []).getD i false = true := by
        by_contra hall; push Not at hall
        apply hne0
        refine List.ext_getElem (by simp [hjl]) fun i hi1 _ => ?_
        rw [List.getElem_replicate]
        have hgj : w.getD j [] = w[j]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        have := hall i (by omega)
        rw [hgj, List.getD_eq_getElem _ _ hi1] at this
        cases h : w[j][i]
        · rfl
        · exact absurd h this
      obtain ⟨i, hi, hit⟩ := hex_i
      have hlt : j * d + i < inst.G.n := by
        have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj; nlinarith
      refine ⟨⟨j * d + i, hlt⟩, ?_, Nat.le_add_right _ _, by nlinarith⟩
      rw [mem_setOfBits_iff, flatten_getD_block hw' hj hi]; exact hit
    · intro w1 hw1 w2 hw2 heq
      have h1 := List.mem_toFinset.mp hw1
      have h2 := List.mem_toFinset.mp hw2
      have hfl1 := (flatten_mem_cartProdR_length h1).trans hnr
      have hfl2 := (flatten_mem_cartProdR_length h2).trans hnr
      have hfeq : w1.flatten = w2.flatten := by
        rw [← bitsOfFinset_setOfBits hfl1, ← bitsOfFinset_setOfBits hfl2, heq]
      obtain ⟨hl1, hm1⟩ := mem_cartProdR_iff.mp h1
      obtain ⟨hl2, hm2⟩ := mem_cartProdR_iff.mp h2
      simp only [List.length_append, List.length_replicate] at hl1 hl2
      refine List.ext_getElem (by omega) fun idx hi1 hi2 => ?_
      by_cases him : idx < m
      · rw [← List.getD_eq_getElem _ [] hi1, ← List.getD_eq_getElem _ [] hi2,
          ← flatten_drop_take_block h1 him, ← flatten_drop_take_block h2 him, hfeq]
      · let s := idx - m
        have hs : s < r := by omega
        have hms : m + s = idx := by omega
        have hb1 := flatten_getD_rem h1 hs
        have hb2 := flatten_getD_rem h2 hs
        rw [hfeq, hms, List.getD_eq_getElem _ _ hi1] at hb1
        rw [hms, List.getD_eq_getElem _ _ hi2] at hb2
        have hmi1 := hm1 idx (by simp; omega)
        have hmi2 := hm2 idx (by simp; omega)
        rw [List.getElem_append_right (by simp; omega)] at hmi1 hmi2
        simp only [List.length_replicate, List.getElem_replicate] at hmi1 hmi2
        rcases List.mem_cons.mp hmi1 with e1 | e1 <;>
          rcases List.mem_cons.mp hmi2 with e2 | e2
        · exact e1.trans e2.symm
        · rw [e1] at hb1; rw [List.mem_singleton.mp e2] at hb2; rw [hb1] at hb2; simp at hb2
        · rw [List.mem_singleton.mp e1] at hb1; rw [e2] at hb2; rw [hb1] at hb2; simp at hb2
        · exact (List.mem_singleton.mp e1).trans (List.mem_singleton.mp e2).symm
    · intro X hX
      simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      let w : List (List Bool) :=
        ((List.range m).map fun j => (List.range d).map fun i =>
          if h : j * d + i < inst.G.n then decide (⟨j * d + i, h⟩ ∈ X) else false) ++
        ((List.range r).map fun s =>
          [if h : m * d + s < inst.G.n then decide (⟨m * d + s, h⟩ ∈ X) else false])
      have hw_all : w ∈ allW := by
        rw [mem_cartProdR_iff]
        refine ⟨by simp [w], fun idx hidx => ?_⟩
        by_cases him : idx < m
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
            List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range,
            mem_nonemptyPatterns_iff]
          refine ⟨by simp, fun heq => ?_⟩
          obtain ⟨u, huX, hlo, hhi⟩ := hX idx him
          have hi : u.val - idx * d < d := by
            have : idx * d + d = (idx + 1) * d := by ring
            omega
          have hget := congrArg (fun l => l.getD (u.val - idx * d) false) heq
          rw [List.getD_eq_getElem _ _
              (by simp only [List.length_map, List.length_range]; exact hi),
            List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact hi),
            List.getElem_map, List.getElem_range, List.getElem_replicate] at hget
          have hadd : idx * d + (u.val - idx * d) = u.val := by omega
          have hlt : idx * d + (u.val - idx * d) < inst.G.n := hadd.symm ▸ u.isLt
          simp only [hlt, ↓reduceDIte] at hget
          have hu' : (⟨idx * d + (u.val - idx * d), hlt⟩ : Fin inst.G.n) ∈ X := by
            convert huX using 1; exact Fin.ext hadd
          simp [hu'] at hget
        · rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate, List.getElem_replicate, List.length_map,
            List.length_range, List.getElem_map, List.getElem_range]
          split_ifs with h
          · cases decide (⟨m * d + (idx - m), h⟩ ∈ X) <;> simp
          · simp
      refine ⟨w, List.mem_toFinset.mpr hw_all, ?_⟩
      ext u
      rw [mem_setOfBits_iff]
      by_cases hum : u.val < m * d
      · let j := u.val / d
        let i := u.val % d
        have hj : j < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : i < d := Nat.mod_lt _ hd
        have hji : j * d + i = u.val := by
          have := Nat.div_add_mod u.val d; dsimp only [j, i]; nlinarith
        rw [← hji, flatten_getD_block hw_all hj hi,
          List.getD_eq_getElem w [] (by simp [w]; omega),
          List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range,
          List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hi),
          List.getElem_map, List.getElem_range]
        have hlt : j * d + i < inst.G.n := hji.symm ▸ u.isLt
        simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
        constructor
        · intro h; convert h using 1; exact Fin.ext hji.symm
        · intro h; convert h using 1; exact Fin.ext hji
      · let s := u.val - m * d
        have hs : s < r := by omega
        have hms : m * d + s = u.val := by omega
        rw [← hms, flatten_getD_rem hw_all hs,
          List.getD_eq_getElem w [] (by simp [w]; omega),
          List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left,
          List.getElem_map, List.getElem_range, List.getD_cons_zero]
        have hlt : m * d + s < inst.G.n := hms.symm ▸ u.isLt
        simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
        constructor
        · intro h; convert h using 1; exact Fin.ext hms.symm
        · intro h; convert h using 1; exact Fin.ext hms
  change (allW.map fun w => (-1 : ℤ) ^ (inst.G.n - bitWeight w.flatten) *
    (prodTake ((List.range k).map fun c => stageCount d inst m r r m c w) k : ℤ)).sum ≠ 0 ↔ _
  rw [hlist_to_finset, incExcl_eq_card_covers, Nat.cast_ne_zero, Finset.card_ne_zero,
    hasListColoringAdj_iff_exists_blockCover hd hlay]
  simp only [Finset.Nonempty, Finset.mem_filter]

end Papers.arxiv_2607_27159
