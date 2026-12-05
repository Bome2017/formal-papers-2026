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

public import Papers.arxiv_2607_27159.BlockSolverDefs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming pass transition invariants for `blockListColorDecide`

This module proves the per-pass transition identities `stageCount_single_step` and
`stageCount_block_step` for the singleton and block zeta passes of `blockListColorDecide`,
together with the iterated table descriptions `iterate_singleZetaPass_eq` and
`iterate_blockZetaStep_eq`.

## Main results

* `Papers.arxiv_2607_27159.stageCount_single_step`: single remainder zeta pass invariant.
* `Papers.arxiv_2607_27159.stageCount_block_step`: single block zeta pass invariant.
* `Papers.arxiv_2607_27159.iterate_singleZetaPass_eq`,
  `Papers.arxiv_2607_27159.iterate_blockZetaStep_eq`: full iterated table invariants.
-/

public section

namespace Papers.arxiv_2607_27159

/-- One remainder-coordinate streaming zeta pass advances `stageCount` from `t` to `t + 1`. -/
theorem stageCount_single_step {d : ℕ} (k : ℕ) (inst : ListColorInstance)
    {m r t : ℕ} (ht : t < r) :
    singleZetaPass k
        ((cartProdR (stageFactors d m r t 0)).map fun w =>
          (w.flatten, (List.range k).map fun c => stageCount d inst m r t 0 c w)) =
      (cartProdR (stageFactors d m r (t + 1) 0)).map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r (t + 1) 0 c w) := by
  have hfac : stageFactors d m r t 0 =
      (List.replicate t [[false], [true]] ++ List.replicate m (nonemptyPatterns d) ++
        List.replicate (r - t - 1) [[false], [true]]) ++ [[[false], [true]]] := by
    simp only [stageFactors_eq, List.replicate_zero, List.nil_append, Nat.sub_zero]
    have hrt : r - t = (r - t - 1) + 1 := by omega
    conv_lhs => rw [hrt]
    simp [List.replicate_succ', List.append_assoc]
  have hfac' : stageFactors d m r (t + 1) 0 =
      [[false], [true]] ::
        (List.replicate t [[false], [true]] ++ List.replicate m (nonemptyPatterns d) ++
          List.replicate (r - t - 1) [[false], [true]]) := by
    simp only [stageFactors_eq, List.replicate_zero, List.nil_append, Nat.sub_zero,
      List.replicate_succ, List.cons_append]
    have hsub : r - (t + 1) = r - t - 1 := by omega
    rw [hsub]
  rw [hfac, hfac', singleZetaPass_eq]
  have hQ : ([[false], [true]] : List (List Bool)).length = 2 := rfl
  rw [← hQ]
  refine deinterleave_chunkEmit_cartProdR (by decide) () (singleZetaChunk k) _ _ fun u hu => ?_
  have hulen : u.length = t + m + (r - t - 1) := by
    have := (mem_cartProdR_iff.mp hu).1
    simp only [List.length_append, List.length_replicate] at this
    exact this
  simp only [List.map_cons, List.map_nil, singleZetaChunk_eq, List.getD_cons_zero,
    List.getD_cons_succ, List.flatten_append, List.flatten_singleton, rotR_append_singleton]
  have hflat0 : false :: u.flatten = ([false] :: u).flatten := rfl
  have hflat1 : true :: u.flatten = ([true] :: u).flatten := rfl
  rw [hflat0, hflat1]
  -- Helper: comparing unrot of `b :: u` vs `u ++ [b]`
  have hunrot_eq : ∀ b : List Bool,
      (b :: u).drop (0 + (t + 1)) ++ (b :: u).take (0 + (t + 1)) =
        (u ++ [b]).drop (0 + t) ++ (u ++ [b]).take (0 + t) := by
    intro b
    have h1 : (b :: u).drop (t + 1) = u.drop t := by simp
    have h2 : (b :: u).take (t + 1) = b :: u.take t := by simp
    have h3 : (u ++ [b]).drop t = u.drop t ++ [b] := by
      rw [List.drop_append_of_le_length (by omega)]
    have h4 : (u ++ [b]).take t = u.take t := by
      rw [List.take_append_of_le_length (by omega)]
    simp only [zero_add, h1, h2, h3, h4, List.append_assoc, List.singleton_append]
  have hidx_b : ∀ b : List Bool,
      ((b :: u).drop (0 + (t + 1)) ++ (b :: u).take (0 + (t + 1))).getD
        (m + (r - t - 1)) [] = b := by
    intro b
    have hdl : (u.drop t).length = m + (r - t - 1) := by simp [hulen]; omega
    simp only [zero_add, List.drop_succ_cons, List.take_succ_cons]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hdl]; simp),
      List.getElem_append_right (by omega)]
    simp [hdl]
  have hidx_other : ∀ (b1 b2 : List Bool) (i : ℕ), i ≠ m + (r - t - 1) →
      ((b1 :: u).drop (0 + (t + 1)) ++ (b1 :: u).take (0 + (t + 1))).getD i [] =
      ((b2 :: u).drop (0 + (t + 1)) ++ (b2 :: u).take (0 + (t + 1))).getD i [] := by
    intro b1 b2 i hne
    have hdl : (u.drop t).length = m + (r - t - 1) := by simp [hulen]; omega
    simp only [zero_add, List.drop_succ_cons, List.take_succ_cons]
    by_cases hlt : i < (u.drop t).length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hlt, List.getElem_append_left hlt]
    · have hgt : (u.drop t).length < i := by omega
      have hlen1 : (u.drop t ++ b1 :: u.take t).length = (u.drop t ++ b2 :: u.take t).length := by
        simp
      by_cases hbd : i < (u.drop t ++ b1 :: u.take t).length
      · rw [List.getD_eq_getElem _ _ hbd, List.getD_eq_getElem _ _ (hlen1 ▸ hbd),
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hpos : 0 < i - (u.drop t).length := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - (u.drop t).length ≠ 0)
        simp only [hk, List.getElem_cons_succ]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hsc_step : ∀ (c : ℕ) (y : List Bool), y = [false] ∨ y = [true] →
      stageCount d inst m r (t + 1) 0 c (y :: u) =
        if y = [false] then stageCount d inst m r t 0 c (u ++ [[false]])
        else stageCount d inst m r t 0 c (u ++ [[false]]) +
          stageCount d inst m r t 0 c (u ++ [[true]]) := by
    intro c y hy
    let allW := cartProdR (List.replicate m (nonemptyPatterns d) ++
      List.replicate r [[false], [true]])
    let predOld (b : List Bool) (w0 : List (List Bool)) : Bool :=
      let unrot := (u ++ [b]).drop (0 + t) ++ (u ++ [b]).take (0 + t)
      validDecodedSet d inst m c w0.flatten &&
      (List.range (m - 0)).all (fun j => decide (w0.getD j [] = unrot.getD j [])) &&
      (List.range 0).all (fun q =>
        let j := m - 0 + q
        blockLe d ((inst.lists.getD (j * d) []).getD c false) (w0.getD j []) (unrot.getD j [])) &&
      (List.range (r - t)).all (fun s => decide (w0.getD (m + s) [] = unrot.getD (m + s) [])) &&
      (List.range t).all (fun q =>
        let s := r - t + q
        bitLe (w0.getD (m + s) []) (unrot.getD (m + s) []))
    let predNew (w0 : List (List Bool)) : Bool :=
      let unrot := (y :: u).drop (0 + (t + 1)) ++ (y :: u).take (0 + (t + 1))
      validDecodedSet d inst m c w0.flatten &&
      (List.range (m - 0)).all (fun j => decide (w0.getD j [] = unrot.getD j [])) &&
      (List.range 0).all (fun q =>
        let j := m - 0 + q
        blockLe d ((inst.lists.getD (j * d) []).getD c false) (w0.getD j []) (unrot.getD j [])) &&
      (List.range (r - (t + 1))).all (fun s =>
        decide (w0.getD (m + s) [] = unrot.getD (m + s) [])) &&
      (List.range (t + 1)).all (fun q =>
        let s := r - (t + 1) + q
        bitLe (w0.getD (m + s) []) (unrot.getD (m + s) []))
    have hw0_bit : ∀ w0 ∈ allW,
        w0.getD (m + (r - t - 1)) [] = [false] ∨ w0.getD (m + (r - t - 1)) [] = [true] := by
      intro w0 hw0
      obtain ⟨hl0, hm0⟩ := mem_cartProdR_iff.mp hw0
      rw [List.length_append, List.length_replicate, List.length_replicate] at hl0
      have hmi := hm0 (m + (r - t - 1)) (by simp; omega)
      rw [List.getElem_append_right (by simp)] at hmi
      simp only [List.length_replicate, List.getElem_replicate] at hmi
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using hmi
    have hsplit_pred : ∀ w0 ∈ allW,
        (predNew w0 = true) ↔
          if y = [false] then predOld [false] w0 = true
          else predOld [false] w0 = true ∨ predOld [true] w0 = true := by
      intro w0 hw0
      have hbit := hw0_bit w0 hw0
      have hrt_eq : r - (t + 1) = r - t - 1 := by omega
      have hr_succ : r - t = (r - t - 1) + 1 := by omega
      have hsame : ∀ (b : List Bool),
          (predOld b w0 = true) ↔
            validDecodedSet d inst m c w0.flatten = true ∧
            (∀ j < m, w0.getD j [] =
              ((y :: u).drop (0 + (t + 1)) ++ (y :: u).take (0 + (t + 1))).getD j []) ∧
            (∀ s < r - t - 1, w0.getD (m + s) [] =
              ((y :: u).drop (0 + (t + 1)) ++ (y :: u).take (0 + (t + 1))).getD (m + s) []) ∧
            w0.getD (m + (r - t - 1)) [] = b ∧
            (∀ q < t, bitLe (w0.getD (m + (r - t + q)) [])
              (((y :: u).drop (0 + (t + 1)) ++
                (y :: u).take (0 + (t + 1))).getD (m + (r - t + q)) []) = true) := by
        intro b
        dsimp only [predOld]
        rw [← hunrot_eq b]
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
          Nat.sub_zero, List.range_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        constructor
        · rintro ⟨⟨⟨hv, hm⟩, hrem⟩, htail⟩
          refine ⟨hv, fun j hj => (hm j hj).trans (hidx_other b y j (by omega)),
            fun s hs => (hrem s (by omega)).trans (hidx_other b y (m + s) (by omega)),
            (hrem (r - t - 1) (by omega)).trans (hidx_b b),
            fun q hq => by rw [← hidx_other b y (m + (r - t + q)) (by omega)]; exact htail q hq⟩
        · rintro ⟨hv, hm, hrem, hb, htail⟩
          refine ⟨⟨⟨hv, fun j hj => (hm j hj).trans (hidx_other y b j (by omega))⟩, fun s hs => ?_⟩,
            fun q hq => by rw [← hidx_other y b (m + (r - t + q)) (by omega)]; exact htail q hq⟩
          by_cases hs' : s < r - t - 1
          · exact (hrem s hs').trans (hidx_other y b (m + s) (by omega))
          · have hseq : s = r - t - 1 := by omega
            subst hseq; exact hb.trans (hidx_b b).symm
      have hnew_iff : (predNew w0 = true) ↔
          validDecodedSet d inst m c w0.flatten = true ∧
          (∀ j < m, w0.getD j [] =
            ((y :: u).drop (0 + (t + 1)) ++ (y :: u).take (0 + (t + 1))).getD j []) ∧
          (∀ s < r - t - 1, w0.getD (m + s) [] =
            ((y :: u).drop (0 + (t + 1)) ++ (y :: u).take (0 + (t + 1))).getD (m + s) []) ∧
          bitLe (w0.getD (m + (r - t - 1)) []) y = true ∧
          (∀ q < t, bitLe (w0.getD (m + (r - t + q)) [])
            (((y :: u).drop (0 + (t + 1)) ++
              (y :: u).take (0 + (t + 1))).getD (m + (r - t + q)) []) = true) := by
        dsimp only [predNew]
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
          Nat.sub_zero, List.range_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true, hrt_eq]
        constructor
        · rintro ⟨⟨⟨hv, hm⟩, hrem⟩, htail⟩
          refine ⟨hv, hm, hrem, ?_, fun q hq => ?_⟩
          · have h0 := htail 0 (Nat.succ_pos t)
            simp only [add_zero, hidx_b y] at h0; exact h0
          · have hq' := htail (q + 1) (by omega)
            have heq : r - t - 1 + (q + 1) = r - t + q := by omega
            rwa [heq] at hq'
        · rintro ⟨hv, hm, hrem, hcur, htail⟩
          refine ⟨⟨⟨hv, hm⟩, hrem⟩, fun q hq => ?_⟩
          cases q with
          | zero => rw [add_zero, hidx_b y]; exact hcur
          | succ q =>
            have heq : r - t - 1 + (q + 1) = r - t + q := by omega
            rw [heq]; exact htail q (by omega)
      rw [hnew_iff]
      rcases hy with rfl | rfl
      · simp only [↓reduceIte, hsame [false]]
        have hbl : bitLe (w0.getD (m + (r - t - 1)) []) [false] = true ↔
            w0.getD (m + (r - t - 1)) [] = [false] := by
          rcases hbit with h | h <;> rw [h, bitLe_eq] <;> decide
        rw [hbl]
      · simp only [List.cons.injEq, Bool.true_eq_false, and_true, ↓reduceIte,
          hsame [false], hsame [true]]
        have hbl : bitLe (w0.getD (m + (r - t - 1)) []) [true] = true ↔
            w0.getD (m + (r - t - 1)) [] = [false] ∨ w0.getD (m + (r - t - 1)) [] = [true] := by
          rcases hbit with h | h <;> rw [h, bitLe_eq] <;> decide
        rw [hbl]; tauto
    have hdisj : ∀ w0 ∈ allW, ¬ (predOld [false] w0 = true ∧ predOld [true] w0 = true) := by
      intro w0 hw0 ⟨h0, h1⟩
      have ha : w0.getD (m + (r - t - 1)) [] = [false] := by
        dsimp only [predOld] at h0
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h0
        have := h0.1.2 (r - t - 1) (by omega)
        rwa [← hunrot_eq [false], hidx_b [false]] at this
      have hb : w0.getD (m + (r - t - 1)) [] = [true] := by
        dsimp only [predOld] at h1
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
        have := h1.1.2 (r - t - 1) (by omega)
        rwa [← hunrot_eq [true], hidx_b [true]] at this
      rw [ha] at hb; exact absurd hb (by decide)
    simp only [stageCount_eq]
    change (allW.filter predNew).length = _
    split_ifs with hy0
    · congr 1
      refine List.filter_congr fun w0 hw0 => ?_
      rw [Bool.eq_iff_iff, hsplit_pred w0 hw0]
      simp only [hy0, ↓reduceIte]
      rfl
    · have hlen_add : ∀ (xs : List (List (List Bool))), (∀ w0 ∈ xs, w0 ∈ allW) →
          (xs.filter predNew).length =
            (xs.filter (predOld [false])).length + (xs.filter (predOld [true])).length := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a xs ih =>
          have ha := hxs a List.mem_cons_self
          have hsub : ∀ w0 ∈ xs, w0 ∈ allW := fun w0 hw0 => hxs w0 (List.mem_cons_of_mem _ hw0)
          simp only [List.filter_cons]
          have hiff := hsplit_pred a ha
          simp only [hy0, ↓reduceIte] at hiff
          have hd := hdisj a ha
          have ih' := ih hsub
          cases hpn : predNew a <;> cases hp0 : predOld [false] a <;>
            cases hp1 : predOld [true] a <;>
            simp only [hpn, hp0, hp1, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              true_and, false_and, true_or, or_true, false_or, true_iff, false_iff] at hiff hd ⊢ <;>
            first | omega | tauto
      exact hlen_add allW fun _ h => h
  have h1 : (List.range k).map (fun c => stageCount d inst m r t 0 c (u ++ [[false]])) =
      (List.range k).map (fun c => stageCount d inst m r (t + 1) 0 c ([false] :: u)) := by
    refine List.map_congr_left fun c _ => ?_
    rw [hsc_step c [false] (Or.inl rfl)]; simp
  have h2 : (List.range k).map (fun c =>
        ((List.range k).map (fun c => stageCount d inst m r t 0 c (u ++ [[false]]))).getD c 0 +
        ((List.range k).map (fun c => stageCount d inst m r t 0 c (u ++ [[true]]))).getD c 0) =
      (List.range k).map (fun c => stageCount d inst m r (t + 1) 0 c ([true] :: u)) := by
    refine List.map_congr_left fun c hc => ?_
    have hck : c < k := List.mem_range.mp hc
    rw [List.getD_eq_getElem _ _ (by simp [hck]), List.getD_eq_getElem _ _ (by simp [hck]),
      List.getElem_map, List.getElem_map, List.getElem_range, hsc_step c [true] (Or.inr rfl)]
    simp
  rw [h2, h1]

/-- One block-coordinate streaming zeta pass advances `stageCount` from `p` to `p + 1`. -/
theorem stageCount_block_step {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (inst : ListColorInstance)
    {m r p : ℕ} (hp : p < m) :
    (blockZetaStep k d ((inst, m, p),
      (cartProdR (stageFactors d m r r p)).map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r r p c w))) =
      ((inst, m, p + 1),
        (cartProdR (stageFactors d m r r (p + 1))).map fun w =>
          (w.flatten, (List.range k).map fun c => stageCount d inst m r r (p + 1) c w)) := by
  rw [blockZetaStep_eq]
  congr 1
  have hfac : stageFactors d m r r p =
      (List.replicate p (nonemptyPatterns d) ++ List.replicate r [[false], [true]] ++
        List.replicate (m - p - 1) (nonemptyPatterns d)) ++ [nonemptyPatterns d] := by
    simp only [stageFactors_eq, Nat.sub_self, List.replicate_zero, List.append_nil]
    have hmp : m - p = (m - p - 1) + 1 := by omega
    conv_lhs => rw [hmp]
    simp [List.replicate_succ', List.append_assoc]
  have hfac' : stageFactors d m r r (p + 1) =
      nonemptyPatterns d ::
        (List.replicate p (nonemptyPatterns d) ++ List.replicate r [[false], [true]] ++
          List.replicate (m - p - 1) (nonemptyPatterns d)) := by
    simp only [stageFactors_eq, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.replicate_succ, List.cons_append]
    have hsub : m - (p + 1) = m - p - 1 := by omega
    rw [hsub]
  rw [hfac, hfac']
  have hQlen : (nonemptyPatterns d).length = 2 ^ d - 1 := length_nonemptyPatterns d
  have hBpos : 0 < (nonemptyPatterns d).length := by
    rw [hQlen]
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  rw [← hQlen]
  refine deinterleave_chunkEmit_cartProdR hBpos (inst, m, p) (blockZetaChunk k d) _ _ fun u hu => ?_
  have hulen : u.length = p + r + (m - p - 1) := by
    have := (mem_cartProdR_iff.mp hu).1
    simp only [List.length_append, List.length_replicate] at this
    exact this
  rw [blockZetaChunk_eq]
  dsimp only [Prod.fst, Prod.snd]
  rw [← hQlen]
  refine List.ext_getElem (by simp) fun yIdx hy1 hy2 => ?_
  have hyB : yIdx < (nonemptyPatterns d).length := by simpa using hy1
  rw [List.getElem_map, List.getElem_range, List.getElem_map]
  set Y := (nonemptyPatterns d)[yIdx]'hyB
  have hY_get : (nonemptyPatterns d).getD yIdx [] = Y := List.getD_eq_getElem _ _ hyB
  have hYlen : Y.length = d := length_of_mem_nonemptyPatterns (List.getElem_mem hyB)
  have hrowY : ((nonemptyPatterns d).map fun y =>
        ((u ++ [y]).flatten,
          (List.range k).map fun c => stageCount d inst m r r p c (u ++ [y]))).getD
        yIdx ([], []) =
      ((u ++ [Y]).flatten, (List.range k).map fun c => stageCount d inst m r r p c (u ++ [Y])) := by
    rw [List.getD_eq_getElem _ _ (by simp [hyB]), List.getElem_map]
  rw [hY_get, hrowY]
  have hkey_eq : rotR^[d] (u ++ [Y]).flatten = (Y :: u).flatten := by
    rw [List.flatten_append, List.flatten_singleton, ← hYlen, iterate_rotR_append]
    rfl
  refine Prod.ext hkey_eq ?_
  refine List.map_congr_left fun c hc => ?_
  have hck : c < k := List.mem_range.mp hc
  have hj_eq : m - 1 - p = m - (p + 1) := by omega
  -- Same unrot identity for blocks!
  have hunrot_eq : ∀ P : List Bool,
      (P :: u).drop (p + 1 + r) ++ (P :: u).take (p + 1 + r) =
        (u ++ [P]).drop (p + r) ++ (u ++ [P]).take (p + r) := by
    intro P
    have h1 : (P :: u).drop (p + 1 + r) = u.drop (p + r) := by
      rw [show p + 1 + r = (p + r) + 1 by omega]; simp
    have h2 : (P :: u).take (p + 1 + r) = P :: u.take (p + r) := by
      rw [show p + 1 + r = (p + r) + 1 by omega]; simp
    have h3 : (u ++ [P]).drop (p + r) = u.drop (p + r) ++ [P] := by
      rw [List.drop_append_of_le_length (by omega)]
    have h4 : (u ++ [P]).take (p + r) = u.take (p + r) := by
      rw [List.take_append_of_le_length (by omega)]
    rw [h1, h2, h3, h4, List.append_assoc, List.singleton_append]
  have hidx_P : ∀ P : List Bool,
      ((P :: u).drop (p + 1 + r) ++ (P :: u).take (p + 1 + r)).getD (m - 1 - p) [] = P := by
    intro P
    have hdl : (u.drop (p + r)).length = m - 1 - p := by simp [hulen]; omega
    rw [show p + 1 + r = (p + r) + 1 by omega, List.drop_succ_cons, List.take_succ_cons]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hdl]; simp),
      List.getElem_append_right (by omega)]
    simp [hdl]
  have hidx_other : ∀ (P1 P2 : List Bool) (i : ℕ), i ≠ m - 1 - p →
      ((P1 :: u).drop (p + 1 + r) ++ (P1 :: u).take (p + 1 + r)).getD i [] =
      ((P2 :: u).drop (p + 1 + r) ++ (P2 :: u).take (p + 1 + r)).getD i [] := by
    intro P1 P2 i hne
    have hdl : (u.drop (p + r)).length = m - 1 - p := by simp [hulen]; omega
    simp only [show p + 1 + r = (p + r) + 1 by omega, List.drop_succ_cons, List.take_succ_cons]
    by_cases hlt : i < (u.drop (p + r)).length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hlt, List.getElem_append_left hlt]
    · have hlen1 : (u.drop (p + r) ++ P1 :: u.take (p + r)).length =
          (u.drop (p + r) ++ P2 :: u.take (p + r)).length := by simp
      by_cases hbd : i < (u.drop (p + r) ++ P1 :: u.take (p + r)).length
      · rw [List.getD_eq_getElem _ _ hbd, List.getD_eq_getElem _ _ (hlen1 ▸ hbd),
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        obtain ⟨k', hk'⟩ :=
          Nat.exists_eq_succ_of_ne_zero (by omega : i - (u.drop (p + r)).length ≠ 0)
        simp only [hk', List.getElem_cons_succ]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  let allW := cartProdR (List.replicate m (nonemptyPatterns d) ++
    List.replicate r [[false], [true]])
  let allowH := (inst.lists.getD ((m - 1 - p) * d) []).getD c false
  let predOld (P : List Bool) (w0 : List (List Bool)) : Bool :=
    let unrot := (u ++ [P]).drop (p + r) ++ (u ++ [P]).take (p + r)
    validDecodedSet d inst m c w0.flatten &&
    (List.range (m - p)).all (fun j => decide (w0.getD j [] = unrot.getD j [])) &&
    (List.range p).all (fun q =>
      let j := m - p + q
      blockLe d ((inst.lists.getD (j * d) []).getD c false) (w0.getD j []) (unrot.getD j [])) &&
    (List.range (r - r)).all (fun s => decide (w0.getD (m + s) [] = unrot.getD (m + s) [])) &&
    (List.range r).all (fun q =>
      let s := r - r + q
      bitLe (w0.getD (m + s) []) (unrot.getD (m + s) []))
  let predNew (w0 : List (List Bool)) : Bool :=
    let unrot := (Y :: u).drop (p + 1 + r) ++ (Y :: u).take (p + 1 + r)
    validDecodedSet d inst m c w0.flatten &&
    (List.range (m - (p + 1))).all (fun j => decide (w0.getD j [] = unrot.getD j [])) &&
    (List.range (p + 1)).all (fun q =>
      let j := m - (p + 1) + q
      blockLe d ((inst.lists.getD (j * d) []).getD c false) (w0.getD j []) (unrot.getD j [])) &&
    (List.range (r - r)).all (fun s => decide (w0.getD (m + s) [] = unrot.getD (m + s) [])) &&
    (List.range r).all (fun q =>
      let s := r - r + q
      bitLe (w0.getD (m + s) []) (unrot.getD (m + s) []))
  have hterm_eq : ∀ tIdx ∈ List.range (nonemptyPatterns d).length,
      (if blockLe d allowH ((nonemptyPatterns d).getD tIdx []) Y then
        (((nonemptyPatterns d).map fun y =>
          ((u ++ [y]).flatten,
          (List.range k).map fun c => stageCount d inst m r r p c (u ++ [y]))).getD
          tIdx ([], [])).2.getD c 0
      else 0) =
      (if blockLe d allowH ((nonemptyPatterns d).getD tIdx []) Y then
        (allW.filter (predOld ((nonemptyPatterns d).getD tIdx []))).length
      else 0) := by
    intro tIdx htIdx
    have ht : tIdx < (nonemptyPatterns d).length := List.mem_range.mp htIdx
    split_ifs
    · have hget1 : ((nonemptyPatterns d).map fun y =>
          ((u ++ [y]).flatten,
            (List.range k).map fun c => stageCount d inst m r r p c (u ++ [y]))).getD
          tIdx ([], []) =
          ((u ++ [(nonemptyPatterns d)[tIdx]'ht]).flatten,
            (List.range k).map fun c =>
              stageCount d inst m r r p c (u ++ [(nonemptyPatterns d)[tIdx]'ht])) := by
        rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map]
      rw [hget1, List.getD_eq_getElem _ _ (by simp [hck]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ ht, stageCount_eq]
    · rfl
  rw [List.map_congr_left hterm_eq]
  -- Convert sum over `tIdx ∈ range B` to sum over `P ∈ nonemptyPatterns d`
  have hsum_pats : ((List.range (nonemptyPatterns d).length).map fun tIdx =>
        if blockLe d allowH ((nonemptyPatterns d).getD tIdx []) Y then
          (allW.filter (predOld ((nonemptyPatterns d).getD tIdx []))).length
        else 0).sum =
      ((nonemptyPatterns d).map fun P =>
        if blockLe d allowH P Y then (allW.filter (predOld P)).length else 0).sum := by
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < (nonemptyPatterns d).length := by simpa using hi1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getD_eq_getElem _ _ hi]
  rw [hsum_pats]
  -- Each `w0 ∈ allW` has unique `P = w0.getD (m - 1 - p) [] ∈ nonemptyPatterns d`
  have hpart_w0 : ∀ w0 ∈ allW,
      ((nonemptyPatterns d).map fun P =>
        if blockLe d allowH P Y && predOld P w0 then 1 else 0).sum =
      if predNew w0 then 1 else 0 := by
    intro w0 hw0
    have hP0_mem : w0.getD (m - 1 - p) [] ∈ nonemptyPatterns d := by
      obtain ⟨hl0, hm0⟩ := mem_cartProdR_iff.mp hw0
      rw [List.length_append, List.length_replicate, List.length_replicate] at hl0
      have hmi := hm0 (m - 1 - p) (by simp; omega)
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
      rwa [List.getD_eq_getElem _ _ (by omega)]
    have hold_iff : ∀ P, (predOld P w0 = true) ↔
        validDecodedSet d inst m c w0.flatten = true ∧
        (∀ j < m - 1 - p, w0.getD j [] =
          ((Y :: u).drop (p + 1 + r) ++ (Y :: u).take (p + 1 + r)).getD j []) ∧
        w0.getD (m - 1 - p) [] = P ∧
        (∀ q < p, blockLe d ((inst.lists.getD ((m - p + q) * d) []).getD c false)
          (w0.getD (m - p + q) [])
          (((Y :: u).drop (p + 1 + r) ++ (Y :: u).take (p + 1 + r)).getD (m - p + q) []) = true) ∧
        (∀ s < r, bitLe (w0.getD (m + s) [])
          (((Y :: u).drop (p + 1 + r) ++ (Y :: u).take (p + 1 + r)).getD (m + s) []) = true) := by
      intro P
      dsimp only [predOld]
      rw [← hunrot_eq P]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
        Nat.sub_self, List.range_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, zero_add]
      constructor
      · rintro ⟨⟨⟨hv, hpref⟩, hblks⟩, hrem⟩
        refine ⟨hv,
          fun j hj => (hpref j (by omega)).trans (hidx_other P Y j (by omega)),
          (hpref (m - 1 - p) (by omega)).trans (hidx_P P),
          fun q hq => by rw [← hidx_other P Y (m - p + q) (by omega)]; exact hblks q hq,
          fun s hs => by rw [← hidx_other P Y (m + s) (by omega)]; exact hrem s hs⟩
      · rintro ⟨hv, hpref, hcur, hblks, hrem⟩
        refine ⟨⟨⟨hv, fun j hj => ?_⟩,
          fun q hq => by rw [← hidx_other Y P (m - p + q) (by omega)]; exact hblks q hq⟩,
          fun s hs => by rw [← hidx_other Y P (m + s) (by omega)]; exact hrem s hs⟩
        by_cases hj' : j < m - 1 - p
        · exact (hpref j hj').trans (hidx_other Y P j (by omega))
        · have hjeq : j = m - 1 - p := by omega
          subst hjeq; exact hcur.trans (hidx_P P).symm
    have hnew_iff : (predNew w0 = true) ↔
        validDecodedSet d inst m c w0.flatten = true ∧
        (∀ j < m - 1 - p, w0.getD j [] =
          ((Y :: u).drop (p + 1 + r) ++ (Y :: u).take (p + 1 + r)).getD j []) ∧
        blockLe d allowH (w0.getD (m - 1 - p) []) Y = true ∧
        (∀ q < p, blockLe d ((inst.lists.getD ((m - p + q) * d) []).getD c false)
          (w0.getD (m - p + q) [])
          (((Y :: u).drop (p + 1 + r) ++ (Y :: u).take (p + 1 + r)).getD (m - p + q) []) = true) ∧
        (∀ s < r, bitLe (w0.getD (m + s) [])
          (((Y :: u).drop (p + 1 + r) ++ (Y :: u).take (p + 1 + r)).getD (m + s) []) = true) := by
      dsimp only [predNew]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
        Nat.sub_self, List.range_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, zero_add, ← hj_eq]
      constructor
      · rintro ⟨⟨⟨hv, hpref⟩, hblks⟩, hrem⟩
        refine ⟨hv, hpref, ?_, fun q hq => ?_, hrem⟩
        · have h0 := hblks 0 (Nat.succ_pos p)
          simp only [add_zero, hidx_P Y] at h0; exact h0
        · have hq' := hblks (q + 1) (by omega)
          have heq : m - 1 - p + (q + 1) = m - p + q := by omega
          rwa [heq] at hq'
      · rintro ⟨hv, hpref, hcur, hblks, hrem⟩
        refine ⟨⟨⟨hv, hpref⟩, fun q hq => ?_⟩, hrem⟩
        cases q with
        | zero => rw [add_zero, hidx_P Y]; exact hcur
        | succ q =>
          have heq : m - 1 - p + (q + 1) = m - p + q := by omega
          rw [heq]; exact hblks q (by omega)
    have hsum_unique : ∀ (Ps : List (List Bool)) (x : List Bool), Ps.Nodup → x ∈ Ps →
        ∀ (f : List Bool → ℕ), (∀ P ∈ Ps, P ≠ x → f P = 0) → (Ps.map f).sum = f x := by
      intro Ps x hnd hx f hzero
      induction Ps with
      | nil => simp at hx
      | cons a Ps ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hx with rfl | hmem
        · have hrest : (Ps.map f).sum = 0 := by
            refine List.sum_eq_zero fun v hv => ?_
            rcases List.mem_map.mp hv with ⟨P, hP, rfl⟩
            exact hzero P (List.mem_cons_of_mem _ hP) (fun h => hnd.1 (h ▸ hP))
          omega
        · have ha0 : f a = 0 := hzero a List.mem_cons_self (fun h => hnd.1 (h ▸ hmem))
          rw [ha0, zero_add]
          exact ih hnd.2 hmem fun P hP hne => hzero P (List.mem_cons_of_mem _ hP) hne
    rw [hsum_unique (nonemptyPatterns d) (w0.getD (m - 1 - p) []) (nodup_nonemptyPatterns d)
      hP0_mem _ fun P _ hne => by
        by_cases hc : (blockLe d allowH P Y && predOld P w0) = true
        · simp only [Bool.and_eq_true] at hc
          exact absurd ((hold_iff P).mp hc.2).2.2.1.symm hne
        · simp [hc]]
    have hiff : (blockLe d allowH (w0.getD (m - 1 - p) []) Y &&
        predOld (w0.getD (m - 1 - p) []) w0) = true ↔ predNew w0 = true := by
      rw [Bool.and_eq_true, hold_iff, hnew_iff]
      tauto
    rw [Bool.eq_iff_iff.mpr hiff]
  -- Swap sums: `∑_{P ∈ pats} |{w0 : blockLe P Y ∧ predOld P w0}| = |{w0 : predNew w0}|`
  have hfilter_sum : ∀ (xs : List (List (List Bool))) (q : List (List Bool) → Bool),
      (xs.filter q).length = (xs.map fun w0 => if q w0 then 1 else 0).sum := by
    intro xs q
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases q a <;> simp [ih]; omega
  have hswap : ∀ (As : List (List Bool)) (Bs : List (List (List Bool)))
      (f : List Bool → List (List Bool) → ℕ),
      (As.map fun a => (Bs.map fun b => f a b).sum).sum =
      (Bs.map fun b => (As.map fun a => f a b).sum).sum := by
    intro As Bs f
    induction As with
    | nil => simp
    | cons a As ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction Bs with
      | nil => simp
      | cons b Bs ihB =>
        simp only [List.map_cons, List.sum_cons]
        omega
  have hLHS : ((nonemptyPatterns d).map fun P =>
        if blockLe d allowH P Y then (allW.filter (predOld P)).length else 0).sum =
      ((nonemptyPatterns d).map fun P =>
        (allW.map fun w0 => if blockLe d allowH P Y && predOld P w0 then 1 else 0).sum).sum := by
    congr 1
    refine List.map_congr_left fun P _ => ?_
    cases hbl : blockLe d allowH P Y
    · simp
    · simp [hfilter_sum]
  rw [hLHS, hswap, stageCount_eq]
  change _ = (allW.filter predNew).length
  rw [hfilter_sum]
  congr 1
  exact List.map_congr_left hpart_w0


/-- Iterated singleton zeta passes maintain the `stageCount` table invariant for all `t ≤ r`. -/
theorem iterate_singleZetaPass_eq (k d : ℕ) (inst : ListColorInstance) (m r : ℕ) :
    ∀ t ≤ r,
      (singleZetaPass k)^[t]
        (((cartProdR (List.replicate m (nonemptyPatterns d) ++
          List.replicate r [[false], [true]])).map List.flatten).map (initBlockRow k d inst m)) =
      (cartProdR (stageFactors d m r t 0)).map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r t 0 c w) := by
  let allW := cartProdR (List.replicate m (nonemptyPatterns d) ++
    List.replicate r [[false], [true]])
  have hL0 : (allW.map List.flatten).map (initBlockRow k d inst m) =
      (cartProdR (stageFactors d m r 0 0)).map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r 0 0 c w) := by
    have hsf0 : stageFactors d m r 0 0 =
        List.replicate m (nonemptyPatterns d) ++ List.replicate r [[false], [true]] := by
      simp [stageFactors_eq]
    rw [hsf0, List.map_map]
    refine List.map_congr_left fun w hw => ?_
    simp only [Function.comp_apply, initBlockRow_eq]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    have hnd : allW.Nodup := nodup_cartProdR fun P hP => by
      rcases List.mem_append.mp hP with h | h
      · rw [List.eq_of_mem_replicate h]; exact nodup_nonemptyPatterns d
      · rw [List.eq_of_mem_replicate h]; decide
    rw [stageCount_eq]
    have hpred : ∀ w0 ∈ allW,
        (validDecodedSet d inst m c w0.flatten &&
        (List.range (m - 0)).all
          (fun j => decide (w0.getD j [] = (w.drop (0 + 0) ++ w.take (0 + 0)).getD j [])) &&
        (List.range 0).all (fun q =>
          let j := m - 0 + q
          blockLe d ((inst.lists.getD (j * d) []).getD c false) (w0.getD j [])
            ((w.drop (0 + 0) ++ w.take (0 + 0)).getD j [])) &&
        (List.range (r - 0)).all (fun s =>
          decide (w0.getD (m + s) [] = (w.drop (0 + 0) ++ w.take (0 + 0)).getD (m + s) [])) &&
        (List.range 0).all (fun q =>
          let s := r - 0 + q
          bitLe (w0.getD (m + s) []) ((w.drop (0 + 0) ++ w.take (0 + 0)).getD (m + s) []))) =
        (validDecodedSet d inst m c w.flatten && decide (w0 = w)) := by
      intro w0 hw0
      have hl0 := (mem_cartProdR_iff.mp hw0).1
      have hlw := (mem_cartProdR_iff.mp hw).1
      simp only [List.length_append, List.length_replicate] at hl0 hlw
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
        Nat.sub_zero, add_zero, List.drop_zero, List.take_zero, List.append_nil, List.range_zero,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      constructor
      · rintro ⟨⟨hv, hm⟩, hrem⟩
        have heq : w0 = w := by
          refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
          by_cases him : i < m
          · have := hm i him
            rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at this
          · have := hrem (i - m) (by omega)
            rw [show m + (i - m) = i by omega, List.getD_eq_getElem _ _ hi1,
              List.getD_eq_getElem _ _ hi2] at this
            exact this
        exact ⟨heq ▸ hv, heq⟩
      · rintro ⟨hv, rfl⟩
        exact ⟨⟨hv, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    dsimp only
    rw [List.filter_congr hpred]
    have hcnt : ∀ (xs : List (List (List Bool))), xs.Nodup → w ∈ xs →
        (xs.filter fun w0 => validDecodedSet d inst m c w.flatten && decide (w0 = w)).length =
          if validDecodedSet d inst m c w.flatten then 1 else 0 := by
      intro xs hnd' hwx
      induction xs with
      | nil => simp at hwx
      | cons a xs ih =>
        rw [List.nodup_cons] at hnd'
        simp only [List.filter_cons]
        rcases List.mem_cons.mp hwx with rfl | hmem
        · have hrest : xs.filter (fun w0 =>
              validDecodedSet d inst m c w.flatten && decide (w0 = w)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro w0 hw0
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
            intro _ heq; exact hnd'.1 (heq ▸ hw0)
          rw [hrest]; cases validDecodedSet d inst m c w.flatten <;> simp
        · have hne : decide (a = w) = false := decide_eq_false fun h => hnd'.1 (h ▸ hmem)
          simp [hne, ih hnd'.2 hmem]
    exact (hcnt allW hnd hw).symm
  intro t ht
  induction t with
  | zero => simpa using hL0
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact stageCount_single_step k inst (by omega)

/-- Iterated block zeta passes maintain the `stageCount` table invariant for all `p ≤ m`. -/
theorem iterate_blockZetaStep_eq {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (inst : ListColorInstance)
    (m r : ℕ) :
    ∀ p ≤ m,
      (blockZetaStep k d)^[p] ((inst, m, 0),
        (singleZetaPass k)^[r]
          (((cartProdR (List.replicate m (nonemptyPatterns d) ++
            List.replicate r [[false], [true]])).map List.flatten).map (initBlockRow k d inst m))) =
      ((inst, m, p), (cartProdR (stageFactors d m r r p)).map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d inst m r r p c w)) := by
  intro p hp
  induction p with
  | zero => simpa using iterate_singleZetaPass_eq k d inst m r r le_rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact stageCount_block_step hd k inst (by omega)

end Papers.arxiv_2607_27159
