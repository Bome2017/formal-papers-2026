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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Papers.arxiv_2607_27159.BlockSolverPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-tape Turing-machine complexity of `blockListColorDecide`

This module combines the per-pass streaming bounds from `BlockSolverPoly` with the stage
invariants from `BlockSolverSteps` to prove that `blockListColorDecide k d inst m` runs in
multi-tape Turing-machine time and space
`O(((2 ^ d - 1) ^ effBlocks d inst m * 2 ^ (inst.G.n - effBlocks d inst m * d)) *
   ((encListColorInstance inst).length + m + 1) ^ e)`.

## Main results

* `Papers.arxiv_2607_27159.computableInO_blockListColorDecide`: full multi-tape
  Turing-machine time and space complexity bound for `blockListColorDecide`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Default `AdjGraph` witness for local `ComputableInO.iterate` invocations. -/
local instance instInhabitedAdjGraph : Inhabited AdjGraph :=
  ⟨⟨0, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

/-- Default `ListColorInstance` witness for local `ComputableInO.iterate` invocations. -/
local instance instInhabitedListColorInstance : Inhabited ListColorInstance :=
  ⟨⟨default, []⟩⟩

private abbrev bsEncIn : ListColorInstance × ℕ ↪ List Bool :=
  encPair encListColorInstance encUnary

private def bsN (d : ℕ) (x : ListColorInstance × ℕ) : ℕ :=
  (2 ^ d - 1) ^ effBlocks d x.1 x.2 * 2 ^ (x.1.G.n - effBlocks d x.1 x.2 * d)

private def bsW (x : ListColorInstance × ℕ) : ℕ :=
  (encListColorInstance x.1).length + x.2 + 1

private theorem block_mono_close {a b c d K M : ℕ} (h : a ≤ b * M + c * M + d)
    (hb : b + c ≤ K) (hd : d ≤ K) : a ≤ K * (M + 1) := by
  have h1 : (b + c) * M ≤ K * M := Nat.mul_le_mul_right M hb
  have h2 : (b + c) * M = b * M + c * M := Nat.add_mul b c M
  have h3 : K * (M + 1) = K * M + K := by ring
  omega

private theorem bsB_pos {d : ℕ} (hd : 1 ≤ d) : 0 < 2 ^ d - 1 := by
  have : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  omega

private theorem bsN_pos {d : ℕ} (hd : 1 ≤ d) (x : ListColorInstance × ℕ) : 1 ≤ bsN d x :=
  Nat.mul_pos (Nat.pow_pos (bsB_pos hd)) (Nat.two_pow_pos _)

private theorem bsW_pos (x : ListColorInstance × ℕ) : 1 ≤ bsW x := by
  dsimp only [bsW]; omega

private theorem bsn_le_W_sub (x : ListColorInstance × ℕ) : x.1.G.n ≤ bsW x - 1 := by
  have := listColor_n_le_enc_length x.1; dsimp only [bsW]; omega

private theorem bsn_le_W (x : ListColorInstance × ℕ) : x.1.G.n ≤ bsW x := by
  have := bsn_le_W_sub x; have := bsW_pos x; omega

private theorem bsm_md (d : ℕ) (x : ListColorInstance × ℕ) :
    effBlocks d x.1 x.2 * d ≤ x.1.G.n := by
  rw [effBlocks_eq]; split_ifs with h
  · exact h
  · simp

private theorem bsm_le_n {d : ℕ} (hd : 1 ≤ d) (x : ListColorInstance × ℕ) :
    effBlocks d x.1 x.2 ≤ x.1.G.n := by
  have := bsm_md d x
  have : effBlocks d x.1 x.2 * 1 ≤ effBlocks d x.1 x.2 * d := Nat.mul_le_mul_left _ hd
  omega

private theorem bsnr (d : ℕ) (x : ListColorInstance × ℕ) :
    effBlocks d x.1 x.2 * d + (x.1.G.n - effBlocks d x.1 x.2 * d) = x.1.G.n := by
  have := bsm_md d x; omega

private theorem bsN_le_2n (d : ℕ) (x : ListColorInstance × ℕ) : bsN d x ≤ 2 ^ x.1.G.n :=
  block_cap_le_two_pow (bsnr d x)

private theorem bsIn_le (x : ListColorInstance × ℕ) : (bsEncIn x).length ≤ 3 * bsW x := by
  dsimp only [bsEncIn, bsW]
  rw [length_encPair, encUnary_apply, List.length_replicate]; omega

private theorem bsPoly_to_O {d : ℕ} (hd : 1 ≤ d) {β : Type} {encB : β ↪ List Bool}
    {f : ListColorInstance × ℕ → β} (hf : ComputableInPolyTime f bsEncIn encB) :
    ∃ e, ComputableInO f bsEncIn encB (fun x => bsN d x * bsW x ^ e)
      (fun x => bsN d x * bsW x ^ e) := by
  obtain ⟨Tf, Sf, hTf, hSf, hO⟩ := hf.exists_computableInO
  obtain ⟨c, e, hce⟩ := (hTf.add hSf).exists_le
  refine ⟨e, hO.mono (c * 4 ^ e + 1) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    have h1 := hce x
    have h2 : (bsEncIn x).length + 1 ≤ 4 * bsW x := by
      have := bsIn_le x; have := bsW_pos x; omega
    have h3 : ((bsEncIn x).length + 1) ^ e ≤ 4 ^ e * bsW x ^ e :=
      (Nat.pow_le_pow_left h2 e).trans_eq (Nat.mul_pow 4 (bsW x) e)
    have h4 : Tf x + Sf x ≤ c * 4 ^ e * (bsN d x * bsW x ^ e) := by
      calc Tf x + Sf x ≤ c * ((bsEncIn x).length + 1) ^ e := h1
        _ ≤ c * (4 ^ e * bsW x ^ e) := Nat.mul_le_mul_left c h3
        _ = c * 4 ^ e * bsW x ^ e := by ring
        _ ≤ c * 4 ^ e * (bsN d x * bsW x ^ e) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
    have h5 : (c * 4 ^ e + 1) * (bsN d x * bsW x ^ e + 1) =
        c * 4 ^ e * (bsN d x * bsW x ^ e) + c * 4 ^ e + bsN d x * bsW x ^ e + 1 := by ring
    omega

private theorem bsPoly_m_u (d : ℕ) :
    ComputableInPolyTime (fun x : ListColorInstance × ℕ => effBlocks d x.1 x.2)
      bsEncIn encUnary := by
  have hinst : ComputableInPolyTime (fun x : ListColorInstance × ℕ => x.1)
      bsEncIn encListColorInstance := fst _ _
  have hm : ComputableInPolyTime (fun x : ListColorInstance × ℕ => x.2) bsEncIn encUnary := snd _ _
  have hn : ComputableInPolyTime (fun x : ListColorInstance × ℕ => x.1.G.n) bsEncIn encUnary :=
    computableInPolyTime_adjGraph_n_unary.comp (computableInPolyTime_listColor_G.comp hinst)
  exact ((unary_le' (unary_mul.comp (hm.prod (const d))) hn).ite hm (const 0)).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]; rw [effBlocks_eq]; simp

private theorem bsPoly_m_b (d : ℕ) :
    ComputableInPolyTime (fun x : ListColorInstance × ℕ => effBlocks d x.1 x.2) bsEncIn encNat :=
  (unary_to_binary.comp (bsPoly_m_u d)).of_enc_eq fun _ => rfl

private theorem bsPoly_r_u (d : ℕ) :
    ComputableInPolyTime (fun x : ListColorInstance × ℕ => x.1.G.n - effBlocks d x.1 x.2 * d)
      bsEncIn encUnary := by
  have hn : ComputableInPolyTime (fun x : ListColorInstance × ℕ => x.1.G.n) bsEncIn encUnary :=
    computableInPolyTime_adjGraph_n_unary.comp (computableInPolyTime_listColor_G.comp (fst _ _))
  exact unary_sub' hn (unary_mul.comp ((bsPoly_m_u d).prod (const d)))

private theorem bsPoly_r_b (d : ℕ) :
    ComputableInPolyTime (fun x : ListColorInstance × ℕ => x.1.G.n - effBlocks d x.1 x.2 * d)
      bsEncIn encNat :=
  (unary_to_binary.comp (bsPoly_r_u d)).of_enc_eq fun _ => rfl

private theorem flatten_mem_cartProdR_sum_length {Ps : List (List (List Bool))} {Ls : List ℕ}
    (hL : Ps.length = Ls.length)
    (hP : ∀ (i : ℕ) (hi : i < Ps.length), ∀ blk ∈ Ps[i], blk.length = Ls[i]'(hL ▸ hi))
    {w : List (List Bool)} (hw : w ∈ cartProdR Ps) :
    w.flatten.length = Ls.sum := by
  obtain ⟨hwl, hwm⟩ := mem_cartProdR_iff.mp hw
  rw [List.length_flatten]
  congr 1
  refine List.ext_getElem (by simp [hwl, hL]) fun i hi1 hi2 => ?_
  rw [List.getElem_map]
  exact hP i (by omega) _ (hwm i (by omega))

private theorem flatten_mem_stageFactors_length {d m r t p : ℕ} (ht : t ≤ r) (hp : p ≤ m)
    {w : List (List Bool)} (hw : w ∈ cartProdR (stageFactors d m r t p)) :
    w.flatten.length = m * d + r := by
  rw [stageFactors_eq] at hw
  let Ps := List.replicate p (nonemptyPatterns d) ++ List.replicate t [[false], [true]] ++
    List.replicate (m - p) (nonemptyPatterns d) ++ List.replicate (r - t) [[false], [true]]
  let Ls := List.replicate p d ++ List.replicate t 1 ++
    List.replicate (m - p) d ++ List.replicate (r - t) 1
  have hL : Ps.length = Ls.length := by simp [Ps, Ls]
  have hsum : Ls.sum = m * d + r := by
    simp only [Ls, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    have h1 : p * d + (m - p) * d = m * d := by
      rw [← Nat.add_mul, show p + (m - p) = m by omega]
    omega
  rw [← hsum]
  refine flatten_mem_cartProdR_sum_length hL (fun i hi blk hblk => ?_) hw
  dsimp only [Ps] at hblk
  by_cases h1 : i < p
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate] at hblk
    dsimp only [Ls]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
    exact length_of_mem_nonemptyPatterns hblk
  · by_cases h2 : i < p + t
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate] at hblk
      dsimp only [Ls]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
      rcases List.mem_cons.mp hblk with rfl | hmem
      · rfl
      · rw [List.mem_singleton.mp hmem]; rfl
    · by_cases h3 : i < p + t + (m - p)
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_replicate] at hblk
        dsimp only [Ls]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_replicate]
        exact length_of_mem_nonemptyPatterns hblk
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at hblk
        dsimp only [Ls]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        rcases List.mem_cons.mp hblk with rfl | hmem
        · rfl
        · rw [List.mem_singleton.mp hmem]; rfl

private theorem length_cartProdR_stageFactors {d m r t p : ℕ} (ht : t ≤ r) (hp : p ≤ m) :
    (cartProdR (stageFactors d m r t p)).length = (2 ^ d - 1) ^ m * 2 ^ r := by
  rw [length_cartProdR, stageFactors_eq]
  simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    length_nonemptyPatterns, List.length_cons, List.length_nil]
  have h1 : (2 ^ d - 1) ^ p * 2 ^ t * (2 ^ d - 1) ^ (m - p) * 2 ^ (r - t) =
      ((2 ^ d - 1) ^ p * (2 ^ d - 1) ^ (m - p)) * (2 ^ t * 2 ^ (r - t)) := by ring
  rw [h1, ← pow_add, ← pow_add, show p + (m - p) = m by omega, show t + (r - t) = r by omega]

private theorem bsStage_props (k d : ℕ) (x : ListColorInstance × ℕ) (t p : ℕ)
    (ht : t ≤ x.1.G.n - effBlocks d x.1 x.2 * d) (hp : p ≤ effBlocks d x.1 x.2) :
    let m' := effBlocks d x.1 x.2
    let r := x.1.G.n - m' * d
    let L := (cartProdR (stageFactors d m' r t p)).map fun w =>
      (w.flatten, (List.range k).map fun c => stageCount d x.1 m' r t p c w)
    L.length = bsN d x ∧
    (∀ row ∈ L, (encBlockRow row).length ≤ (7 * k + 8) * bsW x - 1) ∧
    (∀ row ∈ L, ∀ v ∈ row.2, v ≤ bsN d x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map, length_cartProdR_stageFactors ht hp]; rfl
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨w, hw, rfl⟩
    have hfl : w.flatten.length = x.1.G.n :=
      (flatten_mem_stageFactors_length ht hp hw).trans (bsnr d x)
    have hv_lt : ∀ v ∈ ((List.range k).map fun c =>
        stageCount d x.1 (effBlocks d x.1 x.2) (x.1.G.n - effBlocks d x.1 x.2 * d) t p c w),
        v < 2 ^ (x.1.G.n + 1) := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨c, _, rfl⟩
      have hsc : stageCount d x.1 (effBlocks d x.1 x.2) (x.1.G.n - effBlocks d x.1 x.2 * d)
          t p c w ≤ 2 ^ x.1.G.n :=
        (stageCount_le d x.1 _ _ t p c w).trans (bsN_le_2n d x)
      have : 2 ^ x.1.G.n < 2 ^ (x.1.G.n + 1) := by
        rw [pow_succ']; have := Nat.two_pow_pos x.1.G.n; omega
      omega
    have hle := length_encBlockRow_le
      (r := (w.flatten, (List.range k).map fun c =>
        stageCount d x.1 (effBlocks d x.1 x.2) (x.1.G.n - effBlocks d x.1 x.2 * d) t p c w))
      hfl (by rw [List.length_map, List.length_range]) hv_lt
    have h1 : 1 ≤ (7 * k + 8) * bsW x := Nat.mul_pos (by omega) (bsW_pos x)
    have h2 : 2 * x.1.G.n + 1 + k * (2 * (x.1.G.n + 1 + 1) + 1) + 1 ≤ (7 * k + 8) * bsW x := by
      have := bsn_le_W x; have := bsW_pos x; nlinarith
    omega
  · intro row hrow v hv
    rcases List.mem_map.mp hrow with ⟨w, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨c, _, rfl⟩
    exact stageCount_le d x.1 _ _ t p c w

/-! ### Stage 1 & 2: key generation -/

private theorem computableInO_block_keys (d : ℕ) (hd : 1 ≤ d) :
    ∃ e, ComputableInO
      (fun x : ListColorInstance × ℕ =>
        extBit^[x.1.G.n - effBlocks d x.1 x.2 * d] ((extBlock d)^[effBlocks d x.1 x.2] [[]]))
      bsEncIn (encList encBits)
      (fun x => bsN d x * bsW x ^ e) (fun x => bsN d x * bsW x ^ e) := by
  obtain ⟨em', hm'_O⟩ := bsPoly_to_O hd (bsPoly_m_b d)
  obtain ⟨er, hr_O⟩ := bsPoly_to_O hd (bsPoly_r_b d)
  obtain ⟨d_eb, heb_raw⟩ := computableInO_streamFlatMap (encA := encBits) (encP := encUnit)
    (encB := encBits) (f := fun q : Unit × List Bool => (nonemptyPatterns d).map (q.2 ++ ·))
    (mapConst (nonemptyPatterns d) fun pat _ => bitsAppend (snd encUnit encBits) (const pat))
  have heb_step : ComputableInO (extBlock d) (encList encBits) (encList encBits)
      (fun L => (encList encBits L).length +
        (L.length + 1) * (listMax (fun bs => (encBits bs).length) L + 1) ^ d_eb)
      (fun L => (encList encBits L).length +
        (L.length + 1) * (listMax (fun bs => (encBits bs).length) L + 1) ^ d_eb) := by
    have hwrap : ComputableInO (fun L : List (List Bool) => ((), L))
        (encList encBits) (encPair encUnit (encList encBits))
        (fun L => (encList encBits L).length) (fun L => (encList encBits L).length) :=
      ((ComputableInO.const (encIn := encList encBits) (encMid := encUnit) ()).prod
        (ComputableInO.id' (encMid := encList encBits))).mono 2
        (fun _ => by omega) (fun _ => by omega)
    refine ((heb_raw.comp hwrap).of_enc_eq fun L => by rw [extBlock_eq]; rfl).mono 4
      (fun L => ?_) (fun L => ?_)
    all_goals
      dsimp only [Function.comp_apply]
      rw [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, zero_add]
      dsimp only [Prod.snd]; omega
  let e1 := max em' (max (d_eb + 3) 4)
  have hkeys0 : ComputableInO (fun x => (extBlock d)^[effBlocks d x.1 x.2] [[]])
      bsEncIn (encList encBits) (fun x => bsN d x * bsW x ^ e1)
      (fun x => bsN d x * bsW x ^ e1) := by
    let R1 : ListColorInstance × ℕ → ℕ := fun x => 4 * (bsN d x * bsW x ^ (d_eb + 1))
    have hinv : ∀ x, ∀ t ≤ effBlocks d x.1 x.2,
        let L := (extBlock d)^[t] [[]]
        (encList encBits L).length ≤ R1 x ∧
        (encList encBits L).length +
          (L.length + 1) * (listMax (fun bs => (encBits bs).length) L + 1) ^ d_eb ≤ R1 x := by
      intro x t ht
      have hEq := iterate_extBlock d t
      have hlen : ((extBlock d)^[t] [[]]).length ≤ bsN d x := by
        rw [hEq, List.length_map, length_cartProdR]
        simp only [List.map_replicate, List.prod_replicate, length_nonemptyPatterns]
        calc (2 ^ d - 1) ^ t ≤ (2 ^ d - 1) ^ effBlocks d x.1 x.2 :=
              Nat.pow_le_pow_right (bsB_pos hd) ht
          _ ≤ bsN d x := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have hmem : ∀ bs ∈ (extBlock d)^[t] [[]], (encBits bs).length ≤ bsW x - 1 := by
        intro bs hbs; rw [hEq] at hbs
        rcases List.mem_map.mp hbs with ⟨w, hw, rfl⟩
        rw [encBits_apply]
        have hfl : w.flatten.length = t * d := by
          obtain ⟨hwl, hwm⟩ := mem_cartProdR_iff.mp hw
          rw [List.length_replicate] at hwl
          have hrep : w.map List.length = List.replicate t d :=
            List.eq_replicate_iff.mpr ⟨by simp [hwl], fun l hl => by
              rcases List.mem_map.mp hl with ⟨blk, hblk, rfl⟩
              rcases List.mem_iff_getElem.mp hblk with ⟨i, hi, rfl⟩
              have := hwm i (by rw [List.length_replicate]; omega)
              rw [List.getElem_replicate] at this
              exact length_of_mem_nonemptyPatterns this⟩
          rw [List.length_flatten, hrep, List.sum_replicate, smul_eq_mul]
        have htd : t * d ≤ x.1.G.n := (Nat.mul_le_mul_right d ht).trans (bsm_md d x)
        have := bsn_le_W_sub x; omega
      have hmax : listMax (fun bs => (encBits bs).length) ((extBlock d)^[t] [[]]) + 1 ≤ bsW x := by
        have := listMax_le hmem; have := bsW_pos x; omega
      have henc : (encList encBits ((extBlock d)^[t] [[]])).length ≤
          2 * (bsN d x * bsW x ^ (d_eb + 1)) := by
        have hl := length_encList_le encBits _ hmem
        have h2w : 2 * (bsW x - 1) + 1 ≤ 2 * bsW x := by have := bsW_pos x; omega
        have hpow : bsW x ≤ bsW x ^ (d_eb + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (bsW x)
        calc _ ≤ bsN d x * (2 * bsW x) := hl.trans (Nat.mul_le_mul hlen h2w)
          _ ≤ bsN d x * (2 * bsW x ^ (d_eb + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hpow)
          _ = 2 * (bsN d x * bsW x ^ (d_eb + 1)) := by ring
      have hterm : (((extBlock d)^[t] [[]]).length + 1) *
          (listMax (fun bs => (encBits bs).length) ((extBlock d)^[t] [[]]) + 1) ^ d_eb ≤
          2 * (bsN d x * bsW x ^ (d_eb + 1)) := by
        have h1 : ((extBlock d)^[t] [[]]).length + 1 ≤ 2 * bsN d x := by have := bsN_pos hd x; omega
        have h2 : (listMax (fun bs => (encBits bs).length) ((extBlock d)^[t] [[]]) + 1) ^ d_eb ≤
            bsW x ^ (d_eb + 1) :=
          (Nat.pow_le_pow_left hmax d_eb).trans (Nat.pow_le_pow_right (bsW_pos x) (Nat.le_succ _))
        calc _ ≤ (2 * bsN d x) * bsW x ^ (d_eb + 1) := Nat.mul_le_mul h1 h2
          _ = 2 * (bsN d x * bsW x ^ (d_eb + 1)) := by ring
      dsimp only [R1]; omega
    have hinit : ComputableInO (fun _ : ListColorInstance × ℕ => ([[]] : List (List Bool)))
        bsEncIn (encList encBits) (fun x => bsN d x * bsW x ^ e1) (fun x => bsN d x * bsW x ^ e1) :=
      (ComputableInO.const ([[]] : List (List Bool))).mono 4
        (fun x => by
          have := bsIn_le x
          have hWM : bsW x ≤ bsN d x * bsW x ^ e1 :=
            (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
          omega)
        (fun x => by
          have := bsIn_le x
          have hWM : bsW x ≤ bsN d x * bsW x ^ e1 :=
            (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
          omega)
    have hit := ComputableInO.iterate hm'_O hinit heb_step (R := R1) (Q := R1) (B := R1)
      (fun x t ht => (hinv x t ht).2) (fun x t ht => (hinv x t ht).2)
      (fun x t ht => (hinv x t ht).1)
    refine hit.mono 32 (fun x => ?_) (fun x => ?_)
    all_goals
      set M := bsN d x * bsW x ^ e1
      have h1 : bsN d x * bsW x ^ em' ≤ M :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
      have hm_W : effBlocks d x.1 x.2 + 1 ≤ 2 * bsW x := by
        have := bsm_le_n hd x; have := bsn_le_W x; have := bsW_pos x; omega
      have hR1 : (effBlocks d x.1 x.2 + 1) * (R1 x + R1 x) ≤ 16 * M := by
        have hpow : bsW x * bsW x ^ (d_eb + 1) ≤ bsW x ^ e1 := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (bsW_pos x) (by omega)
        calc (effBlocks d x.1 x.2 + 1) * (R1 x + R1 x)
            = (effBlocks d x.1 x.2 + 1) * (8 * (bsN d x * bsW x ^ (d_eb + 1))) := by
                dsimp only [R1]; ring
          _ ≤ (2 * bsW x) * (8 * (bsN d x * bsW x ^ (d_eb + 1))) := Nat.mul_le_mul_right _ hm_W
          _ = 16 * (bsN d x * (bsW x * bsW x ^ (d_eb + 1))) := by ring
          _ ≤ 16 * M := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ hpow)
      have hencm : (encNat (effBlocks d x.1 x.2)).length ≤ bsW x := by
        have hlt : effBlocks d x.1 x.2 < 2 ^ x.1.G.n := (bsm_le_n hd x).trans_lt Nat.lt_two_pow_self
        have := length_encNat_le_of_lt_two_pow hlt; have := bsn_le_W x; omega
      have hsq : (effBlocks d x.1 x.2 + 1) * ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2 ≤
          8 * M := by
        have h2 : ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2 ≤ (2 * bsW x) ^ 2 :=
          Nat.pow_le_pow_left (by have := bsW_pos x; omega) 2
        have h3 : (effBlocks d x.1 x.2 + 1) * ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2 ≤
            8 * bsW x ^ 3 := by
          calc _ ≤ (2 * bsW x) * (2 * bsW x) ^ 2 := Nat.mul_le_mul hm_W h2
            _ = 8 * bsW x ^ 3 := by ring
        have h4 : bsW x ^ 3 ≤ bsW x ^ e1 := Nat.pow_le_pow_right (bsW_pos x) (by omega)
        calc _ ≤ 8 * bsW x ^ 3 := h3
          _ ≤ 8 * bsW x ^ e1 := Nat.mul_le_mul_left 8 h4
          _ ≤ 8 * M := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
      have hR1_s : R1 x ≤ 4 * M := by
        have : bsW x ^ (d_eb + 1) ≤ bsW x ^ e1 := Nat.pow_le_pow_right (bsW_pos x) (by omega)
        dsimp only [R1]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ this)
      have henc_s : (encNat (effBlocks d x.1 x.2)).length ≤ M :=
        hencm.trans ((Nat.le_self_pow (by omega) (bsW x)).trans
          (Nat.le_mul_of_pos_left _ (bsN_pos hd x)))
      exact block_mono_close (b := 26) (c := 0) (d := 0) (by
        have hdist : (effBlocks d x.1 x.2 + 1) *
            (R1 x + R1 x + ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2) =
            (effBlocks d x.1 x.2 + 1) * (R1 x + R1 x) +
            (effBlocks d x.1 x.2 + 1) * ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2 := by
          ring
        omega) (by omega) (by omega)
  obtain ⟨d_et, het_raw⟩ := computableInO_streamFlatMap (encA := encBits) (encP := encUnit)
    (encB := encBits) (f := fun q : Unit × List Bool => [q.2 ++ [false], q.2 ++ [true]])
    ((bitsAppend (snd encUnit encBits) (const [false])).cons'
      ((bitsAppend (snd encUnit encBits) (const [true])).cons' (const [])))
  have het_step : ComputableInO extBit (encList encBits) (encList encBits)
      (fun L => (encList encBits L).length +
        (L.length + 1) * (listMax (fun bs => (encBits bs).length) L + 1) ^ d_et)
      (fun L => (encList encBits L).length +
        (L.length + 1) * (listMax (fun bs => (encBits bs).length) L + 1) ^ d_et) := by
    have hwrap : ComputableInO (fun L : List (List Bool) => ((), L))
        (encList encBits) (encPair encUnit (encList encBits))
        (fun L => (encList encBits L).length) (fun L => (encList encBits L).length) :=
      ((ComputableInO.const (encIn := encList encBits) (encMid := encUnit) ()).prod
        (ComputableInO.id' (encMid := encList encBits))).mono 2
        (fun _ => by omega) (fun _ => by omega)
    refine ((het_raw.comp hwrap).of_enc_eq fun L => by rw [extBit_eq]; rfl).mono 4
      (fun L => ?_) (fun L => ?_)
    all_goals
      dsimp only [Function.comp_apply]
      rw [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, zero_add]
      dsimp only [Prod.snd]; omega
  let e2 := max (max er e1) (max (d_et + 3) 4)
  let R2 : ListColorInstance × ℕ → ℕ := fun x => 4 * (bsN d x * bsW x ^ (d_et + 1))
  have hinv2 : ∀ x, ∀ t ≤ x.1.G.n - effBlocks d x.1 x.2 * d,
      let L := extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]])
      (encList encBits L).length ≤ R2 x ∧
      (encList encBits L).length +
        (L.length + 1) * (listMax (fun bs => (encBits bs).length) L + 1) ^ d_et ≤ R2 x := by
    intro x t ht
    have hEq : extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]]) =
        (cartProdR (List.replicate (effBlocks d x.1 x.2) (nonemptyPatterns d) ++
          List.replicate t [[false], [true]])).map List.flatten := by
      rw [iterate_extBlock, iterate_extBit]
    have hlen : (extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]])).length ≤ bsN d x := by
      rw [hEq, List.length_map, length_cartProdR]
      simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
        length_nonemptyPatterns, List.length_cons, List.length_nil]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)
    have hmem : ∀ bs ∈ extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]]),
        (encBits bs).length ≤ bsW x - 1 := by
      intro bs hbs; rw [hEq] at hbs
      rcases List.mem_map.mp hbs with ⟨w, hw, rfl⟩
      rw [encBits_apply, flatten_mem_cartProdR_length hw]
      have := bsnr d x; have := bsn_le_W_sub x; omega
    have hmax : listMax (fun bs => (encBits bs).length)
        (extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]])) + 1 ≤ bsW x := by
      have := listMax_le hmem; have := bsW_pos x; omega
    have henc : (encList encBits (extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]]))).length ≤
        2 * (bsN d x * bsW x ^ (d_et + 1)) := by
      have hl := length_encList_le encBits _ hmem
      have h2w : 2 * (bsW x - 1) + 1 ≤ 2 * bsW x := by have := bsW_pos x; omega
      have hpow : bsW x ≤ bsW x ^ (d_et + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (bsW x)
      calc _ ≤ bsN d x * (2 * bsW x) := hl.trans (Nat.mul_le_mul hlen h2w)
        _ ≤ bsN d x * (2 * bsW x ^ (d_et + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hpow)
        _ = 2 * (bsN d x * bsW x ^ (d_et + 1)) := by ring
    have hterm : ((extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]])).length + 1) *
        (listMax (fun bs => (encBits bs).length)
          (extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]])) + 1) ^ d_et ≤
        2 * (bsN d x * bsW x ^ (d_et + 1)) := by
      have h1 : (extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]])).length + 1 ≤
          2 * bsN d x := by
        have := bsN_pos hd x; omega
      have h2 : (listMax (fun bs => (encBits bs).length)
          (extBit^[t] ((extBlock d)^[effBlocks d x.1 x.2] [[]])) + 1) ^ d_et ≤ bsW x ^ (d_et + 1) :=
        (Nat.pow_le_pow_left hmax d_et).trans (Nat.pow_le_pow_right (bsW_pos x) (Nat.le_succ _))
      calc _ ≤ (2 * bsN d x) * bsW x ^ (d_et + 1) := Nat.mul_le_mul h1 h2
        _ = 2 * (bsN d x * bsW x ^ (d_et + 1)) := by ring
    dsimp only [R2]; omega
  have hit := ComputableInO.iterate hr_O hkeys0 het_step (R := R2) (Q := R2) (B := R2)
    (fun x t ht => (hinv2 x t ht).2) (fun x t ht => (hinv2 x t ht).2)
    (fun x t ht => (hinv2 x t ht).1)
  refine ⟨e2, hit.mono 32 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set M := bsN d x * bsW x ^ e2
    set rx := x.1.G.n - effBlocks d x.1 x.2 * d
    have h1 : bsN d x * bsW x ^ er ≤ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
    have h2 : bsN d x * bsW x ^ e1 ≤ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
    have hr_le_n : rx ≤ x.1.G.n := Nat.sub_le _ _
    have hr_W : rx + 1 ≤ 2 * bsW x := by have := bsn_le_W x; have := bsW_pos x; omega
    have hR2 : (rx + 1) * (R2 x + R2 x) ≤ 16 * M := by
      have hpow : bsW x * bsW x ^ (d_et + 1) ≤ bsW x ^ e2 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (bsW_pos x) (by omega)
      calc (rx + 1) * (R2 x + R2 x)
          = (rx + 1) * (8 * (bsN d x * bsW x ^ (d_et + 1))) := by dsimp only [R2]; ring
        _ ≤ (2 * bsW x) * (8 * (bsN d x * bsW x ^ (d_et + 1))) := Nat.mul_le_mul_right _ hr_W
        _ = 16 * (bsN d x * (bsW x * bsW x ^ (d_et + 1))) := by ring
        _ ≤ 16 * M := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ hpow)
    have hencr : (encNat rx).length ≤ bsW x := by
      have hlt : rx < 2 ^ x.1.G.n := hr_le_n.trans_lt Nat.lt_two_pow_self
      have := length_encNat_le_of_lt_two_pow hlt; have := bsn_le_W x; omega
    have hsq : (rx + 1) * ((encNat rx).length + 1) ^ 2 ≤ 8 * M := by
      have hsq1 : ((encNat rx).length + 1) ^ 2 ≤ (2 * bsW x) ^ 2 :=
        Nat.pow_le_pow_left (by have := bsW_pos x; omega) 2
      have hsq2 : (rx + 1) * ((encNat rx).length + 1) ^ 2 ≤ 8 * bsW x ^ 3 := by
        calc _ ≤ (2 * bsW x) * (2 * bsW x) ^ 2 := Nat.mul_le_mul hr_W hsq1
          _ = 8 * bsW x ^ 3 := by ring
      have hsq3 : bsW x ^ 3 ≤ bsW x ^ e2 := Nat.pow_le_pow_right (bsW_pos x) (by omega)
      calc _ ≤ 8 * bsW x ^ 3 := hsq2
        _ ≤ 8 * bsW x ^ e2 := Nat.mul_le_mul_left 8 hsq3
        _ ≤ 8 * M := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
    have hR2_s : R2 x ≤ 4 * M := by
      have : bsW x ^ (d_et + 1) ≤ bsW x ^ e2 := Nat.pow_le_pow_right (bsW_pos x) (by omega)
      dsimp only [R2]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ this)
    have henc_s : (encNat rx).length ≤ M :=
      hencr.trans ((Nat.le_self_pow (by omega) (bsW x)).trans
        (Nat.le_mul_of_pos_left _ (bsN_pos hd x)))
    exact block_mono_close (b := 26) (c := 0) (d := 0) (by
      have hdist : (rx + 1) * (R2 x + R2 x + ((encNat rx).length + 1) ^ 2) =
          (rx + 1) * (R2 x + R2 x) + (rx + 1) * ((encNat rx).length + 1) ^ 2 := by ring
      omega) (by omega) (by omega)

/-! ### Stage 3 & 4: initial table and singleton zeta passes -/

private theorem computableInO_block_L1 (k d : ℕ) (hd : 1 ≤ d) :
    ∃ e, ComputableInO
      (fun x : ListColorInstance × ℕ =>
        (singleZetaPass k)^[x.1.G.n - effBlocks d x.1 x.2 * d]
          ((extBit^[x.1.G.n - effBlocks d x.1 x.2 * d]
            ((extBlock d)^[effBlocks d x.1 x.2] [[]])).map
              (initBlockRow k d x.1 (effBlocks d x.1 x.2))))
      bsEncIn (encList encBlockRow)
      (fun x => bsN d x * bsW x ^ e) (fun x => bsN d x * bsW x ^ e) := by
  obtain ⟨e2, hkeys⟩ := computableInO_block_keys d hd
  obtain ⟨er, hr_O⟩ := bsPoly_to_O hd (bsPoly_r_b d)
  obtain ⟨d_in, hin_map⟩ := computableInO_streamMap (encA := encBits)
    (encP := encPair encListColorInstance encUnary) (encB := encBlockRow)
    (computableInPolyTime_initBlockRow k d)
  obtain ⟨e_par, hpar_O⟩ := bsPoly_to_O hd ((fst _ _).prod (bsPoly_m_u d))
  let e3 := max (max e2 e_par) (d_in + 1)
  have hL0 : ComputableInO
      (fun x => (extBit^[x.1.G.n - effBlocks d x.1 x.2 * d]
        ((extBlock d)^[effBlocks d x.1 x.2] [[]])).map (initBlockRow k d x.1 (effBlocks d x.1 x.2)))
      bsEncIn (encList encBlockRow) (fun x => bsN d x * bsW x ^ e3)
      (fun x => bsN d x * bsW x ^ e3) := by
    refine ((hin_map.comp (hpar_O.prod hkeys)).of_enc_eq fun _ => rfl).mono (2 * 6 ^ d_in + 16)
      (fun x => ?_) (fun x => ?_)
    all_goals
      set M := bsN d x * bsW x ^ e3
      set Kx := extBit^[x.1.G.n - effBlocks d x.1 x.2 * d] ((extBlock d)^[effBlocks d x.1 x.2] [[]])
      have hEq : Kx = (cartProdR (List.replicate (effBlocks d x.1 x.2) (nonemptyPatterns d) ++
          List.replicate (x.1.G.n - effBlocks d x.1 x.2 * d) [[false], [true]])).map
            List.flatten := by
        dsimp only [Kx]; rw [iterate_extBlock, iterate_extBit]
      have hKlen : Kx.length = bsN d x := by
        rw [hEq, List.length_map, length_cartProdR]
        simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          length_nonemptyPatterns, List.length_cons, List.length_nil]
        rfl
      have hKmem : ∀ bs ∈ Kx, (encBits bs).length ≤ bsW x - 1 := by
        intro bs hbs; rw [hEq] at hbs
        rcases List.mem_map.mp hbs with ⟨w, hw, rfl⟩
        rw [encBits_apply, flatten_mem_cartProdR_length hw, bsnr d x]
        exact bsn_le_W_sub x
      have hKenc : (encList encBits Kx).length ≤ 2 * (bsN d x * bsW x) := by
        have hl := length_encList_le encBits Kx hKmem; rw [hKlen] at hl
        have h2w : 2 * (bsW x - 1) + 1 ≤ 2 * bsW x := by have := bsW_pos x; omega
        calc (encList encBits Kx).length ≤ bsN d x * (2 * (bsW x - 1) + 1) := hl
          _ ≤ bsN d x * (2 * bsW x) := Nat.mul_le_mul_left _ h2w
          _ = 2 * (bsN d x * bsW x) := by ring
      have hPenc : (encPair encListColorInstance encUnary (x.1, effBlocks d x.1 x.2)).length ≤
          3 * bsW x := by
        rw [length_encPair, encUnary_apply, List.length_replicate]
        have := bsm_le_n hd x; have := bsn_le_W x; dsimp only [bsW] at this ⊢; omega
      have hpair : (encPair (encPair encListColorInstance encUnary) (encList encBits)
          ((x.1, effBlocks d x.1 x.2), Kx)).length ≤ 6 * bsW x + 1 + 2 * (bsN d x * bsW x) := by
        rw [length_encPair]; dsimp only; omega
      have hmax : (encPair encListColorInstance encUnary (x.1, effBlocks d x.1 x.2)).length +
          listMax (fun bs => (encBits bs).length) Kx + 1 ≤ 5 * bsW x := by
        have := listMax_le hKmem; have := bsW_pos x; omega
      have hpow : ((encPair encListColorInstance encUnary (x.1, effBlocks d x.1 x.2)).length +
          listMax (fun bs => (encBits bs).length) Kx + 1) ^ d_in ≤ 6 ^ d_in * bsW x ^ e3 := by
        calc _ ≤ (5 * bsW x) ^ d_in := Nat.pow_le_pow_left hmax d_in
          _ = 5 ^ d_in * bsW x ^ d_in := Nat.mul_pow 5 (bsW x) d_in
          _ ≤ 6 ^ d_in * bsW x ^ e3 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) d_in)
              (Nat.pow_le_pow_right (bsW_pos x) (by omega))
      have hterm : (Kx.length + 1) *
          ((encPair encListColorInstance encUnary (x.1, effBlocks d x.1 x.2)).length +
            listMax (fun bs => (encBits bs).length) Kx + 1) ^ d_in ≤ 2 * 6 ^ d_in * M := by
        have h1 : Kx.length + 1 ≤ 2 * bsN d x := by rw [hKlen]; have := bsN_pos hd x; omega
        calc _ ≤ (2 * bsN d x) * (6 ^ d_in * bsW x ^ e3) := Nat.mul_le_mul h1 hpow
          _ = 2 * 6 ^ d_in * M := by ring
      have hNW_M : bsN d x * bsW x ≤ M :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) (bsW x))
      have hW_M : bsW x ≤ M := (Nat.le_self_pow (by omega) (bsW x)).trans
        (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
      have hpe : bsN d x * bsW x ^ e_par ≤ M :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
      have he2m : bsN d x * bsW x ^ e2 ≤ M :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
      dsimp only [Function.comp_apply]
      exact block_mono_close (b := 2 * 6 ^ d_in) (c := 14) (d := 2) (by omega) (by omega) (by omega)
  let Ck := 7 * k + 8
  obtain ⟨e_sp, hsp⟩ := computableInO_singleZetaPass k
  let e4 := max (max er e3) (max (e_sp + 3) 4)
  let K4 := 2 * Ck ^ (e_sp + 1) + 2 * Ck + 2
  let R4 : ListColorInstance × ℕ → ℕ := fun x => K4 * (bsN d x * bsW x ^ (e_sp + 1))
  have hinv : ∀ x, ∀ t ≤ x.1.G.n - effBlocks d x.1 x.2 * d,
      let L := (singleZetaPass k)^[t]
        ((extBit^[x.1.G.n - effBlocks d x.1 x.2 * d]
          ((extBlock d)^[effBlocks d x.1 x.2] [[]])).map
            (initBlockRow k d x.1 (effBlocks d x.1 x.2)))
      (encList encBlockRow L).length ≤ R4 x ∧
      (encList encBlockRow L).length +
        (L.length + 1) * (listMax (fun r => (encBlockRow r).length) L + 1) ^ e_sp ≤ R4 x := by
    intro x t ht
    set L0x := (extBit^[x.1.G.n - effBlocks d x.1 x.2 * d]
      ((extBlock d)^[effBlocks d x.1 x.2] [[]])).map (initBlockRow k d x.1 (effBlocks d x.1 x.2))
    have hEq : (singleZetaPass k)^[t] L0x =
        (cartProdR (stageFactors d (effBlocks d x.1 x.2)
          (x.1.G.n - effBlocks d x.1 x.2 * d) t 0)).map fun w =>
          (w.flatten, (List.range k).map fun c =>
            stageCount d x.1 (effBlocks d x.1 x.2)
              (x.1.G.n - effBlocks d x.1 x.2 * d) t 0 c w) := by
      dsimp only [L0x]; rw [iterate_extBlock, iterate_extBit]
      exact iterate_singleZetaPass_eq k d x.1 (effBlocks d x.1 x.2)
        (x.1.G.n - effBlocks d x.1 x.2 * d) t ht
    obtain ⟨hlen, hrow, _⟩ := bsStage_props k d x t 0 ht (Nat.zero_le _)
    rw [← hEq] at hlen hrow
    have hCkW : 1 ≤ Ck * bsW x := Nat.mul_pos (by dsimp [Ck]; omega) (bsW_pos x)
    have hmax : listMax (fun r => (encBlockRow r).length) ((singleZetaPass k)^[t] L0x) + 1 ≤
        Ck * bsW x := by
      have := listMax_le (f := fun r => (encBlockRow r).length) hrow
      dsimp only [Ck] at hCkW ⊢; omega
    have henc : (encList encBlockRow ((singleZetaPass k)^[t] L0x)).length ≤
        2 * Ck * (bsN d x * bsW x ^ (e_sp + 1)) := by
      have hl := length_encList_le encBlockRow _ hrow; rw [hlen] at hl
      have h1 : 2 * (Ck * bsW x - 1) + 1 ≤ 2 * Ck * bsW x := by
        have : 2 * Ck * bsW x = 2 * (Ck * bsW x) := by ring
        omega
      have hpow : bsW x ≤ bsW x ^ (e_sp + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (bsW x)
      calc _ ≤ bsN d x * (2 * Ck * bsW x) := hl.trans (Nat.mul_le_mul_left _ h1)
        _ ≤ bsN d x * (2 * Ck * bsW x ^ (e_sp + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = 2 * Ck * (bsN d x * bsW x ^ (e_sp + 1)) := by ring
    have hterm : (((singleZetaPass k)^[t] L0x).length + 1) *
        (listMax (fun r => (encBlockRow r).length) ((singleZetaPass k)^[t] L0x) + 1) ^ e_sp ≤
        2 * Ck ^ (e_sp + 1) * (bsN d x * bsW x ^ (e_sp + 1)) := by
      have h1 : ((singleZetaPass k)^[t] L0x).length + 1 ≤ 2 * bsN d x := by
        rw [hlen]; have := bsN_pos hd x; omega
      have h2 : (listMax (fun r => (encBlockRow r).length)
          ((singleZetaPass k)^[t] L0x) + 1) ^ e_sp ≤
          Ck ^ (e_sp + 1) * bsW x ^ (e_sp + 1) := by
        calc _ ≤ (Ck * bsW x) ^ e_sp := Nat.pow_le_pow_left hmax e_sp
          _ ≤ (Ck * bsW x) ^ (e_sp + 1) := Nat.pow_le_pow_right hCkW (Nat.le_succ _)
          _ = Ck ^ (e_sp + 1) * bsW x ^ (e_sp + 1) := Nat.mul_pow _ _ _
      calc _ ≤ (2 * bsN d x) * (Ck ^ (e_sp + 1) * bsW x ^ (e_sp + 1)) := Nat.mul_le_mul h1 h2
        _ = 2 * Ck ^ (e_sp + 1) * (bsN d x * bsW x ^ (e_sp + 1)) := by ring
    dsimp only [R4, K4]
    have hdist : (2 * Ck ^ (e_sp + 1) + 2 * Ck + 2) * (bsN d x * bsW x ^ (e_sp + 1)) =
        2 * Ck ^ (e_sp + 1) * (bsN d x * bsW x ^ (e_sp + 1)) +
        2 * Ck * (bsN d x * bsW x ^ (e_sp + 1)) + 2 * (bsN d x * bsW x ^ (e_sp + 1)) := by ring
    omega
  have hit := ComputableInO.iterate hr_O hL0 hsp (R := R4) (Q := R4) (B := R4)
    (fun x t ht => (hinv x t ht).2) (fun x t ht => (hinv x t ht).2)
    (fun x t ht => (hinv x t ht).1)
  refine ⟨e4, hit.mono (4 * K4 + 16) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set M := bsN d x * bsW x ^ e4
    set rx := x.1.G.n - effBlocks d x.1 x.2 * d
    have h1 : bsN d x * bsW x ^ er ≤ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
    have h2 : bsN d x * bsW x ^ e3 ≤ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
    have hr_le_n : rx ≤ x.1.G.n := Nat.sub_le _ _
    have hr_W : rx + 1 ≤ 2 * bsW x := by have := bsn_le_W x; have := bsW_pos x; omega
    have hR4 : (rx + 1) * (R4 x + R4 x) ≤ 4 * K4 * M := by
      have hpow : bsW x * bsW x ^ (e_sp + 1) ≤ bsW x ^ e4 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (bsW_pos x) (by omega)
      calc (rx + 1) * (R4 x + R4 x)
          = (rx + 1) * (2 * K4 * (bsN d x * bsW x ^ (e_sp + 1))) := by dsimp only [R4]; ring
        _ ≤ (2 * bsW x) * (2 * K4 * (bsN d x * bsW x ^ (e_sp + 1))) := Nat.mul_le_mul_right _ hr_W
        _ = 4 * K4 * (bsN d x * (bsW x * bsW x ^ (e_sp + 1))) := by ring
        _ ≤ 4 * K4 * M := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    have hencr : (encNat rx).length ≤ bsW x := by
      have hlt : rx < 2 ^ x.1.G.n := hr_le_n.trans_lt Nat.lt_two_pow_self
      have := length_encNat_le_of_lt_two_pow hlt; have := bsn_le_W x; omega
    have hsq : (rx + 1) * ((encNat rx).length + 1) ^ 2 ≤ 8 * M := by
      have hsq1 : ((encNat rx).length + 1) ^ 2 ≤ (2 * bsW x) ^ 2 :=
        Nat.pow_le_pow_left (by have := bsW_pos x; omega) 2
      have hsq2 : (rx + 1) * ((encNat rx).length + 1) ^ 2 ≤ 8 * bsW x ^ 3 := by
        calc _ ≤ (2 * bsW x) * (2 * bsW x) ^ 2 := Nat.mul_le_mul hr_W hsq1
          _ = 8 * bsW x ^ 3 := by ring
      have hsq3 : bsW x ^ 3 ≤ bsW x ^ e4 := Nat.pow_le_pow_right (bsW_pos x) (by omega)
      calc _ ≤ 8 * bsW x ^ 3 := hsq2
        _ ≤ 8 * bsW x ^ e4 := Nat.mul_le_mul_left 8 hsq3
        _ ≤ 8 * M := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
    have hR4_s : R4 x ≤ K4 * M := by
      have : bsW x ^ (e_sp + 1) ≤ bsW x ^ e4 := Nat.pow_le_pow_right (bsW_pos x) (by omega)
      dsimp only [R4]; exact Nat.mul_le_mul_left K4 (Nat.mul_le_mul_left _ this)
    have henc_s : (encNat rx).length ≤ M :=
      hencr.trans ((Nat.le_self_pow (by omega) (bsW x)).trans
        (Nat.le_mul_of_pos_left _ (bsN_pos hd x)))
    first
      | exact block_mono_close (b := 4 * K4) (c := 10) (d := 0) (by
          have hdist : (rx + 1) * (R4 x + R4 x + ((encNat rx).length + 1) ^ 2) =
              (rx + 1) * (R4 x + R4 x) + (rx + 1) * ((encNat rx).length + 1) ^ 2 := by ring
          omega) (by omega) (by omega)
      | exact block_mono_close (b := 2 * K4) (c := 3) (d := 0) (by
          have h2K : 2 * K4 * M = 2 * (K4 * M) := by ring
          omega) (by omega) (by omega)

/-! ### Stage 5: block zeta passes -/

private theorem computableInO_block_L2 (k d : ℕ) (hd : 1 ≤ d) :
    ∃ e, ComputableInO
      (fun x : ListColorInstance × ℕ =>
        ((blockZetaStep k d)^[effBlocks d x.1 x.2] ((x.1, effBlocks d x.1 x.2, 0),
          (singleZetaPass k)^[x.1.G.n - effBlocks d x.1 x.2 * d]
            ((extBit^[x.1.G.n - effBlocks d x.1 x.2 * d]
              ((extBlock d)^[effBlocks d x.1 x.2] [[]])).map
                (initBlockRow k d x.1 (effBlocks d x.1 x.2))))).2)
      bsEncIn (encList encBlockRow)
      (fun x => bsN d x * bsW x ^ e) (fun x => bsN d x * bsW x ^ e) := by
  obtain ⟨e4, hL1⟩ := computableInO_block_L1 k d hd
  obtain ⟨em', hm'_O⟩ := bsPoly_to_O hd (bsPoly_m_b d)
  let encP5 := encPair encListColorInstance (encPair encUnary encUnary)
  let encSt5 := encPair encP5 (encList encBlockRow)
  obtain ⟨e_bs, hbs⟩ := computableInO_blockZetaStep k d hd
  obtain ⟨ep5, hp5_O⟩ := bsPoly_to_O hd ((fst _ _).prod ((bsPoly_m_u d).prod (const 0)))
  let Ck := 7 * k + 8
  let C5 := Ck + 6
  let K5 := 2 * C5 ^ (e_bs + 1) + 2 * Ck + 12
  let e5 := max (max (max em' ep5) e4) (max (e_bs + 3) 4)
  let R5 : ListColorInstance × ℕ → ℕ := fun x => K5 * (bsN d x * bsW x ^ (e_bs + 1))
  have hinv : ∀ x, ∀ p ≤ effBlocks d x.1 x.2,
      let st := (blockZetaStep k d)^[p] ((x.1, effBlocks d x.1 x.2, 0),
        (singleZetaPass k)^[x.1.G.n - effBlocks d x.1 x.2 * d]
          ((extBit^[x.1.G.n - effBlocks d x.1 x.2 * d]
            ((extBlock d)^[effBlocks d x.1 x.2] [[]])).map
              (initBlockRow k d x.1 (effBlocks d x.1 x.2))))
      (encSt5 st).length ≤ R5 x ∧
      (encSt5 st).length + (st.2.length + 1) *
        ((encP5 st.1).length + listMax (fun r => (encBlockRow r).length) st.2 + 1) ^ e_bs ≤
        R5 x := by
    intro x p hp
    set init5 := ((x.1, effBlocks d x.1 x.2, 0),
      (singleZetaPass k)^[x.1.G.n - effBlocks d x.1 x.2 * d]
        ((extBit^[x.1.G.n - effBlocks d x.1 x.2 * d]
          ((extBlock d)^[effBlocks d x.1 x.2] [[]])).map
            (initBlockRow k d x.1 (effBlocks d x.1 x.2))))
    have hEq : (blockZetaStep k d)^[p] init5 =
        ((x.1, effBlocks d x.1 x.2, p),
          (cartProdR (stageFactors d (effBlocks d x.1 x.2)
            (x.1.G.n - effBlocks d x.1 x.2 * d) (x.1.G.n - effBlocks d x.1 x.2 * d) p)).map
            fun w => (w.flatten, (List.range k).map fun c =>
              stageCount d x.1 (effBlocks d x.1 x.2) (x.1.G.n - effBlocks d x.1 x.2 * d)
                (x.1.G.n - effBlocks d x.1 x.2 * d) p c w)) := by
      dsimp only [init5]; rw [iterate_extBlock, iterate_extBit]
      exact iterate_blockZetaStep_eq hd k x.1 (effBlocks d x.1 x.2)
        (x.1.G.n - effBlocks d x.1 x.2 * d) p hp
    obtain ⟨hlen, hrow, _⟩ := bsStage_props k d x (x.1.G.n - effBlocks d x.1 x.2 * d) p le_rfl hp
    have hCkW : 1 ≤ Ck * bsW x := Nat.mul_pos (by dsimp [Ck]; omega) (bsW_pos x)
    have hP5_len : (encP5 (x.1, effBlocks d x.1 x.2, p)).length ≤ 5 * bsW x := by
      dsimp only [encP5]
      rw [length_encPair, length_encPair, encUnary_apply, encUnary_apply,
        List.length_replicate, List.length_replicate]
      have := bsm_le_n hd x; have := bsn_le_W x; dsimp only [bsW] at this ⊢; omega
    have hL_enc : (encList encBlockRow
        ((cartProdR (stageFactors d (effBlocks d x.1 x.2)
          (x.1.G.n - effBlocks d x.1 x.2 * d) (x.1.G.n - effBlocks d x.1 x.2 * d) p)).map
          fun w => (w.flatten, (List.range k).map fun c =>
            stageCount d x.1 (effBlocks d x.1 x.2) (x.1.G.n - effBlocks d x.1 x.2 * d)
              (x.1.G.n - effBlocks d x.1 x.2 * d) p c w))).length ≤
        2 * Ck * (bsN d x * bsW x ^ (e_bs + 1)) := by
      have hl := length_encList_le encBlockRow _ hrow; rw [hlen] at hl
      have h1 : 2 * (Ck * bsW x - 1) + 1 ≤ 2 * Ck * bsW x := by
        have : 2 * Ck * bsW x = 2 * (Ck * bsW x) := by ring
        omega
      have hpow : bsW x ≤ bsW x ^ (e_bs + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (bsW x)
      calc _ ≤ bsN d x * (2 * Ck * bsW x) := hl.trans (Nat.mul_le_mul_left _ h1)
        _ ≤ bsN d x * (2 * Ck * bsW x ^ (e_bs + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = 2 * Ck * (bsN d x * bsW x ^ (e_bs + 1)) := by ring
    have hst_enc : (encSt5 ((blockZetaStep k d)^[p] init5)).length ≤
        (2 * Ck + 11) * (bsN d x * bsW x ^ (e_bs + 1)) := by
      rw [hEq]; dsimp only [encSt5]; rw [length_encPair]; dsimp only
      have h11W : 10 * bsW x + 1 ≤ 11 * (bsN d x * bsW x ^ (e_bs + 1)) := by
        have h1 : 10 * bsW x + 1 ≤ 11 * bsW x := by have := bsW_pos x; omega
        have h2 : bsW x ≤ bsN d x * bsW x ^ (e_bs + 1) :=
          (Nat.le_self_pow (Nat.succ_ne_zero _) (bsW x)).trans
            (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
        calc 10 * bsW x + 1 ≤ 11 * bsW x := h1
          _ ≤ 11 * (bsN d x * bsW x ^ (e_bs + 1)) := Nat.mul_le_mul_left 11 h2
      have hdist : (2 * Ck + 11) * (bsN d x * bsW x ^ (e_bs + 1)) =
          2 * Ck * (bsN d x * bsW x ^ (e_bs + 1)) + 11 * (bsN d x * bsW x ^ (e_bs + 1)) := by ring
      omega
    have hmax : (encP5 ((blockZetaStep k d)^[p] init5).1).length +
        listMax (fun r => (encBlockRow r).length) ((blockZetaStep k d)^[p] init5).2 + 1 ≤
        C5 * bsW x := by
      rw [hEq]; dsimp only [Prod.fst, Prod.snd]
      have hlm := listMax_le (f := fun r => (encBlockRow r).length) hrow
      have hCk_eq : (7 * k + 8) * bsW x = Ck * bsW x := rfl
      rw [hCk_eq] at hlm
      have hdist : C5 * bsW x = Ck * bsW x + 6 * bsW x := by dsimp only [C5]; ring
      have := bsW_pos x; omega
    have hterm : (((blockZetaStep k d)^[p] init5).2.length + 1) *
        ((encP5 ((blockZetaStep k d)^[p] init5).1).length +
          listMax (fun r => (encBlockRow r).length) ((blockZetaStep k d)^[p] init5).2 + 1) ^ e_bs ≤
        2 * C5 ^ (e_bs + 1) * (bsN d x * bsW x ^ (e_bs + 1)) := by
      have h1 : ((blockZetaStep k d)^[p] init5).2.length + 1 ≤ 2 * bsN d x := by
        rw [hEq]; dsimp only [Prod.snd]; rw [hlen]; have := bsN_pos hd x; omega
      have h2 : ((encP5 ((blockZetaStep k d)^[p] init5).1).length +
          listMax (fun r => (encBlockRow r).length) ((blockZetaStep k d)^[p] init5).2 + 1) ^ e_bs ≤
          C5 ^ (e_bs + 1) * bsW x ^ (e_bs + 1) := by
        calc _ ≤ (C5 * bsW x) ^ e_bs := Nat.pow_le_pow_left hmax e_bs
          _ ≤ (C5 * bsW x) ^ (e_bs + 1) :=
              Nat.pow_le_pow_right (Nat.mul_pos (by dsimp [C5, Ck]; omega) (bsW_pos x))
                (Nat.le_succ _)
          _ = C5 ^ (e_bs + 1) * bsW x ^ (e_bs + 1) := Nat.mul_pow _ _ _
      calc _ ≤ (2 * bsN d x) * (C5 ^ (e_bs + 1) * bsW x ^ (e_bs + 1)) := Nat.mul_le_mul h1 h2
        _ = 2 * C5 ^ (e_bs + 1) * (bsN d x * bsW x ^ (e_bs + 1)) := by ring
    dsimp only [R5, K5]
    have hdist : (2 * C5 ^ (e_bs + 1) + 2 * Ck + 12) * (bsN d x * bsW x ^ (e_bs + 1)) =
        2 * C5 ^ (e_bs + 1) * (bsN d x * bsW x ^ (e_bs + 1)) +
        (2 * Ck + 11) * (bsN d x * bsW x ^ (e_bs + 1)) + 1 * (bsN d x * bsW x ^ (e_bs + 1)) := by
      ring
    omega
  have hit := ComputableInO.iterate hm'_O (hp5_O.prod hL1) hbs (R := R5) (Q := R5) (B := R5)
    (fun x p hp => (hinv x p hp).2) (fun x p hp => (hinv x p hp).2)
    (fun x p hp => (hinv x p hp).1)
  refine ⟨e5, ((ComputableInO.snd encP5 (encList encBlockRow)).comp hit).mono (5 * K5 + 24)
    (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set M := bsN d x * bsW x ^ e5
    have h1 : bsN d x * bsW x ^ em' ≤ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
    have h2 : bsN d x * bsW x ^ ep5 ≤ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
    have h3 : bsN d x * bsW x ^ e4 ≤ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
    have hm_W : effBlocks d x.1 x.2 + 1 ≤ 2 * bsW x := by
      have := bsm_le_n hd x; have := bsn_le_W x; have := bsW_pos x; omega
    have hR5 : (effBlocks d x.1 x.2 + 1) * (R5 x + R5 x) ≤ 4 * K5 * M := by
      have hpow : bsW x * bsW x ^ (e_bs + 1) ≤ bsW x ^ e5 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (bsW_pos x) (by omega)
      calc (effBlocks d x.1 x.2 + 1) * (R5 x + R5 x)
          = (effBlocks d x.1 x.2 + 1) * (2 * K5 * (bsN d x * bsW x ^ (e_bs + 1))) := by
              dsimp only [R5]; ring
        _ ≤ (2 * bsW x) * (2 * K5 * (bsN d x * bsW x ^ (e_bs + 1))) := Nat.mul_le_mul_right _ hm_W
        _ = 4 * K5 * (bsN d x * (bsW x * bsW x ^ (e_bs + 1))) := by ring
        _ ≤ 4 * K5 * M := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    have hencm : (encNat (effBlocks d x.1 x.2)).length ≤ bsW x := by
      have hlt : effBlocks d x.1 x.2 < 2 ^ x.1.G.n := (bsm_le_n hd x).trans_lt Nat.lt_two_pow_self
      have := length_encNat_le_of_lt_two_pow hlt; have := bsn_le_W x; omega
    have hsq : (effBlocks d x.1 x.2 + 1) * ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2 ≤
        8 * M := by
      have hsq1 : ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2 ≤ (2 * bsW x) ^ 2 :=
        Nat.pow_le_pow_left (by have := bsW_pos x; omega) 2
      have hsq2 : (effBlocks d x.1 x.2 + 1) * ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2 ≤
          8 * bsW x ^ 3 := by
        calc _ ≤ (2 * bsW x) * (2 * bsW x) ^ 2 := Nat.mul_le_mul hm_W hsq1
          _ = 8 * bsW x ^ 3 := by ring
      have hsq3 : bsW x ^ 3 ≤ bsW x ^ e5 := Nat.pow_le_pow_right (bsW_pos x) (by omega)
      calc _ ≤ 8 * bsW x ^ 3 := hsq2
        _ ≤ 8 * bsW x ^ e5 := Nat.mul_le_mul_left 8 hsq3
        _ ≤ 8 * M := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
    have hR5_s : R5 x ≤ K5 * M := by
      have : bsW x ^ (e_bs + 1) ≤ bsW x ^ e5 := Nat.pow_le_pow_right (bsW_pos x) (by omega)
      dsimp only [R5]; exact Nat.mul_le_mul_left K5 (Nat.mul_le_mul_left _ this)
    have hfin_st := (hinv x (effBlocks d x.1 x.2) le_rfl).1.trans hR5_s
    dsimp only [encSt5] at hfin_st
    have henc_s : (encNat (effBlocks d x.1 x.2)).length ≤ M :=
      hencm.trans ((Nat.le_self_pow (by omega) (bsW x)).trans
        (Nat.le_mul_of_pos_left _ (bsN_pos hd x)))
    first
      | exact block_mono_close (b := 4 * K5) (c := 15 + K5) (d := 0) (by
          have hdist : (effBlocks d x.1 x.2 + 1) *
              (R5 x + R5 x + ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2) =
              (effBlocks d x.1 x.2 + 1) * (R5 x + R5 x) +
              (effBlocks d x.1 x.2 + 1) * ((encNat (effBlocks d x.1 x.2)).length + 1) ^ 2 := by ring
          have h15 : (15 + K5) * M = 15 * M + K5 * M := by ring
          omega) (by omega) (by omega)
      | exact block_mono_close (b := 3 * K5) (c := 6) (d := 0) (by
          have h3K : 3 * K5 * M = 3 * (K5 * M) := by ring
          omega) (by omega) (by omega)

/-! ### Stage 6 & 7: inclusion-exclusion summation and final decision -/

/-- Multi-tape Turing-machine time and space complexity of `blockListColorDecide k d`:
for fixed `k` and `d ≥ 1`, `blockListColorDecide k d inst m` runs in time and space
`O(((2 ^ d - 1) ^ effBlocks d inst m * 2 ^ (inst.G.n - effBlocks d inst m * d)) *
   ((encListColorInstance inst).length + m + 1) ^ e)`. -/
theorem computableInO_blockListColorDecide (k d : ℕ) (hd : 1 ≤ d) :
    ∃ e, ComputableInO (fun x : ListColorInstance × ℕ => blockListColorDecide k d x.1 x.2)
      (encPair encListColorInstance encUnary) encBool
      (fun x => (2 ^ d - 1) ^ effBlocks d x.1 x.2 *
        2 ^ (x.1.G.n - effBlocks d x.1 x.2 * d) *
        ((encListColorInstance x.1).length + x.2 + 1) ^ e)
      (fun x => (2 ^ d - 1) ^ effBlocks d x.1 x.2 *
        2 ^ (x.1.G.n - effBlocks d x.1 x.2 * d) *
        ((encListColorInstance x.1).length + x.2 + 1) ^ e) := by
  obtain ⟨e5, hL2⟩ := computableInO_block_L2 k d hd
  let L2f : ListColorInstance × ℕ → List BlockRow := fun x =>
    ((blockZetaStep k d)^[effBlocks d x.1 x.2] ((x.1, effBlocks d x.1 x.2, 0),
      (singleZetaPass k)^[x.1.G.n - effBlocks d x.1 x.2 * d]
        ((extBit^[x.1.G.n - effBlocks d x.1 x.2 * d]
          ((extBlock d)^[effBlocks d x.1 x.2] [[]])).map
            (initBlockRow k d x.1 (effBlocks d x.1 x.2))))).2
  let Ck := 7 * k + 8
  have hL2_props : ∀ x,
      (L2f x).length = bsN d x ∧
      (∀ row ∈ L2f x, (encBlockRow row).length ≤ Ck * bsW x - 1) ∧
      (∀ row ∈ L2f x, ∀ v ∈ row.2, v ≤ bsN d x) := fun x => by
    have hEq : L2f x = (cartProdR (stageFactors d (effBlocks d x.1 x.2)
        (x.1.G.n - effBlocks d x.1 x.2 * d) (x.1.G.n - effBlocks d x.1 x.2 * d)
        (effBlocks d x.1 x.2))).map fun w =>
        (w.flatten, (List.range k).map fun c => stageCount d x.1 (effBlocks d x.1 x.2)
          (x.1.G.n - effBlocks d x.1 x.2 * d) (x.1.G.n - effBlocks d x.1 x.2 * d)
          (effBlocks d x.1 x.2) c w) := by
      dsimp only [L2f]; rw [iterate_extBlock, iterate_extBit,
        iterate_blockZetaStep_eq hd k x.1 (effBlocks d x.1 x.2)
          (x.1.G.n - effBlocks d x.1 x.2 * d) (effBlocks d x.1 x.2) le_rfl]
    rw [hEq]
    exact bsStage_props k d x (x.1.G.n - effBlocks d x.1 x.2 * d)
      (effBlocks d x.1 x.2) le_rfl le_rfl
  obtain ⟨d_opt, hopt_map⟩ := computableInO_streamMap (encA := encBlockRow) (encP := encUnit)
    (encB := encOption encBlockRow) (f := fun q : Unit × BlockRow => some q.2)
    ((optionSome encBlockRow).comp (snd encUnit encBlockRow))
  let e6a := max e5 (d_opt + 1)
  have hL2_sent : ComputableInO (fun x => (L2f x).map some ++ [none])
      bsEncIn (encList (encOption encBlockRow)) (fun x => bsN d x * bsW x ^ e6a)
      (fun x => bsN d x * bsW x ^ e6a) := by
    have hwrap : ComputableInO (fun x => ((), L2f x)) bsEncIn
        (encPair encUnit (encList encBlockRow))
        (fun x => bsN d x * bsW x ^ e6a) (fun x => bsN d x * bsW x ^ e6a) :=
      ((ComputableInO.const ()).prod hL2).mono 4
        (fun x => by
          have := bsIn_le x
          have he5m : bsN d x * bsW x ^ e5 ≤ bsN d x * bsW x ^ e6a :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
          have hWM : bsW x ≤ bsN d x * bsW x ^ e6a :=
            (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
          omega)
        (fun x => by
          have := bsIn_le x
          have he5m : bsN d x * bsW x ^ e5 ≤ bsN d x * bsW x ^ e6a :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
          have hWM : bsW x ≤ bsN d x * bsW x ^ e6a :=
            (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
          omega)
    have hms : ComputableInO (fun x => (L2f x).map some) bsEncIn (encList (encOption encBlockRow))
        (fun x => bsN d x * bsW x ^ e6a) (fun x => bsN d x * bsW x ^ e6a) := by
      refine ((hopt_map.comp hwrap).of_enc_eq fun _ => rfl).mono (2 * Ck ^ e6a + 4 * Ck + 8)
        (fun x => ?_) (fun x => ?_)
      all_goals
        set M := bsN d x * bsW x ^ e6a
        obtain ⟨hlen, hrow, _⟩ := hL2_props x
        have hCkW : 1 ≤ Ck * bsW x := Nat.mul_pos (by dsimp [Ck]; omega) (bsW_pos x)
        have he5m : bsN d x * bsW x ^ e5 ≤ M :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
        have henc : (encList encBlockRow (L2f x)).length ≤ 2 * Ck * M := by
          have hl := length_encList_le encBlockRow _ hrow; rw [hlen] at hl
          have h1 : 2 * (Ck * bsW x - 1) + 1 ≤ 2 * Ck * bsW x := by
            have : 2 * Ck * bsW x = 2 * (Ck * bsW x) := by ring
            omega
          have hpow : bsW x ≤ bsW x ^ e6a := Nat.le_self_pow (by omega) (bsW x)
          calc _ ≤ bsN d x * (2 * Ck * bsW x) := hl.trans (Nat.mul_le_mul_left _ h1)
            _ ≤ bsN d x * (2 * Ck * bsW x ^ e6a) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
            _ = 2 * Ck * M := by ring
        have hmax : listMax (fun r => (encBlockRow r).length) (L2f x) + 1 ≤ Ck * bsW x := by
          have := listMax_le hrow; omega
        have hterm : ((L2f x).length + 1) *
            (listMax (fun r => (encBlockRow r).length) (L2f x) + 1) ^ d_opt ≤
            2 * Ck ^ e6a * M := by
          have h1 : (L2f x).length + 1 ≤ 2 * bsN d x := by rw [hlen]; have := bsN_pos hd x; omega
          have h2 : (listMax (fun r => (encBlockRow r).length) (L2f x) + 1) ^ d_opt ≤
              Ck ^ e6a * bsW x ^ e6a := by
            calc _ ≤ (Ck * bsW x) ^ d_opt := Nat.pow_le_pow_left hmax d_opt
              _ ≤ (Ck * bsW x) ^ e6a := Nat.pow_le_pow_right hCkW (by omega)
              _ = Ck ^ e6a * bsW x ^ e6a := Nat.mul_pow _ _ _
          calc _ ≤ (2 * bsN d x) * (Ck ^ e6a * bsW x ^ e6a) := Nat.mul_le_mul h1 h2
            _ = 2 * Ck ^ e6a * M := by ring
        dsimp only [Function.comp_apply]
        rw [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, zero_add]
        dsimp only [Prod.snd]
        exact block_mono_close (b := 2 * Ck ^ e6a) (c := 2 * Ck + 2) (d := 2) (by
          have hdist : (2 * Ck + 2) * M = 2 * Ck * M + 2 * M := by ring
          omega) (by omega) (by omega)
    have hnone : ComputableInO (fun _ : ListColorInstance × ℕ => ([none] : List (Option BlockRow)))
        bsEncIn (encList (encOption encBlockRow)) (fun x => bsN d x * bsW x ^ e6a)
        (fun x => bsN d x * bsW x ^ e6a) :=
      (ComputableInO.const ([none] : List (Option BlockRow))).mono 4
        (fun x => by
          have := bsIn_le x
          have hWM : bsW x ≤ bsN d x * bsW x ^ e6a :=
            (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
          omega)
        (fun x => by
          have := bsIn_le x
          have hWM : bsW x ≤ bsN d x * bsW x ^ e6a :=
            (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
          omega)
    refine (ComputableInO.listAppend' hms hnone).mono (4 * Ck + 12) (fun x => ?_) (fun x => ?_)
    all_goals
      exact block_mono_close (b := 2) (c := 0) (d := 0) (by omega) (by omega) (by omega)
  have hinit_sum_p : ComputableInPolyTime
      (fun x : ListColorInstance × ℕ => (x.1.G.n, ((0 : ℕ), (0 : ℕ))))
      bsEncIn (encPair encUnary encIntPair) :=
    (computableInPolyTime_adjGraph_n_unary.comp
      (computableInPolyTime_listColor_G.comp (fst _ _))).prod (const (0, 0))
  obtain ⟨e_is, his_O⟩ := bsPoly_to_O hd hinit_sum_p
  let Csum := Ck + 6 * k + 16
  obtain ⟨c_sf, d_sf, hsf_ts⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encOption encBlockRow) (encS := encPair encUnary encIntPair) (encB := encIntPair)
    (encIn := encPair (encPair encUnary encIntPair) (encList (encOption encBlockRow)))
    (init := Prod.fst) (elems := Prod.snd) (fun _ => rfl)
    (computableInPolyTime_incExclNext k) (computableInPolyTime_incExclEmit k)
    (g := fun p => streamFoldEmit (incExclNext k) (incExclEmit k) p.1 p.2)
    (fun p => encList_streamFoldEmit encIntPair (incExclNext k) (incExclEmit k) p.1 p.2)
    (lMax := fun p =>
      max (listMax (fun o => (encOption encBlockRow o).length) p.2)
        (listMax (fun j => (encPair encUnary encIntPair
          (streamState p.1 (incExclNext k) p.2 j)).length) (List.range (p.2.length + 1))))
    (fun p j hj => le_trans
      (le_listMax (f := fun j => (encPair encUnary encIntPair
        (streamState p.1 (incExclNext k) p.2 j)).length)
        (List.mem_range.mpr (Nat.lt_succ_of_le hj)))
      (le_max_right _ _))
    (fun p j hj => le_trans
      (le_listMax (f := fun o => (encOption encBlockRow o).length) (List.getElem_mem hj))
      (le_max_left _ _))
  have hsf_O : ComputableInO
      (fun p : (ℕ × IntPair) × List (Option BlockRow) =>
        streamFoldEmit (incExclNext k) (incExclEmit k) p.1 p.2)
      (encPair (encPair encUnary encIntPair) (encList (encOption encBlockRow)))
      (encList encIntPair)
      (fun p => (encPair (encPair encUnary encIntPair) (encList (encOption encBlockRow)) p).length +
        (p.2.length + 1) *
          (max (listMax (fun o => (encOption encBlockRow o).length) p.2)
            (listMax (fun j => (encPair encUnary encIntPair
              (streamState p.1 (incExclNext k) p.2 j)).length)
              (List.range (p.2.length + 1))) + 1) ^ d_sf)
      (fun p => (encPair (encPair encUnary encIntPair) (encList (encOption encBlockRow)) p).length +
        (p.2.length + 1) *
          (max (listMax (fun o => (encOption encBlockRow o).length) p.2)
            (listMax (fun j => (encPair encUnary encIntPair
              (streamState p.1 (incExclNext k) p.2 j)).length)
              (List.range (p.2.length + 1))) + 1) ^ d_sf) := by
    have hT : (fun p : (ℕ × IntPair) × List (Option BlockRow) =>
        c_sf * ((encPair (encPair encUnary encIntPair) (encList (encOption encBlockRow)) p).length +
          (p.2.length + 1) *
            (max (listMax (fun o => (encOption encBlockRow o).length) p.2)
              (listMax (fun j => (encPair encUnary encIntPair
                (streamState p.1 (incExclNext k) p.2 j)).length)
                (List.range (p.2.length + 1))) + 1) ^ d_sf + 1)) ≼
        fun p =>
          (encPair (encPair encUnary encIntPair) (encList (encOption encBlockRow)) p).length +
          (p.2.length + 1) *
            (max (listMax (fun o => (encOption encBlockRow o).length) p.2)
              (listMax (fun j => (encPair encUnary encIntPair
                (streamState p.1 (incExclNext k) p.2 j)).length)
                (List.range (p.2.length + 1))) + 1) ^ d_sf :=
      ⟨2 * c_sf, fun p => by
        dsimp only
        set A := max (listMax (fun o => (encOption encBlockRow o).length) p.2)
          (listMax (fun j => (encPair encUnary encIntPair
            (streamState p.1 (incExclNext k) p.2 j)).length)
            (List.range (p.2.length + 1))) + 1
        have h1 : 1 ≤ (p.2.length + 1) * A ^ d_sf :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by dsimp only [A]; omega))
        nlinarith⟩
    have hS : (fun p : (ℕ × IntPair) × List (Option BlockRow) =>
        c_sf * ((max (listMax (fun o => (encOption encBlockRow o).length) p.2)
          (listMax (fun j => (encPair encUnary encIntPair
            (streamState p.1 (incExclNext k) p.2 j)).length)
            (List.range (p.2.length + 1))) + 1) ^ d_sf + 1)) ≼
        fun p =>
          (encPair (encPair encUnary encIntPair) (encList (encOption encBlockRow)) p).length +
          (p.2.length + 1) *
            (max (listMax (fun o => (encOption encBlockRow o).length) p.2)
              (listMax (fun j => (encPair encUnary encIntPair
                (streamState p.1 (incExclNext k) p.2 j)).length)
                (List.range (p.2.length + 1))) + 1) ^ d_sf :=
      ⟨2 * c_sf, fun p => by
        dsimp only
        set A := max (listMax (fun o => (encOption encBlockRow o).length) p.2)
          (listMax (fun j => (encPair encUnary encIntPair
            (streamState p.1 (incExclNext k) p.2 j)).length)
            (List.range (p.2.length + 1))) + 1
        have h1 : A ^ d_sf ≤ (p.2.length + 1) * A ^ d_sf :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h2 : 1 ≤ A ^ d_sf := Nat.pow_pos (by dsimp only [A]; omega)
        nlinarith⟩
    exact computableInO_of_ts_bigO hsf_ts hT hS ((BigOLe.of_le hsf_ts.length_le).trans hT)
  let e6 := max (max e_is e6a) (d_sf + 1)
  have htot_list : ComputableInO (fun x => [incExclSum k x.1.G.n (L2f x)])
      bsEncIn (encList encIntPair) (fun x => bsN d x * bsW x ^ e6)
      (fun x => bsN d x * bsW x ^ e6) := by
    refine ((hsf_O.comp (his_O.prod hL2_sent)).of_enc_eq fun x => by
      dsimp only [Function.comp_apply]
      rw [streamFoldEmit_incExcl, incExclSum_eq]).mono
      (3 * Csum ^ e6 + 4 * Ck + 32) (fun x => ?_) (fun x => ?_)
    all_goals
      set M := bsN d x * bsW x ^ e6
      obtain ⟨hlen, hrow, hval⟩ := hL2_props x
      have hism : bsN d x * bsW x ^ e_is ≤ M :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
      have he6am : bsN d x * bsW x ^ e6a ≤ M :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
      have hst_len : ∀ j, (encPair encUnary encIntPair
          (streamState (x.1.G.n, (0, 0)) (incExclNext k)
            ((L2f x).map some ++ [none]) j)).length ≤ Csum * bsW x - 1 := by
        intro j
        set st := streamState (x.1.G.n, (0, 0)) (incExclNext k) ((L2f x).map some ++ [none]) j
        have hfst : st.1 = x.1.G.n := streamState_incExcl_fst k x.1.G.n (0, 0) (L2f x) j
        have hbd : st.2.1 + st.2.2 ≤ bsN d x * (bsN d x + 1) ^ k := by
          have h0 := streamState_incExcl_bound k x.1.G.n (L2f x) (bsN d x) hval j
          rw [hlen] at h0; exact h0
        have hlt_pow : st.2.1 + st.2.2 < 2 ^ ((k + 1) * x.1.G.n + k + 1) := by
          have hN2 := bsN_le_2n d x
          have hN1 : bsN d x + 1 ≤ 2 ^ (x.1.G.n + 1) := by
            rw [pow_succ']; have := Nat.two_pow_pos x.1.G.n; omega
          have hpow : bsN d x * (bsN d x + 1) ^ k ≤ 2 ^ ((k + 1) * x.1.G.n + k) := by
            calc bsN d x * (bsN d x + 1) ^ k ≤ 2 ^ x.1.G.n * (2 ^ (x.1.G.n + 1)) ^ k :=
                  Nat.mul_le_mul hN2 (Nat.pow_le_pow_left hN1 k)
              _ = 2 ^ x.1.G.n * 2 ^ ((x.1.G.n + 1) * k) := by rw [← pow_mul]
              _ = 2 ^ (x.1.G.n + (x.1.G.n + 1) * k) := by rw [← pow_add]
              _ = 2 ^ ((k + 1) * x.1.G.n + k) := by congr 1; ring
          have hlt2 : 2 ^ ((k + 1) * x.1.G.n + k) < 2 ^ ((k + 1) * x.1.G.n + k + 1) := by
            rw [pow_succ']; have := Nat.two_pow_pos ((k + 1) * x.1.G.n + k); omega
          omega
        have hl1 := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt (Nat.le_add_right _ _) hlt_pow)
        have hl2 := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt (Nat.le_add_left _ _) hlt_pow)
        rw [length_encPair, hfst, encUnary_apply, List.length_replicate, length_encPair]
        have hpos : 1 ≤ Csum * bsW x := Nat.mul_pos (by dsimp [Csum, Ck]; omega) (bsW_pos x)
        have hsum_le : 2 * x.1.G.n + 1 + (2 * (encNat st.2.1).length + 1 +
            (encNat st.2.2).length) + 1 ≤ Csum * bsW x := by
          have := bsn_le_W x; have := bsW_pos x; dsimp only [Csum, Ck]; nlinarith
        omega
      have hopt_len : ∀ o ∈ (L2f x).map some ++ [none],
          (encOption encBlockRow o).length ≤ Csum * bsW x - 1 := by
        intro o ho
        rcases List.mem_append.mp ho with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨row, hrm, rfl⟩
          rw [encOption_some, List.length_cons]
          have hpos : 1 ≤ Csum * bsW x := Nat.mul_pos (by dsimp [Csum, Ck]; omega) (bsW_pos x)
          have hle1 : (encBlockRow row).length + 2 ≤ Csum * bsW x := by
            have hrb := (hrow row hrm).trans (Nat.sub_le _ _)
            dsimp only [Ck] at hrb
            have := bsW_pos x; dsimp only [Csum, Ck]; nlinarith
          omega
        · rw [List.mem_singleton.mp h2, encOption_none, List.length_nil]; omega
      have hmax : max (listMax (fun o => (encOption encBlockRow o).length)
          ((L2f x).map some ++ [none]))
          (listMax (fun j => (encPair encUnary encIntPair
            (streamState (x.1.G.n, (0, 0)) (incExclNext k)
              ((L2f x).map some ++ [none]) j)).length)
            (List.range (((L2f x).map some ++ [none]).length + 1))) + 1 ≤ Csum * bsW x := by
        have hm1 := listMax_le hopt_len
        have hm2 : listMax (fun j => (encPair encUnary encIntPair
            (streamState (x.1.G.n, (0, 0)) (incExclNext k)
              ((L2f x).map some ++ [none]) j)).length)
            (List.range (((L2f x).map some ++ [none]).length + 1)) ≤ Csum * bsW x - 1 :=
          listMax_le fun j _ => hst_len j
        have : 1 ≤ Csum * bsW x := Nat.mul_pos (by dsimp [Csum, Ck]; omega) (bsW_pos x)
        omega
      have hpair_enc : (encPair (encPair encUnary encIntPair) (encList (encOption encBlockRow))
          ((x.1.G.n, (0, 0)), (L2f x).map some ++ [none])).length ≤ (4 * Ck + 24) * M := by
        rw [length_encPair]; dsimp only
        have hst0 : (encPair encUnary encIntPair (x.1.G.n, (0, 0))).length ≤ 2 * bsW x + 8 := by
          rw [length_encPair, encUnary_apply, List.length_replicate, length_encPair]
          dsimp only [Prod.fst, Prod.snd]
          have h0 : (encNat 0).length ≤ 1 :=
            length_encNat_le_of_lt_two_pow (a := 0) (p := 1) (by decide)
          have := bsn_le_W x; omega
        have hl_sent : (encList (encOption encBlockRow) ((L2f x).map some ++ [none])).length ≤
            4 * Ck * M + 1 := by
          rw [encList_append, List.length_append]
          have hCkW : 1 ≤ Ck * bsW x := Nat.mul_pos (by dsimp [Ck]; omega) (bsW_pos x)
          have h1 := length_encList_le (encOption encBlockRow) ((L2f x).map some) (b := Ck * bsW x)
            fun o ho => by
              rcases List.mem_map.mp ho with ⟨row, hrm, rfl⟩
              rw [encOption_some, List.length_cons]
              have := hrow row hrm; omega
          rw [List.length_map, hlen] at h1
          have h2 : 2 * (Ck * bsW x) + 1 ≤ 4 * Ck * bsW x := by
            have : 4 * Ck * bsW x = 4 * (Ck * bsW x) := by ring
            omega
          have hpow : bsW x ≤ bsW x ^ e6 := Nat.le_self_pow (by omega) (bsW x)
          have hnone_l : (encList (encOption encBlockRow) [none]).length = 1 := by simp
          rw [hnone_l]
          calc _ ≤ bsN d x * (4 * Ck * bsW x) + 1 := by
                have := h1.trans (Nat.mul_le_mul_left _ h2); omega
            _ ≤ bsN d x * (4 * Ck * bsW x ^ e6) + 1 := by
                have := Nat.mul_le_mul_left (bsN d x) (Nat.mul_le_mul_left (4 * Ck) hpow); omega
            _ = 4 * Ck * M + 1 := by ring
        have hW_M : bsW x ≤ M :=
          (Nat.le_self_pow (by omega) (bsW x)).trans (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
        have h1_M : 1 ≤ M := Nat.mul_pos (bsN_pos hd x) (Nat.pow_pos (bsW_pos x))
        have hdist : (4 * Ck + 24) * M = 4 * Ck * M + 24 * M := by ring
        omega
      have hterm : (((L2f x).map some ++ [none]).length + 1) *
          (max (listMax (fun o => (encOption encBlockRow o).length) ((L2f x).map some ++ [none]))
            (listMax (fun j => (encPair encUnary encIntPair
              (streamState (x.1.G.n, (0, 0)) (incExclNext k)
                ((L2f x).map some ++ [none]) j)).length)
              (List.range (((L2f x).map some ++ [none]).length + 1))) + 1) ^ d_sf ≤
          3 * Csum ^ e6 * M := by
        have h1 : ((L2f x).map some ++ [none]).length + 1 ≤ 3 * bsN d x := by
          simp only [List.length_append, List.length_map, List.length_singleton, hlen]
          have := bsN_pos hd x; omega
        have h2 : (max (listMax (fun o => (encOption encBlockRow o).length)
            ((L2f x).map some ++ [none]))
            (listMax (fun j => (encPair encUnary encIntPair
              (streamState (x.1.G.n, (0, 0)) (incExclNext k)
                ((L2f x).map some ++ [none]) j)).length)
              (List.range (((L2f x).map some ++ [none]).length + 1))) + 1) ^ d_sf ≤
            Csum ^ e6 * bsW x ^ e6 := by
          calc _ ≤ (Csum * bsW x) ^ d_sf := Nat.pow_le_pow_left hmax d_sf
            _ ≤ (Csum * bsW x) ^ e6 :=
                Nat.pow_le_pow_right (Nat.mul_pos (by dsimp [Csum, Ck]; omega) (bsW_pos x))
                  (by omega)
            _ = Csum ^ e6 * bsW x ^ e6 := Nat.mul_pow _ _ _
        calc _ ≤ (3 * bsN d x) * (Csum ^ e6 * bsW x ^ e6) := Nat.mul_le_mul h1 h2
          _ = 3 * Csum ^ e6 * M := by ring
      dsimp only [Function.comp_apply]
      exact block_mono_close (b := 3 * Csum ^ e6) (c := 4 * Ck + 28) (d := 2) (by
        have hdist : (4 * Ck + 28) * M = (4 * Ck + 24) * M + 4 * M := by ring
        omega) (by omega) (by omega)
  have hfin_p : ComputableInPolyTime
      (fun l : List IntPair => !decide ((l.headD (0, 0)).1 = (l.headD (0, 0)).2))
      (encList encIntPair) encBool := by
    have hh : ComputableInPolyTime (fun l : List IntPair => l.headD (0, 0))
        (encList encIntPair) encIntPair := listHeadDWithInput id' (const (0, 0))
    exact bool_not.comp (computableInPolyTime_natEq_binary
      ((fst encNat encNat).comp hh) ((snd encNat encNat).comp hh))
  obtain ⟨Tf, Sf, hTf, hSf, hfin_O⟩ := hfin_p.exists_computableInO
  obtain ⟨cf, df, hcf⟩ := (hTf.add hSf).exists_le
  let e7 := max e6 df
  refine ⟨e7, ((hfin_O.comp htot_list).of_enc_eq fun x => by
    dsimp only [Function.comp_apply, List.headD_cons]
    rw [blockListColorDecide_eq]; rfl).mono (cf * (2 * Csum + 2) ^ df + 4)
    (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set M := bsN d x * bsW x ^ e7
    have he6m : bsN d x * bsW x ^ e6 ≤ M :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
    obtain ⟨hlen, _, hval⟩ := hL2_props x
    have htot_enc : (encList encIntPair [incExclSum k x.1.G.n (L2f x)]).length + 1 ≤
        (2 * Csum + 2) * bsW x := by
      have hst_bd := streamState_incExcl_bound k x.1.G.n (L2f x) (bsN d x) hval (L2f x).length
      have hst_eq : (streamState (x.1.G.n, (0, 0)) (incExclNext k)
          ((L2f x).map some ++ [none]) (L2f x).length).2 = incExclSum k x.1.G.n (L2f x) := by
        unfold streamState
        have htk : ((L2f x).map some ++ [none]).take (L2f x).length = (L2f x).map some := by
          rw [List.take_left' (by simp)]
        rw [htk, incExclSum_eq]
        have hgen : ∀ (xs : List BlockRow) (acc : IntPair),
            ((xs.map some).foldl (fun s o => incExclNext k (s, o)) (x.1.G.n, acc)).2 =
              xs.foldl (incExclAcc k x.1.G.n) acc := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons r xs ih =>
            intro acc
            rw [List.map_cons, List.foldl_cons, incExclNext_eq]
            exact ih (incExclAcc k x.1.G.n acc r)
        exact hgen (L2f x) (0, 0)
      dsimp only at hst_bd
      rw [hst_eq, hlen] at hst_bd
      have hlt_pow : (incExclSum k x.1.G.n (L2f x)).1 + (incExclSum k x.1.G.n (L2f x)).2 <
          2 ^ ((k + 1) * x.1.G.n + k + 1) := by
        have hN2 := bsN_le_2n d x
        have hN1 : bsN d x + 1 ≤ 2 ^ (x.1.G.n + 1) := by
          rw [pow_succ']; have := Nat.two_pow_pos x.1.G.n; omega
        have hpow : bsN d x * (bsN d x + 1) ^ k ≤ 2 ^ ((k + 1) * x.1.G.n + k) := by
          calc bsN d x * (bsN d x + 1) ^ k ≤ 2 ^ x.1.G.n * (2 ^ (x.1.G.n + 1)) ^ k :=
                Nat.mul_le_mul hN2 (Nat.pow_le_pow_left hN1 k)
            _ = 2 ^ x.1.G.n * 2 ^ ((x.1.G.n + 1) * k) := by rw [← pow_mul]
            _ = 2 ^ (x.1.G.n + (x.1.G.n + 1) * k) := by rw [← pow_add]
            _ = 2 ^ ((k + 1) * x.1.G.n + k) := by congr 1; ring
        have hlt2 : 2 ^ ((k + 1) * x.1.G.n + k) < 2 ^ ((k + 1) * x.1.G.n + k + 1) := by
          rw [pow_succ']; have := Nat.two_pow_pos ((k + 1) * x.1.G.n + k); omega
        omega
      have hl1 := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt (Nat.le_add_right _ _) hlt_pow)
      have hl2 := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt (Nat.le_add_left _ _) hlt_pow)
      simp only [encList_cons, encList_nil, List.append_nil, length_frame, length_encPair]
      have := bsn_le_W x; have := bsW_pos x; dsimp only [Csum, Ck]; nlinarith
    have hfin_bd : Tf [incExclSum k x.1.G.n (L2f x)] + Sf [incExclSum k x.1.G.n (L2f x)] ≤
        cf * (2 * Csum + 2) ^ df * M := by
      have h1 := hcf [incExclSum k x.1.G.n (L2f x)]
      have h2 : ((encList encIntPair [incExclSum k x.1.G.n (L2f x)]).length + 1) ^ df ≤
          (2 * Csum + 2) ^ df * bsW x ^ e7 := by
        calc _ ≤ ((2 * Csum + 2) * bsW x) ^ df := Nat.pow_le_pow_left htot_enc df
          _ = (2 * Csum + 2) ^ df * bsW x ^ df := Nat.mul_pow _ _ _
          _ ≤ (2 * Csum + 2) ^ df * bsW x ^ e7 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bsW_pos x) (by omega))
      calc _ ≤ cf * ((encList encIntPair [incExclSum k x.1.G.n (L2f x)]).length + 1) ^ df := h1
        _ ≤ cf * ((2 * Csum + 2) ^ df * bsW x ^ e7) := Nat.mul_le_mul_left cf h2
        _ = cf * (2 * Csum + 2) ^ df * bsW x ^ e7 := by ring
        _ ≤ cf * (2 * Csum + 2) ^ df * M :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (bsN_pos hd x))
    have hMeq : (2 ^ d - 1) ^ effBlocks d x.1 x.2 * 2 ^ (x.1.G.n - effBlocks d x.1 x.2 * d) *
        ((encListColorInstance x.1).length + x.2 + 1) ^ e7 = M := rfl
    rw [hMeq]
    exact block_mono_close (b := cf * (2 * Csum + 2) ^ df) (c := 2) (d := 0)
      (by omega) (by omega) (by omega)

end Papers.arxiv_2607_27159
