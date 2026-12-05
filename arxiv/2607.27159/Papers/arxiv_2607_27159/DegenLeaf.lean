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

public import Papers.arxiv_2607_27159.DegenProb

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leaf Evaluator and Coin-Length Preparation for `Lemma lem:degen` (`main.tex:255-338`)

This module supplies the leaf-level and coin-length primitives for `Lemma lem:degen`
(*Speedup for many mostly-light neighborhoods*, `main.tex:255-338`):

1. `degenDegree` (`d(k, c) = 2 ^ (k + 4) * (c + 1) * (k + c + 4)`) and the reusable unary
   exponentiation certificate `computableInO_unary_two_pow`,
2. `degenEvalLeaf` (Base Case 1 via `queryForcing` and Base Case 2 via `degenBase2`), with
   unconditional soundness, completeness, and linear-in-`H` multi-tape TM complexity, and
3. `degenCoinLen` with decoupled exponential degree `d_exp` (independent of `D_lam`).

The full verifier iteration lives in `DegenVerifier.lean`, and parameter selection plus
`lemma_degen_raw` / `lemma_degen` live in `Degen.lean`.

## Main definitions

* `Papers.arxiv_2607_27159.degenDegree`: explicit degree lower bound `d(k, c)`.
* `Papers.arxiv_2607_27159.degenEvalLeaf`: leaf evaluator (Base Cases 1 & 2).
* `Papers.arxiv_2607_27159.degenCoinLen`: exact unary coin length of `Lemma lem:degen`.

## Main results

* `Papers.arxiv_2607_27159.computableInO_unary_two_pow`: unary `m ↦ 2 ^ m` in `O((2^m + 1)^d)`.
* `Papers.arxiv_2607_27159.degenEvalLeaf_sound`, `degenEvalLeaf_complete`,
  `computableInO_degenEvalLeaf`: correctness and complexity of leaf evaluation.
* `Papers.arxiv_2607_27159.computableInO_degenCoinLen`: coin-length complexity.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Explicit degree threshold, profile projections, and unary `2 ^ m` helper -/

/-- Explicit degree lower bound `d(k, c) = 2 ^ (k + 4) * (c + 1) * (k + c + 4)` for
`Lemma lem:degen` (`main.tex:256, 327-329`). -/
def degenDegree (k c : ℕ) : ℕ :=
  2 ^ (k + 4) * (c + 1) * (k + c + 4)

/-- Equation lemma for `degenDegree`. -/
theorem degenDegree_eq (k c : ℕ) :
    degenDegree k c = 2 ^ (k + 4) * (c + 1) * (k + c + 4) := by
  unfold degenDegree; rfl

/-- `c < degenDegree k c` for all `k, c : ℕ`. -/
theorem lt_degenDegree (k c : ℕ) : c < degenDegree k c := by
  dsimp only [degenDegree]
  have h16 : 16 ≤ 2 ^ (k + 4) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : 16 * (c + 1) * 4 ≤ 2 ^ (k + 4) * (c + 1) * (k + c + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right (c + 1) h16) (by omega)
  omega

/-- Polynomial-time projection `x ↦ x.G` on `ProfileInput k`. -/
theorem computableInPolyTime_profileInput_G (k : ℕ) :
    ComputableInPolyTime (fun x : ProfileInput k => x.G)
      (encProfileInput k) AdjGraph.encAdjGraph :=
  (fst AdjGraph.encAdjGraph (encList encUnary)).comp
    (ComputableInPolyTime.of_eq fun x => (encProfileInput_apply x).symm)

/-- Polynomial-time projection `x ↦ profileCountsList x.p` on `ProfileInput k`. -/
theorem computableInPolyTime_profileInput_counts (k : ℕ) :
    ComputableInPolyTime (fun x : ProfileInput k => profileCountsList x.p)
      (encProfileInput k) (encList encUnary) :=
  (snd AdjGraph.encAdjGraph (encList encUnary)).comp
    (ComputableInPolyTime.of_eq fun x => (encProfileInput_apply x).symm)

/-- Quadratic upper bound `(encProfileInput k x).length + 1 ≤ (5 * k + 32) * (x.G.n + 1) ^ 2`. -/
theorem length_encProfileInput_poly (k : ℕ) (x : ProfileInput k) :
    (encProfileInput k x).length + 1 ≤ (5 * k + 32) * (x.G.n + 1) ^ 2 := by
  have h := length_encProfileInput_le x
  have hsq : (x.G.n + 1) ^ 2 = x.G.n ^ 2 + 2 * x.G.n + 1 := by ring
  have hprod : (5 * k + 32) * (x.G.n + 1) ^ 2 =
      (5 * k + 32) * x.G.n ^ 2 + (10 * k + 64) * x.G.n + (5 * k + 32) := by ring
  have hm1 : 2 * x.G.n ^ 2 ≤ (5 * k + 32) * x.G.n ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (2 * k + 5) * x.G.n ≤ (10 * k + 64) * x.G.n := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Computing `m ↦ 2 ^ m` in unary (`encUnary → encUnary`) via `m` doublings in time and space
`O((2 ^ m + 1) ^ d)` for an absolute constant `d`. -/
theorem computableInO_unary_two_pow :
    ∃ d, ComputableInO (fun m : ℕ => 2 ^ m) encUnary encUnary
      (fun m => (2 ^ m + 1) ^ d) (fun m => (2 ^ m + 1) ^ d) := by
  have hstep : ComputableInPolyTime (fun s : ℕ => s + s) encUnary encUnary :=
    unary_add' id' id'
  obtain ⟨d_a, _, ha_deg⟩ := hstep.exists_degree
  obtain ⟨d_b, _, hb_deg⟩ := unary_to_binary.exists_degree
  have hiter_eq : ∀ j : ℕ, (fun s : ℕ => s + s)^[j] 1 = 2 ^ j := by
    intro j; induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, Nat.mul_two]
  have hiter := ComputableInO.iterate hb_deg.inO
    (ComputableInO.const (encIn := encUnary) (encMid := encUnary) (1 : ℕ)) ha_deg.inO
    (R := fun m => (2 ^ m + 1) ^ d_a) (Q := fun m => (2 ^ m + 1) ^ d_a)
    (B := fun m => 2 ^ m)
    (fun m j hj => by
      rw [hiter_eq j, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.pow_le_pow_right (by omega) hj)) d_a)
    (fun m j hj => by
      rw [hiter_eq j, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.pow_le_pow_right (by omega) hj)) d_a)
    (fun m j hj => by
      rw [hiter_eq j, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_right (by omega) hj)
  have hiter' : ComputableInO (fun m : ℕ => 2 ^ m) encUnary encUnary _ _ :=
    hiter.of_enc_eq fun m => by rw [hiter_eq m]
  let d := max d_b (max d_a 2) + 3
  refine ⟨d, hiter'.mono 16 (fun m => ?_) (fun m => ?_)⟩
  all_goals
    have hm_le : m + 1 ≤ 2 ^ m + 1 := Nat.succ_le_succ Nat.lt_two_pow_self.le
    have h2m1 : 1 ≤ 2 ^ m + 1 := Nat.succ_pos _
    have hb_le : ((encUnary m).length + 1) ^ d_b ≤ (2 ^ m + 1) ^ d := by
      rw [encUnary_apply, List.length_replicate]
      exact (Nat.pow_le_pow_left hm_le d_b).trans (Nat.pow_le_pow_right h2m1 (by omega))
    have hlen_u : (encUnary m).length ≤ (2 ^ m + 1) ^ d := by
      rw [encUnary_apply, List.length_replicate]
      exact (Nat.le_succ m).trans
        (hm_le.trans (Nat.le_self_pow (by omega) (2 ^ m + 1)))
    have hnat_len : (encNat m).length ≤ m + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ m)
    have hnat_sq : ((encNat m).length + 1) ^ 2 ≤ 4 * (2 ^ m + 1) ^ 2 := by
      have h1 : (encNat m).length + 1 ≤ 2 * (2 ^ m + 1) := by omega
      calc _ ≤ (2 * (2 ^ m + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * (2 ^ m + 1) ^ 2 := by ring
    have hloop_in : (2 ^ m + 1) ^ d_a + 2 ^ m + ((encNat m).length + 1) ^ 2 ≤
        6 * (2 ^ m + 1) ^ (max d_b (max d_a 2)) := by
      have h1 : (2 ^ m + 1) ^ d_a ≤ (2 ^ m + 1) ^ (max d_b (max d_a 2)) :=
        Nat.pow_le_pow_right h2m1 (by omega)
      have h2 : 2 ^ m ≤ (2 ^ m + 1) ^ (max d_b (max d_a 2)) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
      have h3 : (2 ^ m + 1) ^ 2 ≤ (2 ^ m + 1) ^ (max d_b (max d_a 2)) :=
        Nat.pow_le_pow_right h2m1 (by omega)
      omega
    have hloop : (m + 1) * ((2 ^ m + 1) ^ d_a + 2 ^ m + ((encNat m).length + 1) ^ 2) ≤
        6 * (2 ^ m + 1) ^ d := by
      calc _ ≤ (2 ^ m + 1) * (6 * (2 ^ m + 1) ^ (max d_b (max d_a 2))) :=
            Nat.mul_le_mul hm_le hloop_in
        _ = 6 * (2 ^ m + 1) ^ (max d_b (max d_a 2) + 1) := by rw [pow_succ']; ring
        _ ≤ 6 * (2 ^ m + 1) ^ d :=
            Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right h2m1 (by omega))
    have hsub : (2 ^ m + 1) ^ d_a + 2 ^ m + (encNat m).length ≤
        (m + 1) * ((2 ^ m + 1) ^ d_a + 2 ^ m + ((encNat m).length + 1) ^ 2) := by
      have h1 : (encNat m).length ≤ ((encNat m).length + 1) ^ 2 := by
        rw [sq]; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      exact (by omega : _ ≤ (2 ^ m + 1) ^ d_a + 2 ^ m + ((encNat m).length + 1) ^ 2).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
    omega

/-! ### Leaf evaluator `degenEvalLeaf` (Base Cases 1 & 2) -/

/-- Leaf evaluator of `Lemma lem:degen`: checks Base Case 1 via `queryForcing` and Base Case 2 via
`degenBase2`, guarding Base Case 2 by `|W| ≤ 2 ^ k * thresh` for uniform resource bounds. -/
def degenEvalLeaf (k num den d : ℕ) (alg_z : ListColorInstance → Bool)
    (H : ForcingTable) (x : ProfileInput k) (thresh : ℕ) (W : List (List Bool)) : Bool :=
  if isDegenBase1 k num den x thresh W then
    let r_idx := min (2 ^ k - 1) ((largePalettes k num den x thresh W).getD 0 0)
    let A_mask := (List.range x.G.n).map fun v => (W.getD r_idx []).getD v false
    let R_bits := (lexBounded k k).getD r_idx []
    if decide (thresh ≤ bitWeight A_mask) then
      queryForcing k H ⟨x.G, x.p, setOfBits x.G.n A_mask, finsetOfPalette k R_bits⟩
    else false
  else if isDegenBase2 d x.G W && decide ((assignedVerts x.G.n W).length ≤ 2 ^ k * thresh) then
    degenBase2 k alg_z x.G W
  else false

/-- Unconditional soundness of `degenEvalLeaf`. -/
theorem degenEvalLeaf_sound {k num den d : ℕ} (hk : 1 ≤ k) {alg_z : ListColorInstance → Bool}
    (hsound_z : ∀ inst, alg_z inst = true → HasListColoringAdj k inst)
    {x : ProfileInput k} {thresh : ℕ} {W : List (List Bool)}
    (hacc : degenEvalLeaf k num den d alg_z (preprocessForcing k num den x) x thresh W = true) :
    Nonempty (x.G.toSimpleGraph.Coloring (Fin k)) := by
  dsimp only [degenEvalLeaf] at hacc
  split_ifs at hacc with hb1 hth hb2
  · have hcon := queryForcing_sound (num := num) (den := den)
      (x := ⟨x.G, x.p, setOfBits x.G.n ((List.range x.G.n).map fun v =>
        (W.getD (min (2 ^ k - 1) ((largePalettes k num den x thresh W).getD 0 0)) []).getD v false),
        finsetOfPalette k ((lexBounded k k).getD
          (min (2 ^ k - 1) ((largePalettes k num den x thresh W).getD 0 0)) [])⟩) hacc
    obtain ⟨col, _, _⟩ := hasConstrainedProfileColoring_iff.mp hcon
    exact ⟨col⟩
  · exact degenBase2_sound hk hsound_z hacc

/-- Completeness of `degenEvalLeaf` on any coloring-consistent Base Case 1 or Base Case 2 leaf. -/
theorem degenEvalLeaf_complete {k num den d D_lam : ℕ} (hk : 1 ≤ k) (hD1 : 1 ≤ D_lam)
    {alg_z : ListColorInstance → Bool}
    (hcorr_z : ∀ inst, isFracBounded 2 d inst.G = true →
      (alg_z inst = true ↔ HasListColoringAdj k inst))
    {x : ProfileInput k} (hn : 1 ≤ x.G.n)
    {col : x.G.toSimpleGraph.Coloring (Fin k)} (hcol_p : ColoringHasProfile col x.p)
    {W : List (List Bool)}
    (hc : ConsistentWithColoring x.G x.p ((num * x.G.n) / den) col W)
    (hbase : isDegenBase1 k num den x ((x.G.n + D_lam - 1) / D_lam) W = true ∨
      isDegenBase2 d x.G W = true) :
    degenEvalLeaf k num den d alg_z (preprocessForcing k num den x) x
      ((x.G.n + D_lam - 1) / D_lam) W = true := by
  set thresh := (x.G.n + D_lam - 1) / D_lam
  dsimp only [degenEvalLeaf]
  by_cases hb1 : isDegenBase1 k num den x thresh W = true
  · simp only [hb1, ↓reduceIte]
    have hlp_pos : 0 < (largePalettes k num den x thresh W).length := by
      rw [isDegenBase1_eq, decide_eq_true_eq] at hb1; exact hb1
    set r0 := (largePalettes k num den x thresh W).getD 0 0
    have hr0_mem : r0 ∈ largePalettes k num den x thresh W := by
      dsimp only [r0]; rw [List.getD_eq_getElem _ 0 hlp_pos]; exact List.getElem_mem hlp_pos
    obtain ⟨hr0_lt, hr0_wt, hr0_cnt⟩ := mem_largePalettes_iff.mp hr0_mem
    have hmin_r : min (2 ^ k - 1) r0 = r0 := Nat.min_eq_right (by omega)
    rw [hmin_r]
    have hrl : r0 < W.length := hc.len.symm ▸ hr0_lt
    have hml : (W.getD r0 []).length = x.G.n := by
      rw [List.getD_eq_getElem _ _ hrl]; exact hc.row_len _ (List.getElem_mem hrl)
    have hAmask_eq : ((List.range x.G.n).map fun v => (W.getD r0 []).getD v false) =
        W.getD r0 [] := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range, hml])
        fun i hi1 hi2 => ?_
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ false hi2]
    have htake_eq : (W.getD r0 []).take x.G.n = W.getD r0 [] := List.take_of_length_le hml.le
    rw [hAmask_eq]
    rw [htake_eq] at hr0_wt
    simp only [hr0_wt, decide_true, ↓reduceIte]
    have hlex_len : (lexBounded k k).length = 2 ^ k := by
      rw [length_lexBounded, Nat.sum_range_choose]
    have hRlen : ((lexBounded k k).getD r0 []).length = k := by
      have hr0_lex : r0 < (lexBounded k k).length := hlex_len.symm ▸ hr0_lt
      rw [List.getD_eq_getElem _ _ hr0_lex]
      exact (mem_lexBounded_iff.mp (List.getElem_mem hr0_lex)).1
    have hRcnt_eq : x.p.paletteCount (finsetOfPalette k ((lexBounded k k).getD r0 [])) =
        paletteCountBits k (profileCountsList x.p) ((lexBounded k k).getD r0 []) := by
      have hfull : (finsetOfPalette k ((lexBounded k k).getD r0 [])).filter
          (fun i : Fin k => i.val < k) = finsetOfPalette k ((lexBounded k k).getD r0 []) :=
        Finset.filter_eq_self.mpr fun i _ => i.isLt
      have h := paletteCountBits_eq x.p (finsetOfPalette k ((lexBounded k k).getD r0 [])) le_rfl
      rw [paletteBits_finsetOfPalette hRlen, hfull] at h
      exact h.symm
    have hdom : x.p.paletteCount (finsetOfPalette k ((lexBounded k k).getD r0 [])) ≤
        (num * x.G.n) / den := hRcnt_eq ▸ hr0_cnt
    rw [queryForcing_correct (x := ⟨x.G, x.p, setOfBits x.G.n (W.getD r0 []),
      finsetOfPalette k ((lexBounded k k).getD r0 [])⟩) (Or.inl hdom),
      hasConstrainedProfileColoring_iff]
    refine ⟨col, hcol_p, fun v hv => (hc.color_in r0 hr0_lt v (mem_setOfBits_iff.mp hv)).1⟩
  · have hb1f : isDegenBase1 k num den x thresh W = false := Bool.eq_false_iff.mpr hb1
    have hb2 : isDegenBase2 d x.G W = true := hbase.resolve_left hb1
    have hW_lt : (assignedVerts x.G.n W).length < 2 ^ k * thresh :=
      (assigned_bounds_of_not_base1 hD1 hn hc hb1f).2.1
    simp only [hb1f, hb2, hW_lt.le, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    exact degenBase2_complete hk hcorr_z hb2 col

/-- Multi-tape TM complexity of `degenEvalLeaf` (linear in `|enc H|`, using monotone `R_z`). -/
theorem computableInO_degenEvalLeaf (k num den d : ℕ) (hk : 1 ≤ k)
    (alg_z : ListColorInstance → Bool) (Tz Sz : ListColorInstance → ℕ) (R_z : ℕ → ℕ)
    (halg : ComputableInO alg_z encListColorInstance encBool Tz Sz)
    (hRz : ∀ inst, inst.lists.length = inst.G.n → (∀ l ∈ inst.lists, l.length = k) →
      Tz inst ≤ R_z inst.G.n ∧ Sz inst ≤ R_z inst.G.n)
    (hRz_mono : Monotone R_z) :
    ∃ d_e, ComputableInO
      (fun p : ForcingTable × ((ProfileInput k × ℕ) × List (List Bool)) =>
        degenEvalLeaf k num den d alg_z p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair encForcingTable
        (encPair (encPair (encProfileInput k) encUnary) (encList encBits)))
      encBool
      (fun p =>
        (2 ^ (p.2.1.1.G.n - p.2.1.2) + p.1.length +
          (k ^ (2 ^ k * p.2.1.2) + 1) * (R_z p.2.1.1.G.n + 1) + 1) *
        (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 +
          p.2.2.length + listMax List.length p.2.2 + p.2.1.2 + 1) ^ d_e +
        (encForcingTable p.1).length)
      (fun p =>
        (2 ^ (p.2.1.1.G.n - p.2.1.2) + p.1.length +
          (k ^ (2 ^ k * p.2.1.2) + 1) * (R_z p.2.1.1.G.n + 1) + 1) *
        (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 +
          p.2.2.length + listMax List.length p.2.2 + p.2.1.2 + 1) ^ d_e +
        (encForcingTable p.1).length) := by
  let encSmall := encPair (encPair (encProfileInput k) encUnary) (encList encBits)
  let encIn := encPair encForcingTable encSmall
  have hx : ComputableInPolyTime (fun s : (ProfileInput k × ℕ) × List (List Bool) => s.1.1)
      encSmall (encProfileInput k) := (fst _ _).comp (fst _ _)
  have hth : ComputableInPolyTime (fun s : (ProfileInput k × ℕ) × List (List Bool) => s.1.2)
      encSmall encUnary := (snd _ _).comp (fst _ _)
  have hW : ComputableInPolyTime (fun s : (ProfileInput k × ℕ) × List (List Bool) => s.2)
      encSmall (encList encBits) := snd _ _
  have hG := (computableInPolyTime_profileInput_G k).comp hx
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hb1 := (computableInPolyTime_isDegenBase1 k num den).comp id'
  have hb2_raw := (computableInPolyTime_isDegenBase2 d).comp (hG.prod hW)
  have hW_len := (ComputableInPolyTime.length (enc := encUnary)).comp
    (computableInPolyTime_assignedVerts.comp (hn.prod hW))
  have hW_guard := unary_le' hW_len (unary_mul' (const (2 ^ k)) hth)
  have hb2 := bool_and' hb2_raw hW_guard
  have hlp0 : ComputableInPolyTime
      (fun s : (ProfileInput k × ℕ) × List (List Bool) =>
        (largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0) encSmall encUnary :=
    listGetDWithInput ((computableInPolyTime_largePalettes k num den).comp id') (const 0) 0
  have hr_idx : ComputableInPolyTime
      (fun s : (ProfileInput k × ℕ) × List (List Bool) =>
        min (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0))
      encSmall encUnary :=
    ((unary_le' (const (2 ^ k - 1)) hlp0).ite' (const (2 ^ k - 1)) hlp0).of_enc_eq fun s => by
      congr 1; simp [min_def]
  have hWrow := listGetDWithInput hW hr_idx []
  have hAmask : ComputableInPolyTime
      (fun s : (ProfileInput k × ℕ) × List (List Bool) =>
        (List.range s.1.1.G.n).map fun v =>
          (s.2.getD (min (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0))
            []).getD v false)
      encSmall encBits :=
    mapToBitsWithInput (unary_range' hn)
      (bitsGetDWithInput (hWrow.comp (fst encSmall encUnary)) (snd encSmall encUnary) false)
  have hRbits : ComputableInPolyTime
      (fun s : (ProfileInput k × ℕ) × List (List Bool) =>
        (lexBounded k k).getD
          (min (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0)) [])
      encSmall encBits :=
    listGetDWithInput (encA := encBits) (const (lexBounded k k)) hr_idx []
  have hth_ok : ComputableInPolyTime
      (fun s : (ProfileInput k × ℕ) × List (List Bool) =>
        decide (s.1.2 ≤ bitWeight ((List.range s.1.1.G.n).map fun v =>
          (s.2.getD (min (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0))
            []).getD v false)))
      encSmall encBool :=
    unary_le' hth (computableInPolyTime_bitWeight.comp hAmask)
  let mkQuery (s : (ProfileInput k × ℕ) × List (List Bool)) : ForcingQueryInput k :=
    let r_idx := min (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0)
    let A_mask := (List.range s.1.1.G.n).map fun v => (s.2.getD r_idx []).getD v false
    let R_bits := (lexBounded k k).getD r_idx []
    ⟨s.1.1.G, s.1.1.p, setOfBits s.1.1.G.n A_mask, finsetOfPalette k R_bits⟩
  have hmkQ : ComputableInPolyTime mkQuery encSmall (encForcingQueryInput k) :=
    (hx.prod (hAmask.prod hRbits)).of_enc_eq fun s => by
      dsimp only [mkQuery, Function.comp_apply]
      rw [encForcingQueryInput_apply]
      have hAlen : ((List.range s.1.1.G.n).map fun v =>
          (s.2.getD (min (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0))
            []).getD v false).length = s.1.1.G.n := by simp
      have hlex_len : (lexBounded k k).length = 2 ^ k := by
        rw [length_lexBounded, Nat.sum_range_choose]
      have hr_lt : min (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0) <
          (lexBounded k k).length := by
        rw [hlex_len]
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have := Nat.min_le_left (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0)
        omega
      have hRlen : ((lexBounded k k).getD
          (min (2 ^ k - 1) ((largePalettes k num den s.1.1 s.1.2 s.2).getD 0 0)) []).length =
          k := by
        rw [List.getD_eq_getElem _ _ hr_lt]
        exact (mem_lexBounded_iff.mp (List.getElem_mem hr_lt)).1
      rw [bitsOfFinset_setOfBits hAlen, paletteBits_finsetOfPalette hRlen]
  obtain ⟨d_b1, _, hb1_deg⟩ := hb1.exists_degree
  obtain ⟨d_b2, _, hb2_deg⟩ := hb2.exists_degree
  obtain ⟨d_th, _, hth_deg⟩ := hth_ok.exists_degree
  obtain ⟨d_q, _, hq_deg⟩ := hmkQ.exists_degree
  obtain ⟨d_gw, _, hgw_deg⟩ := (hG.prod hW).exists_degree
  obtain ⟨d_qf, hqf⟩ := computableInO_queryForcing k
  obtain ⟨d_b, hb2_o⟩ := computableInO_degenBase2 k alg_z Tz Sz R_z halg hRz
  have hfst : ComputableInO
      (fun p : ForcingTable × ((ProfileInput k × ℕ) × List (List Bool)) => p.1)
      encIn encForcingTable (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.fst encForcingTable encSmall
  have hsnd : ComputableInO
      (fun p : ForcingTable × ((ProfileInput k × ℕ) × List (List Bool)) => p.2)
      encIn encSmall (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.snd encForcingTable encSmall
  have hbr1_in := hqf.comp (hfst.prod (hq_deg.inO.comp hsnd))
  have hbr1 := ComputableInO.ite (hth_deg.inO.comp hsnd) hbr1_in
    (ComputableInO.const (encIn := encIn) (encMid := encBool) false)
  have hbr2 := ComputableInO.ite (hb2_deg.inO.comp hsnd)
    (hb2_o.comp (hgw_deg.inO.comp hsnd))
    (ComputableInO.const (encIn := encIn) (encMid := encBool) false)
  have hfinal : ComputableInO
      (fun p : ForcingTable × ((ProfileInput k × ℕ) × List (List Bool)) =>
        degenEvalLeaf k num den d alg_z p.1 p.2.1.1 p.2.1.2 p.2.2) encIn encBool _ _ :=
    (ComputableInO.ite (hb1_deg.inO.comp hsnd) hbr1 hbr2).of_enc_eq fun _ => rfl
  let d_sm := max (max d_b1 d_b2) (max d_th (max d_q (max d_gw 1)))
  let d_e := max (2 * d_sm + 4) (max (d_qf + 2) (d_b + 2))
  let C_s := 20 * k + 256
  let K := C_s ^ (d_sm + 2) * 128 + 256
  have hbd_both : ∀ p : ForcingTable × ((ProfileInput k × ℕ) × List (List Bool)),
      (encIn p).length + ((encSmall p.2).length + 1) ^ d_b1 +
        (if isDegenBase1 k num den p.2.1.1 p.2.1.2 p.2.2 = true then
          (encIn p).length + ((encSmall p.2).length + 1) ^ d_th +
            (if decide (p.2.1.2 ≤ bitWeight ((List.range p.2.1.1.G.n).map fun v =>
                (p.2.2.getD (min (2 ^ k - 1)
                  ((largePalettes k num den p.2.1.1 p.2.1.2 p.2.2).getD 0 0)) []).getD v false)) =
                true then
              (encIn p).length + ((encIn p).length + ((encSmall p.2).length + 1) ^ d_q) +
                ((2 ^ ((mkQuery p.2).G.n - (mkQuery p.2).A.card) +
                  (if (mkQuery p.2).R.card ≤ 2 then 0 else p.1.length) + 1) *
                  ((mkQuery p.2).G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_qf +
                  (encForcingTable p.1).length)
            else (encIn p).length)
        else
          (encIn p).length + ((encSmall p.2).length + 1) ^ d_b2 +
            (if (isDegenBase2 d p.2.1.1.G p.2.2 &&
                decide ((assignedVerts p.2.1.1.G.n p.2.2).length ≤ 2 ^ k * p.2.1.2)) = true then
              (encIn p).length + ((encSmall p.2).length + 1) ^ d_gw +
                (k ^ (assignedVerts p.2.1.1.G.n p.2.2).length + 1) *
                  (R_z (p.2.1.1.G.n - (assignedVerts p.2.1.1.G.n p.2.2).length) +
                    (p.2.1.1.G.n + p.2.2.length + listMax List.length p.2.2 + 1) ^ d_b)
            else (encIn p).length)) ≤
      K * ((2 ^ (p.2.1.1.G.n - p.2.1.2) + p.1.length +
            (k ^ (2 ^ k * p.2.1.2) + 1) * (R_z p.2.1.1.G.n + 1) + 1) *
          (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 +
            p.2.2.length + listMax List.length p.2.2 + p.2.1.2 + 1) ^ d_e +
          (encForcingTable p.1).length + 1) := by
    intro p
    set W := p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 +
      p.2.2.length + listMax List.length p.2.2 + p.2.1.2 + 1
    set U := 2 ^ (p.2.1.1.G.n - p.2.1.2) + p.1.length +
      (k ^ (2 ^ k * p.2.1.2) + 1) * (R_z p.2.1.1.G.n + 1) + 1
    set EH := (encForcingTable p.1).length
    have hW1 : 1 ≤ W := Nat.succ_pos _
    have hU1 : 1 ≤ U := Nat.succ_pos _
    have hW_pow : 1 ≤ W ^ d_e := Nat.one_le_pow _ _ hW1
    have hS_le : (encSmall p.2).length + 1 ≤ C_s * W ^ 2 := by
      dsimp only [encSmall]; rw [length_encPair, length_encPair]
      have hxp := length_encProfileInput_poly k p.2.1.1
      have hth_e : (encUnary p.2.1.2).length = p.2.1.2 := by
        rw [encUnary_apply, List.length_replicate]
      have hW_e : (encList encBits p.2.2).length ≤
          p.2.2.length * (2 * listMax List.length p.2.2 + 1) :=
        length_encList_le encBits p.2.2 (b := listMax List.length p.2.2) fun bs hbs => by
          rw [encBits_apply]; exact le_listMax hbs
      have hnW : (p.2.1.1.G.n + 1) ^ 2 ≤ W ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
      have hWW : p.2.2.length * listMax List.length p.2.2 ≤ W ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul (by dsimp only [W]; omega) (by dsimp only [W]; omega)
      have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right W hW1
      have hxp' : 4 * (encProfileInput k p.2.1.1).length ≤ (20 * k + 128) * W ^ 2 := by
        have h1 := Nat.mul_le_mul_left (5 * k + 32) hnW
        have h2 : 4 * ((5 * k + 32) * W ^ 2) = (20 * k + 128) * W ^ 2 := by ring
        omega
      have hWe' : p.2.2.length * (2 * listMax List.length p.2.2 + 1) ≤ 3 * W ^ 2 := by
        have h1 : p.2.2.length * (2 * listMax List.length p.2.2 + 1) =
            2 * (p.2.2.length * listMax List.length p.2.2) + p.2.2.length := by ring
        have h2 : p.2.2.length ≤ W ^ 2 := (by dsimp only [W]; omega : p.2.2.length ≤ W).trans hWsq
        omega
      have hth' : p.2.1.2 ≤ W ^ 2 := (by dsimp only [W]; omega : p.2.1.2 ≤ W).trans hWsq
      have h1W : 1 ≤ W ^ 2 := hW1.trans hWsq
      have hCs : C_s * W ^ 2 = (20 * k + 128) * W ^ 2 + 128 * W ^ 2 := by dsimp only [C_s]; ring
      omega
    have hS_p : ∀ q, q ≤ d_sm → ((encSmall p.2).length + 1) ^ q ≤
        C_s ^ (d_sm + 2) * W ^ d_e := fun q hq => by
      calc _ ≤ (C_s * W ^ 2) ^ q := Nat.pow_le_pow_left hS_le q
        _ = C_s ^ q * W ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ C_s ^ (d_sm + 2) * W ^ d_e :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by dsimp only [C_s]; omega) (by omega))
              (Nat.pow_le_pow_right hW1 (by omega))
    have hIn_le : (encIn p).length ≤ 2 * EH + C_s ^ (d_sm + 2) * W ^ d_e := by
      dsimp only [encIn]; rw [length_encPair]
      have h1 : (encSmall p.2).length + 1 ≤ C_s ^ (d_sm + 2) * W ^ d_e := by
        simpa only [pow_one] using hS_p 1 (by omega)
      dsimp only [EH]; omega
    have hq_sub : C_s ^ (d_sm + 2) * W ^ d_e ≤ C_s ^ (d_sm + 2) * (U * W ^ d_e) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hU1)
    have hb1_b := (hS_p d_b1 (by omega)).trans hq_sub
    have hb2_b := (hS_p d_b2 (by omega)).trans hq_sub
    have hth_b := (hS_p d_th (by omega)).trans hq_sub
    have hq_b := (hS_p d_q (by omega)).trans hq_sub
    have hgw_b := (hS_p d_gw (by omega)).trans hq_sub
    have hK_bd : 32 * (C_s ^ (d_sm + 2) * (U * W ^ d_e)) + 32 * (U * W ^ d_e) +
        32 * EH ≤ K * (U * W ^ d_e + EH + 1) := by
      have h1 : 32 * C_s ^ (d_sm + 2) + 32 ≤ K := by dsimp only [K]; omega
      have h2 : 32 ≤ K := by dsimp only [K]; omega
      have h3 : (32 * C_s ^ (d_sm + 2) + 32) * (U * W ^ d_e) ≤ K * (U * W ^ d_e) :=
        Nat.mul_le_mul_right _ h1
      have h4 : 32 * EH ≤ K * EH := Nat.mul_le_mul_right _ h2
      have h5 : (32 * C_s ^ (d_sm + 2) + 32) * (U * W ^ d_e) =
          32 * (C_s ^ (d_sm + 2) * (U * W ^ d_e)) + 32 * (U * W ^ d_e) := by ring
      have h6 : K * (U * W ^ d_e + EH + 1) = K * (U * W ^ d_e) + K * EH + K := by ring
      omega
    by_cases hif1 : isDegenBase1 k num den p.2.1.1 p.2.1.2 p.2.2 = true
    · simp only [hif1, ↓reduceIte]
      by_cases hif_th : decide (p.2.1.2 ≤ bitWeight ((List.range p.2.1.1.G.n).map fun v =>
          (p.2.2.getD (min (2 ^ k - 1)
            ((largePalettes k num den p.2.1.1 p.2.1.2 p.2.2).getD 0 0)) []).getD v false)) = true
      · simp only [hif_th, ↓reduceIte]
        have hA_card : p.2.1.2 ≤ (mkQuery p.2).A.card := by
          simp only [decide_eq_true_eq] at hif_th
          dsimp only [mkQuery]
          rwa [← bitWeight_eq_card_setOfBits (by simp)]
        have h2_le : 2 ^ (p.2.1.1.G.n - (mkQuery p.2).A.card) ≤ 2 ^ (p.2.1.1.G.n - p.2.1.2) :=
          Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hA_card _)
        have hqf_le :
            (2 ^ ((mkQuery p.2).G.n - (mkQuery p.2).A.card) +
              (if (mkQuery p.2).R.card ≤ 2 then 0 else p.1.length) + 1) *
            ((mkQuery p.2).G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_qf + EH ≤
            U * W ^ d_e + EH := by
          have h1 : 2 ^ ((mkQuery p.2).G.n - (mkQuery p.2).A.card) +
              (if (mkQuery p.2).R.card ≤ 2 then 0 else p.1.length) + 1 ≤ U := by
            have hpl : (if (mkQuery p.2).R.card ≤ 2 then 0 else p.1.length) ≤ p.1.length := by
              split_ifs <;> omega
            have h2_le' : 2 ^ ((mkQuery p.2).G.n - (mkQuery p.2).A.card) ≤
                2 ^ (p.2.1.1.G.n - p.2.1.2) := h2_le
            dsimp only [U]
            exact Nat.add_le_add_right
              ((Nat.add_le_add h2_le' hpl).trans (Nat.le_add_right _ _)) 1
          have h2 :
              ((mkQuery p.2).G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_qf ≤
              W ^ d_e :=
            (Nat.pow_le_pow_left (by dsimp only [mkQuery, W]; omega) d_qf).trans
              (Nat.pow_le_pow_right hW1 (by omega))
          have h3 := Nat.mul_le_mul h1 h2
          omega
        dsimp only [EH] at hIn_le hqf_le hK_bd ⊢
        omega
      · rw [ite_eq_right_iff.mpr fun h => absurd h hif_th]
        dsimp only [EH] at hIn_le hK_bd ⊢; omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hif1]
      by_cases hif2 : (isDegenBase2 d p.2.1.1.G p.2.2 &&
          decide ((assignedVerts p.2.1.1.G.n p.2.2).length ≤ 2 ^ k * p.2.1.2)) = true
      · simp only [hif2, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hif2
        have hw_le : (assignedVerts p.2.1.1.G.n p.2.2).length ≤ 2 ^ k * p.2.1.2 := hif2.2
        have hkw_le : k ^ (assignedVerts p.2.1.1.G.n p.2.2).length ≤ k ^ (2 ^ k * p.2.1.2) :=
          Nat.pow_le_pow_right hk hw_le
        have hRz_le : R_z (p.2.1.1.G.n - (assignedVerts p.2.1.1.G.n p.2.2).length) ≤
            R_z p.2.1.1.G.n := hRz_mono (Nat.sub_le _ _)
        have hb2_le : (k ^ (assignedVerts p.2.1.1.G.n p.2.2).length + 1) *
            (R_z (p.2.1.1.G.n - (assignedVerts p.2.1.1.G.n p.2.2).length) +
              (p.2.1.1.G.n + p.2.2.length + listMax List.length p.2.2 + 1) ^ d_b) ≤
            2 * (U * W ^ d_e) := by
          have h1 : (p.2.1.1.G.n + p.2.2.length + listMax List.length p.2.2 + 1) ^ d_b ≤ W ^ d_e :=
            (Nat.pow_le_pow_left (by dsimp only [W]; omega) d_b).trans
              (Nat.pow_le_pow_right hW1 (by omega))
          have h2 : R_z (p.2.1.1.G.n - (assignedVerts p.2.1.1.G.n p.2.2).length) +
              (p.2.1.1.G.n + p.2.2.length + listMax List.length p.2.2 + 1) ^ d_b ≤
              2 * ((R_z p.2.1.1.G.n + 1) * W ^ d_e) := by
            have ha : R_z p.2.1.1.G.n ≤ (R_z p.2.1.1.G.n + 1) * W ^ d_e :=
              (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hW_pow)
            have hb : W ^ d_e ≤ (R_z p.2.1.1.G.n + 1) * W ^ d_e :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega
          have hprod_U : (k ^ (2 ^ k * p.2.1.2) + 1) * (R_z p.2.1.1.G.n + 1) ≤ U := by
            dsimp only [U]
            exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
          calc _ ≤ (k ^ (2 ^ k * p.2.1.2) + 1) * (2 * ((R_z p.2.1.1.G.n + 1) * W ^ d_e)) :=
                Nat.mul_le_mul (Nat.succ_le_succ hkw_le) h2
            _ = 2 * (((k ^ (2 ^ k * p.2.1.2) + 1) * (R_z p.2.1.1.G.n + 1)) * W ^ d_e) := by ring
            _ ≤ 2 * (U * W ^ d_e) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hprod_U)
        dsimp only [EH] at hIn_le hK_bd ⊢
        omega
      · rw [ite_eq_right_iff.mpr fun h => absurd h hif2]
        dsimp only [EH] at hIn_le hK_bd ⊢; omega
  exact ⟨d_e, hfinal.mono K hbd_both hbd_both⟩

/-! ### Coin-length preparation `degenCoinLen` -/

/-- Exact unary coin length `ℓ(x) = 2 ^ L_max * (L_max * (n + 10))` (and `0` when `n = 0`) of
`Lemma lem:degen`. -/
def degenCoinLen (k d c D_lam : ℕ) (x : ProfileInput k) : ℕ :=
  if x.G.n = 0 then 0
  else
    let thresh := (x.G.n + D_lam - 1) / D_lam
    let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    2 ^ L_max * (L_max * (x.G.n + 10))

/-- `degenCoinLen` vanishes on the empty graph. -/
theorem degenCoinLen_of_zero {k d c D_lam : ℕ} {x : ProfileInput k} (hn : x.G.n = 0) :
    degenCoinLen k d c D_lam x = 0 := by
  simp [degenCoinLen, hn]

/-- Formula for `degenCoinLen` on nonempty graphs. -/
theorem degenCoinLen_of_ne_zero {k d c D_lam : ℕ} {x : ProfileInput k} (hn : x.G.n ≠ 0) :
    let thresh := (x.G.n + D_lam - 1) / D_lam
    let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    degenCoinLen k d c D_lam x = 2 ^ L_max * (L_max * (x.G.n + 10)) := by
  simp [degenCoinLen, hn]

/-- `degenCoinLen` depends only on the vertex count `x.G.n`, not on the profile `x.p` or edges. -/
theorem degenCoinLen_eq_of_eq_n {k d c D_lam : ℕ} {x y : ProfileInput k} (h : x.G.n = y.G.n) :
    degenCoinLen k d c D_lam x = degenCoinLen k d c D_lam y := by
  simp [degenCoinLen, h]

/-- Multi-tape TM complexity of `degenCoinLen`: the exponential degree `d_exp` on `2 ^ L_max + 1`
is an absolute constant completely independent of `k, d, c, D_lam`. -/
theorem computableInO_degenCoinLen :
    ∃ d_exp, ∀ k d c D_lam, ∃ d_poly,
      ComputableInO (degenCoinLen k d c D_lam) (encProfileInput k) encUnary
        (fun x =>
          let thresh := (x.G.n + D_lam - 1) / D_lam
          let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
          (2 ^ L_max + 1) ^ d_exp * (x.G.n + 1) ^ d_poly)
        (fun x =>
          let thresh := (x.G.n + D_lam - 1) / D_lam
          let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
          (2 ^ L_max + 1) ^ d_exp * (x.G.n + 1) ^ d_poly) := by
  obtain ⟨d_p, hpow⟩ := computableInO_unary_two_pow
  have hmul_p : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 * q.2)
      (encPair encUnary encUnary) encUnary :=
    unary_mul' (fst encUnary encUnary) (snd encUnary encUnary)
  obtain ⟨d_m, _, hm_deg⟩ := hmul_p.exists_degree
  refine ⟨max d_p (max d_m 1), fun k d c D_lam => ?_⟩
  let d_exp := max d_p (max d_m 1)
  have hn := computableInPolyTime_adjGraph_n_unary.comp (computableInPolyTime_profileInput_G k)
  have hth : ComputableInPolyTime (fun x : ProfileInput k => (x.G.n + D_lam - 1) / D_lam)
      (encProfileInput k) encUnary :=
    (unary_div_const D_lam).comp (unary_sub' (unary_add' hn (const D_lam)) (const 1))
  have hL : ComputableInPolyTime
      (fun x : ProfileInput k =>
        (2 ^ k * ((x.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1)
      (encProfileInput k) encUnary :=
    unary_add' ((unary_div_const (d - c)).comp
      (unary_sub' (unary_add' (unary_mul' (const (2 ^ k)) hth) (const (d - c))) (const 1)))
      (const 1)
  have hLb := unary_mul' hL (unary_add' hn (const 10))
  have hn0 : ComputableInPolyTime (fun x : ProfileInput k => decide (x.G.n = 0))
      (encProfileInput k) encBool :=
    (unary_beq hn (const 0)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  obtain ⟨d_L, _, hL_deg⟩ := hL.exists_degree
  obtain ⟨d_Lb, _, hLb_deg⟩ := hLb.exists_degree
  obtain ⟨d_0, _, h0_deg⟩ := hn0.exists_degree
  have h2L := hpow.comp hL_deg.inO
  have hprod := hm_deg.inO.comp (h2L.prod hLb_deg.inO)
  have hfin : ComputableInO (degenCoinLen k d c D_lam) (encProfileInput k) encUnary _ _ :=
    (ComputableInO.ite h0_deg.inO
      (ComputableInO.const (encIn := encProfileInput k) (encMid := encUnary) 0) hprod).of_enc_eq
      fun x => by
        dsimp only [degenCoinLen, Function.comp_apply]
        by_cases h : x.G.n = 0 <;> simp [h]
  let d_x := max d_0 (max d_L d_Lb)
  let d_poly := max (2 * d_x + 2) (2 * d_m + 2)
  let M_L := 2 ^ k * (D_lam + 1) + d + 32
  let C_x := (5 * k + 32) ^ (d_x + 1)
  let C_m := (M_L * 16) ^ (d_m + 1)
  let K := 32 * (C_x + C_m + 1) + 64
  have hbd_both : ∀ x : ProfileInput k,
      let thresh := (x.G.n + D_lam - 1) / D_lam
      let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
      ((encProfileInput k x).length + 1) ^ d_0 +
        (if decide (x.G.n = 0) = true then (encProfileInput k x).length
         else
           (((encProfileInput k x).length + 1) ^ d_L + (2 ^ L_max + 1) ^ d_p +
             ((encProfileInput k x).length + 1) ^ d_Lb) +
           ((encPair encUnary encUnary (2 ^ L_max, L_max * (x.G.n + 10))).length + 1) ^ d_m) ≤
      K * ((2 ^ L_max + 1) ^ d_exp * (x.G.n + 1) ^ d_poly + 1) := by
    intro x
    set thresh := (x.G.n + D_lam - 1) / D_lam
    set L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    set A := 2 ^ L_max + 1
    set N := x.G.n + 1
    have hA1 : 1 ≤ A := Nat.succ_pos _
    have hN1 : 1 ≤ N := Nat.succ_pos _
    have hA_pow : 1 ≤ A ^ d_exp := Nat.one_le_pow _ _ hA1
    have hN_pow : 1 ≤ N ^ d_poly := Nat.one_le_pow _ _ hN1
    have hLx := length_encProfileInput_poly k x
    have hLx_p : ∀ q, q ≤ d_x →
        ((encProfileInput k x).length + 1) ^ q ≤ C_x * (A ^ d_exp * N ^ d_poly) := fun q hq => by
      have h1 : ((encProfileInput k x).length + 1) ^ q ≤ C_x * N ^ d_poly := by
        calc _ ≤ ((5 * k + 32) * N ^ 2) ^ q := Nat.pow_le_pow_left hLx q
          _ = (5 * k + 32) ^ q * N ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ C_x * N ^ d_poly :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
                (Nat.pow_le_pow_right hN1 (by omega))
      exact h1.trans (Nat.mul_le_mul_left C_x (Nat.le_mul_of_pos_left _ hA_pow))
    have hth_le : thresh ≤ x.G.n + D_lam := (Nat.div_le_self _ _).trans (by omega)
    have hL_le : L_max ≤ M_L * N := by
      have h1 : (2 ^ k * thresh + (d - c) - 1) / (d - c) ≤ 2 ^ k * thresh + d :=
        (Nat.div_le_self _ _).trans (by omega)
      have h2 : 2 ^ k * thresh ≤ 2 ^ k * (x.G.n + D_lam) := Nat.mul_le_mul_left (2 ^ k) hth_le
      have h3 : 2 ^ k * (x.G.n + D_lam) ≤ 2 ^ k * (D_lam + 1) * N := by
        have hxN : x.G.n + D_lam ≤ (D_lam + 1) * N := by dsimp only [N]; nlinarith
        calc 2 ^ k * (x.G.n + D_lam) ≤ 2 ^ k * ((D_lam + 1) * N) :=
              Nat.mul_le_mul_left _ hxN
          _ = 2 ^ k * (D_lam + 1) * N := by ring
      have h4 : d + 1 ≤ (d + 32) * N := by dsimp only [N]; nlinarith
      have hdist : M_L * N = 2 ^ k * (D_lam + 1) * N + (d + 32) * N := by dsimp only [M_L]; ring
      dsimp only [L_max]; omega
    have hLb_le : L_max * (x.G.n + 10) ≤ M_L * 10 * N ^ 2 := by
      have h1 : x.G.n + 10 ≤ 10 * N := by dsimp only [N]; omega
      calc _ ≤ (M_L * N) * (10 * N) := Nat.mul_le_mul hL_le h1
        _ = M_L * 10 * N ^ 2 := by ring
    have hpair_le : (encPair encUnary encUnary (2 ^ L_max, L_max * (x.G.n + 10))).length + 1 ≤
        (M_L * 16) * (A * N ^ 2) := by
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]
      have hA_ge : 2 ^ L_max ≤ A := by dsimp only [A]; omega
      have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
      have hM1 : 1 ≤ M_L := by dsimp only [M_L]; omega
      have hAN2 : 1 ≤ A * N ^ 2 := Nat.mul_pos hA1 hN2
      have h1 : 2 * 2 ^ L_max ≤ 2 * (M_L * (A * N ^ 2)) := by
        have : 2 ^ L_max ≤ M_L * (A * N ^ 2) :=
          hA_ge.trans ((Nat.le_mul_of_pos_right A hN2).trans (Nat.le_mul_of_pos_left _ hM1))
        omega
      have h2 : L_max * (x.G.n + 10) ≤ 10 * (M_L * (A * N ^ 2)) := by
        have : M_L * N ^ 2 ≤ M_L * (A * N ^ 2) :=
          Nat.mul_le_mul_left M_L (Nat.le_mul_of_pos_left _ hA1)
        have hdist : M_L * 10 * N ^ 2 = 10 * (M_L * N ^ 2) := by ring
        omega
      have h3 : 2 ≤ 4 * (M_L * (A * N ^ 2)) := by
        have : 1 ≤ M_L * (A * N ^ 2) := Nat.mul_pos hM1 hAN2
        omega
      have hdist : (M_L * 16) * (A * N ^ 2) = 16 * (M_L * (A * N ^ 2)) := by ring
      omega
    have hpair_p :
        ((encPair encUnary encUnary (2 ^ L_max, L_max * (x.G.n + 10))).length + 1) ^ d_m ≤
          C_m * (A ^ d_exp * N ^ d_poly) := by
      have h1 : ((M_L * 16) * (A * N ^ 2)) ^ d_m =
          (M_L * 16) ^ d_m * (A ^ d_m * N ^ (2 * d_m)) := by
        rw [Nat.mul_pow (M_L * 16), Nat.mul_pow A, ← pow_mul]
      calc _ ≤ ((M_L * 16) * (A * N ^ 2)) ^ d_m := Nat.pow_le_pow_left hpair_le d_m
        _ = (M_L * 16) ^ d_m * (A ^ d_m * N ^ (2 * d_m)) := h1
        _ ≤ C_m * (A ^ d_exp * N ^ d_poly) :=
            Nat.mul_le_mul
              (Nat.pow_le_pow_right (by dsimp only [M_L]; omega) (Nat.le_succ d_m))
              (Nat.mul_le_mul (Nat.pow_le_pow_right hA1 (by omega))
                (Nat.pow_le_pow_right hN1 (by omega)))
    have hAp_le : A ^ d_p ≤ A ^ d_exp * N ^ d_poly :=
      (Nat.pow_le_pow_right hA1 (by omega)).trans (Nat.le_mul_of_pos_right _ hN_pow)
    have hlen_x : (encProfileInput k x).length ≤ C_x * (A ^ d_exp * N ^ d_poly) := by
      have h2 : (5 * k + 32) * N ^ 2 ≤ C_x * N ^ d_poly :=
        Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right hN1 (by omega))
      have h3 : (encProfileInput k x).length + 1 ≤ C_x * (A ^ d_exp * N ^ d_poly) :=
        hLx.trans (h2.trans (Nat.mul_le_mul_left C_x (Nat.le_mul_of_pos_left _ hA_pow)))
      omega
    have h0_b := hLx_p d_0 (by omega)
    have hL_b := hLx_p d_L (by omega)
    have hLb_b := hLx_p d_Lb (by omega)
    have hK_bd : 8 * (C_x * (A ^ d_exp * N ^ d_poly)) + 8 * (C_m * (A ^ d_exp * N ^ d_poly)) +
        8 * (A ^ d_exp * N ^ d_poly) ≤ K * (A ^ d_exp * N ^ d_poly + 1) := by
      have h1 : 8 * C_x + 8 * C_m + 8 ≤ K := by dsimp only [K]; omega
      calc _ = (8 * C_x + 8 * C_m + 8) * (A ^ d_exp * N ^ d_poly) := by ring
        _ ≤ K * (A ^ d_exp * N ^ d_poly) := Nat.mul_le_mul_right _ h1
        _ ≤ K * (A ^ d_exp * N ^ d_poly + 1) := Nat.mul_le_mul_left K (Nat.le_succ _)
    change ((encProfileInput k x).length + 1) ^ d_0 +
        (if decide (x.G.n = 0) = true then (encProfileInput k x).length
         else
           (((encProfileInput k x).length + 1) ^ d_L + A ^ d_p +
             ((encProfileInput k x).length + 1) ^ d_Lb) +
           ((encPair encUnary encUnary (2 ^ L_max, L_max * (x.G.n + 10))).length + 1) ^ d_m) ≤
      K * (A ^ d_exp * N ^ d_poly + 1)
    split_ifs <;> omega
  exact ⟨d_poly, hfin.mono K hbd_both hbd_both⟩

end Papers.arxiv_2607_27159
