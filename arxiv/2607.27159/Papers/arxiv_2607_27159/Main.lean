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

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import Papers.arxiv_2607_27159.MainProfile

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Breaking the `2 ^ n` Barrier for Graph `k`-Coloring (`thm:fin`)

Enumerating all `(n + 1) ^ k` color-class profiles on top of the fixed-profile algorithm
(`MainProfile.lean`) and amplifying one-sided `RP` error to `1 / 3` yields
**`Theorem thm:fin` (`main.tex:101-103`)** in three canonical forms:

* `Papers.arxiv_2607_27159.theorem_fin_adj`: for every `k : ℕ`, there exists `ε ∈ (0, 1)` such
  that `AdjGraph.KColoringAdj k` is solved with one-sided `RP` error `1 / 3` in multi-tape TM time
  `O((2 - ε) ^ n)`.
* `Papers.arxiv_2607_27159.theorem_fin`: for every `k : ℕ`, there exists `δ ∈ [0, 1)` such that
  the upstream `Cslib.Complexity.KColoring k` language (parameterized by
  `G.vertices.toFinset.card`) is solved with one-sided `RP` error `1 / 3` in exponential time
  `2 ^ (δ * n) · poly(L)`.
* `Papers.arxiv_2607_27159.theorem_fin_ptm`: explicit halting fair-coin `MultiTapePTM`
  compilation of `theorem_fin_adj` accepting every yes-instance with probability at least `2 / 3`
  and accepting every no-instance with probability `0` within clock `O((2 - ε) ^ n)`.

## Main results

* `Papers.arxiv_2607_27159.theorem_fin_adj`: `Theorem thm:fin` on `AdjGraph.KColoringAdj k`.
* `Papers.arxiv_2607_27159.theorem_fin`: `Theorem thm:fin` on `Cslib.Complexity.KColoring k`.
* `Papers.arxiv_2607_27159.theorem_fin_ptm`: explicit halting fair-coin `MultiTapePTM` theorem.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib Cslib.Complexity

/-! ### Profile enumeration and polynomial-time base-`(n + 1)` decoding -/

private def defaultProfile (k n : ℕ) (hk : 1 ≤ k) : Profile k n where
  counts i := if i.val = 0 then n else 0
  sum_counts := by
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp
    · intro b _ hne
      have : b.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem profileCountsList_defaultProfile (k n : ℕ) (hk : 1 ≤ k) :
    profileCountsList (defaultProfile k n hk) = n :: List.replicate (k - 1) 0 := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
  have hik : i < k := by rw [length_profileCountsList] at hi1; exact hi1
  rw [← List.getD_eq_getElem _ 0 hi1, getD_profileCountsList (defaultProfile k n hk) ⟨i, hik⟩]
  dsimp only [defaultProfile]
  cases i with
  | zero => simp
  | succ i' => simp

private def decodeProfileCounts : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, base, idx => (idx % base) :: decodeProfileCounts k base (idx / base)

private theorem length_decodeProfileCounts (k base idx : ℕ) :
    (decodeProfileCounts k base idx).length = k := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih => simp [decodeProfileCounts, ih]

private theorem exists_decodeProfileCounts_eq (k base : ℕ) (hbase : 0 < base) :
    ∀ cs : List ℕ, cs.length = k → (∀ c ∈ cs, c < base) →
      ∃ idx < base ^ k, decodeProfileCounts k base idx = cs := by
  induction k with
  | zero =>
    intro cs hlen _
    cases cs with
    | nil => exact ⟨0, by simp, rfl⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro cs hlen hlt
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      have hc : c < base := hlt c (List.mem_cons_self ..)
      obtain ⟨idx', hidx', heq'⟩ := ih cs' (by simpa using hlen)
        (fun x hx => hlt x (List.mem_cons_of_mem c hx))
      refine ⟨c + base * idx', ?_, ?_⟩
      · have h1 : c + base * idx' < base + base * idx' := Nat.add_lt_add_right hc _
        have h2 : base + base * idx' = base * (idx' + 1) := by ring
        have h3 : base * (idx' + 1) ≤ base * base ^ k := Nat.mul_le_mul_left base hidx'
        rw [pow_succ']
        omega
      · simp only [decodeProfileCounts]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
          Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt hc, Nat.zero_add, heq']

private theorem bitWeight_range_decide_lt (m r : ℕ) :
    bitWeight ((List.range m).map fun j => decide (j < r)) = min r m := by
  induction m with
  | zero => simp [bitWeight_nil]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, bitWeight_append,
      bitWeight_cons, bitWeight_nil, ih]
    by_cases h : m < r
    · simp [h]; omega
    · simp [h]; omega

private theorem computableInPolyTime_decodeProfileCounts_and_sum (k : ℕ) :
    ComputableInPolyTime (fun p : AdjGraph × ℕ => decodeProfileCounts k (p.1.n + 1) p.2)
      (encPair AdjGraph.encAdjGraph encNat) (encList encUnary) ∧
    ComputableInPolyTime (fun p : AdjGraph × ℕ => (decodeProfileCounts k (p.1.n + 1) p.2).sum)
      (encPair AdjGraph.encAdjGraph encNat) encUnary := by
  let encP := encPair AdjGraph.encAdjGraph encNat
  have hG : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.1) encP AdjGraph.encAdjGraph := fst _ _
  have hidx : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.2) encP encNat := snd _ _
  have hn_u : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.1.n) encP encUnary :=
    computableInPolyTime_adjGraph_n_unary.comp hG
  have hbase_u : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.1.n + 1) encP encUnary :=
    unary_add' hn_u (const 1)
  have hbase_b : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.1.n + 1) encP encNat :=
    unary_to_binary.comp hbase_u
  have hrem_b : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.2 % (p.1.n + 1)) encP encNat :=
    binary_mod' hidx hbase_b
  have hrem_u : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.2 % (p.1.n + 1)) encP encUnary := by
    have hbits : ComputableInPolyTime
        (fun p : AdjGraph × ℕ =>
          (List.range (p.1.n + 1)).map fun j => decide (j < p.2 % (p.1.n + 1)))
        encP encBits :=
      mapToBitsWithInput (unary_range' hbase_u)
        (binary_lt' (unary_to_binary.comp (snd encP encUnary)) (hrem_b.comp (fst encP encUnary)))
    exact (computableInPolyTime_bitWeight.comp hbits).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      rw [bitWeight_range_decide_lt, Nat.min_eq_left (Nat.mod_lt p.2 (Nat.succ_pos p.1.n)).le]
  have hquot : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.2 / (p.1.n + 1)) encP encNat :=
    binary_div' hidx hbase_b
  induction k with
  | zero => exact ⟨const [], const 0⟩
  | succ k ih =>
    have htail_cs := ih.1.comp (hG.prod hquot)
    have htail_sum := ih.2.comp (hG.prod hquot)
    refine ⟨(cons' hrem_u htail_cs).of_enc_eq fun _ => rfl,
      (unary_add' hrem_u htail_sum).of_enc_eq fun _ => rfl⟩

private def mkProfileOrDefault (k : ℕ) (hk : 1 ≤ k) (G : AdjGraph) (cs : List ℕ) : ProfileInput k :=
  ⟨G, if h : cs.length = k ∧ cs.sum = G.n then
    ⟨fun i => cs.getD i.val 0, by
      have hsum : ∑ i : Fin k, cs.getD i.val 0 = cs.sum := by
        have hlist : (List.ofFn fun i : Fin k => cs.getD i.val 0) = cs := by
          refine List.ext_getElem (by simp [h.1]) fun j hj1 hj2 => ?_
          rw [List.getElem_ofFn, List.getD_eq_getElem _ 0 hj2]
        calc ∑ i : Fin k, cs.getD i.val 0
            = (List.ofFn fun i : Fin k => cs.getD i.val 0).sum := List.sum_ofFn.symm
          _ = cs.sum := congrArg List.sum hlist
      exact hsum.trans h.2⟩
  else
    defaultProfile k G.n hk⟩

private theorem mkProfileOrDefault_G (k : ℕ) (hk : 1 ≤ k) (G : AdjGraph) (cs : List ℕ) :
    (mkProfileOrDefault k hk G cs).G = G := rfl

private theorem profileCountsList_mkProfileOrDefault {k : ℕ} {hk : 1 ≤ k} {G : AdjGraph}
    {cs : List ℕ} (hlen : cs.length = k) :
    profileCountsList (mkProfileOrDefault k hk G cs).p =
      if decide (cs.sum = G.n) then cs else G.n :: List.replicate (k - 1) 0 := by
  by_cases hsum : cs.sum = G.n
  · simp only [mkProfileOrDefault, hlen, hsum, and_self, ↓reduceDIte, decide_true, ↓reduceIte]
    refine List.ext_getElem (by rw [length_profileCountsList, hlen]) fun j hj1 hj2 => ?_
    have hjk : j < k := hlen ▸ hj2
    rw [← List.getD_eq_getElem _ 0 hj1, getD_profileCountsList _ ⟨j, hjk⟩]
    exact List.getD_eq_getElem _ 0 hj2
  · simp only [mkProfileOrDefault, hlen, hsum, and_false, ↓reduceDIte, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    exact profileCountsList_defaultProfile k G.n hk

private theorem mkProfileOrDefault_eq_of_profile {k : ℕ} {hk : 1 ≤ k} {G : AdjGraph}
    (p : Profile k G.n) :
    mkProfileOrDefault k hk G (profileCountsList p) = ⟨G, p⟩ := by
  have hlen : (profileCountsList p).length = k := length_profileCountsList p
  have hlist : profileCountsList p = List.ofFn p.counts := by
    refine List.ext_getElem (by rw [length_profileCountsList, List.length_ofFn]) fun j hj1 _ => ?_
    have hjk : j < k := by rw [length_profileCountsList] at hj1; exact hj1
    rw [← List.getD_eq_getElem _ 0 hj1, getD_profileCountsList p ⟨j, hjk⟩, List.getElem_ofFn]
  have hsum : (profileCountsList p).sum = G.n := by
    rw [hlist, List.sum_ofFn, p.sum_counts]
  refine congrArg (ProfileInput.mk G) ?_
  simp only [hlen, hsum, and_self, ↓reduceDIte]
  ext i
  exact getD_profileCountsList p i

private theorem computableInPolyTime_mkProfileFromIdx (k : ℕ) (hk : 1 ≤ k) :
    ComputableInPolyTime
      (fun p : AdjGraph × ℕ => mkProfileOrDefault k hk p.1 (decodeProfileCounts k (p.1.n + 1) p.2))
      (encPair AdjGraph.encAdjGraph encNat) (encProfileInput k) := by
  let encP := encPair AdjGraph.encAdjGraph encNat
  have hG : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.1) encP AdjGraph.encAdjGraph := fst _ _
  have hn_u : ComputableInPolyTime (fun p : AdjGraph × ℕ => p.1.n) encP encUnary :=
    computableInPolyTime_adjGraph_n_unary.comp hG
  have ⟨hcs, hsum⟩ := computableInPolyTime_decodeProfileCounts_and_sum k
  have heq : ComputableInPolyTime
      (fun p : AdjGraph × ℕ => decide ((decodeProfileCounts k (p.1.n + 1) p.2).sum = p.1.n))
      encP encBool :=
    (unary_beq hsum hn_u).of_enc_eq fun p =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hdef : ComputableInPolyTime
      (fun p : AdjGraph × ℕ => p.1.n :: List.replicate (k - 1) 0) encP (encList encUnary) :=
    cons' hn_u (const (List.replicate (k - 1) 0))
  have hcounts := heq.ite' hcs hdef
  exact (hG.prod hcounts).of_enc_eq fun p => by
    rw [encProfileInput_apply]
    change encPair AdjGraph.encAdjGraph (encList encUnary)
      (p.1, profileCountsList (mkProfileOrDefault k hk p.1
        (decodeProfileCounts k (p.1.n + 1) p.2)).p) = _
    rw [profileCountsList_mkProfileOrDefault (length_decodeProfileCounts k (p.1.n + 1) p.2)]

private theorem computableInPolyTime_natPowConst (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ k) encNat encNat := by
  induction k with
  | zero => exact (const (encOut := encNat) 1).of_enc_eq fun _ => by simp
  | succ k ih => exact (binary_mul' ih id').of_enc_eq fun n => by simp [pow_succ]

private def coloringProfile {k n : ℕ} {G : SimpleGraph (Fin n)} (col : G.Coloring (Fin k)) :
    Profile k n where
  counts i := (Finset.univ.filter fun v : Fin n => col v = i).card
  sum_counts := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin k))) (f := fun v => col v) (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fin] using h.symm

/-! ### Polynomial-time wrapper (`k = 0, 1, 2`) and asymptotic envelope (`k ≥ 3`) -/

private theorem fin_adj_of_polytime (k : ℕ) (f : AdjGraph → Bool)
    (hf : ComputableInPolyTime f AdjGraph.encAdjGraph encBool)
    (hiff : ∀ G, f G = true ↔ G ∈ AdjGraph.KColoringAdj k) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      SolvesWithErrorInTimeO (PromiseProblem.ofSet (AdjGraph.KColoringAdj k))
        AdjGraph.encAdjGraph
        (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
        (fun G => (2 - ε) ^ G.n) := by
  obtain ⟨d_f, _, hf_deg⟩ := hf.exists_degree
  obtain ⟨ε, hε0, hε1, C_sub, _, hsub⟩ :=
    exists_subtwo_of_exp_lt_one (δ := 0) (by norm_num) (2 * d_f + 2)
  let K_p : ℝ := (16 : ℝ) ^ (d_f + 2) * 16
  let C : ℕ := Nat.ceil (C_sub * K_p) + 16
  have hC_ge : C_sub * K_p ≤ (C : ℝ) := by
    have hceil := Nat.le_ceil (C_sub * K_p)
    dsimp only [C]; rw [Nat.cast_add]; linarith only [hceil]
  have hC16 : (16 : ℝ) ≤ (C : ℝ) := by dsimp only [C]; push_cast; linarith
  refine ⟨ε, hε0, hε1, fun _ => 0, fun p => f p.1, _, _, _, _, C,
    ComputableInO.constZero 0, hf_deg.inO.comp (ComputableInO.fst AdjGraph.encAdjGraph encBits),
    fun G w hw => ?_, fun G hG => ?_, fun G hG => ?_⟩
  · have hw0 : w.length = 0 := hw
    have hnr1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) G.n]
    have hLG : ((AdjGraph.encAdjGraph G).length + 1 : ℝ) ≤ 16 * ((G.n : ℝ) + 1) ^ 2 := by
      have h1 := AdjGraph.length_encAdjGraph_le G
      have h2 : (AdjGraph.encAdjGraph G).length + 1 ≤ 16 * (G.n + 1) ^ 2 := by nlinarith
      exact_mod_cast h2
    have hpow2 : ((G.n : ℝ) + 1) ^ 2 ≤ ((G.n : ℝ) + 1) ^ (2 * d_f + 2) :=
      pow_le_pow_right₀ hnr1 (by omega)
    have hpow_df : (((AdjGraph.encAdjGraph G).length : ℝ) + 1) ^ d_f ≤
        (16 : ℝ) ^ (d_f + 2) * ((G.n : ℝ) + 1) ^ (2 * d_f + 2) := by
      calc (((AdjGraph.encAdjGraph G).length : ℝ) + 1) ^ d_f
          ≤ (16 * ((G.n : ℝ) + 1) ^ 2) ^ d_f := pow_le_pow_left₀ (by positivity) hLG d_f
        _ = (16 : ℝ) ^ d_f * ((G.n : ℝ) + 1) ^ (2 * d_f) := by rw [mul_pow, ← pow_mul]
        _ ≤ (16 : ℝ) ^ (d_f + 2) * ((G.n : ℝ) + 1) ^ (2 * d_f + 2) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
              (pow_le_pow_right₀ hnr1 (by omega)) (by positivity) (by positivity)
    have hL_le : ((AdjGraph.encAdjGraph G).length : ℝ) ≤
        (16 : ℝ) ^ (d_f + 2) * ((G.n : ℝ) + 1) ^ (2 * d_f + 2) := by
      have h1 : ((AdjGraph.encAdjGraph G).length : ℝ) ≤ 16 * ((G.n : ℝ) + 1) ^ (2 * d_f + 2) :=
        (by linarith only [hLG] : ((AdjGraph.encAdjGraph G).length : ℝ) ≤ _).trans
          (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (by omega)) (by positivity))
    have hpair : (encPair AdjGraph.encAdjGraph encBits (G, w)).length =
        2 * (AdjGraph.encAdjGraph G).length + 1 := by
      rw [length_encPair, encBits_apply, hw0, add_zero]
    have hsubG := hsub G.n
    simp only [zero_mul, Real.rpow_zero, one_mul] at hsubG
    have hmul : K_p * ((G.n : ℝ) + 1) ^ (2 * d_f + 2) ≤ (C : ℝ) * (2 - ε) ^ G.n := by
      calc _ ≤ K_p * (C_sub * (2 - ε) ^ G.n) := mul_le_mul_of_nonneg_left hsubG (by positivity)
        _ = C_sub * K_p * (2 - ε) ^ G.n := by ring
        _ ≤ (C : ℝ) * (2 - ε) ^ G.n :=
            mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith only [hε1]) _)
    have hKeq : K_p * ((G.n : ℝ) + 1) ^ (2 * d_f + 2) =
        16 * ((16 : ℝ) ^ (d_f + 2) * ((G.n : ℝ) + 1) ^ (2 * d_f + 2)) := by dsimp only [K_p]; ring
    have hnn : (0 : ℝ) ≤ (16 : ℝ) ^ (d_f + 2) * ((G.n : ℝ) + 1) ^ (2 * d_f + 2) := by positivity
    rw [hpair]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow]
    linarith only [hL_le, hpow_df, hKeq, hnn, hmul, hC16]
  · have hfG : f G = true := (hiff G).mpr hG
    have h0 : acceptCount (fun p : AdjGraph × List Bool => !f p.1) G 0 = 0 := by
      rw [acceptCount_eq_zero_iff]; intro _; simp [hfG]
    rw [h0]; simp [ErrorModel.oneSidedRP]
  · have hfG : f G = false := by
      cases h : f G
      · rfl
      · exact absurd ((hiff G).mp h) hG
    have h0 : acceptCount (fun p : AdjGraph × List Bool => f p.1) G 0 = 0 := by
      rw [acceptCount_eq_zero_iff]; intro _; simp [hfG]
    rw [h0]; simp [ErrorModel.oneSidedRP]

private theorem fin_adj_ge3_asymptotics
    {k C_m d_def d_pow d_mk d_inc : ℕ} {ε_m : ℝ}
    (hε0 : 0 < ε_m) (hε1 : ε_m < 1) :
    ∃ (ε : ℝ) (C : ℕ), 0 < ε ∧ ε < 1 ∧
      ∀ (G : AdjGraph),
        let n := G.n
        let N_prof := (n + 1) ^ k
        let L_G := (AdjGraph.encAdjGraph G).length
        let L_small := 2 * L_G + 2 * (k * (n + 1) + 4) + 16
        let E_m := (C_m : ℝ) * (2 - ε_m) ^ n + C_m
        (L_G : ℝ) + ((L_G : ℝ) + 1) ^ d_def + ((L_G : ℝ) + 1) ^ d_pow +
          (N_prof + 1 : ℝ) *
            (E_m + ((L_small : ℝ) + 1) ^ d_mk + ((L_small : ℝ) + 1) ^ d_inc +
              (L_small : ℝ) + ((k : ℝ) * ((n : ℝ) + 1) + 8) ^ 2 + 16) * 64 +
          64 * E_m + 64 * (L_small : ℝ) + 64 ≤
          (C : ℝ) * (2 - ε) ^ n + C := by
  set δ_m := Real.logb 2 (2 - ε_m)
  have hδ_lt1 : δ_m < 1 := by
    calc δ_m < Real.logb 2 2 := Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have hδ_pos : 0 < δ_m := Real.logb_pos (by norm_num) (by linarith)
  set d_max := max (max d_def d_pow) (max d_mk d_inc)
  set e_fin := k + 2 * d_max + 6
  obtain ⟨ε, hε0', hε1', C_sub, _, hsub⟩ := exists_subtwo_of_exp_lt_one hδ_lt1 e_fin
  let K_s : ℝ := 32 + 2 * (k : ℝ) + 24
  let K_tot : ℝ := 512 * (K_s ^ (d_max + 2) + (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 64)
  let C : ℕ := Nat.ceil (C_sub * K_tot) + 64
  refine ⟨ε, C, hε0', hε1', fun G => ?_⟩
  set n := G.n
  set N_prof := (n + 1) ^ k
  set L_G := (AdjGraph.encAdjGraph G).length
  set L_small := 2 * L_G + 2 * (k * (n + 1) + 4) + 16
  set E_m := (C_m : ℝ) * (2 - ε_m) ^ n + C_m
  have hnr1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKs1 : (1 : ℝ) ≤ K_s := by dsimp only [K_s]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2m_eq : (2 - ε_m) ^ n = (2 : ℝ) ^ (δ_m * (n : ℝ)) := by
    dsimp only [δ_m]
    conv_lhs =>
      rw [← Real.rpow_logb (b := 2) (x := 2 - ε_m) (by norm_num) (by norm_num) (by linarith)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ_m * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hLG_le : (L_G : ℝ) + 1 ≤ 16 * ((n : ℝ) + 1) ^ 2 := by
    have h1 := AdjGraph.length_encAdjGraph_le G
    have h2 : L_G + 1 ≤ 16 * (n + 1) ^ 2 := by nlinarith
    exact_mod_cast h2
  have hLG_le_Ls_nat : L_G ≤ L_small := by dsimp only [L_small]; omega
  have hLG_le_Ls : (L_G : ℝ) ≤ (L_small : ℝ) := by exact_mod_cast hLG_le_Ls_nat
  have hLs_le : (L_small : ℝ) + 1 ≤ K_s * ((n : ℝ) + 1) ^ 2 := by
    have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := le_self_pow₀ hnr1 (by omega)
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ hnr1
    have hcast : (L_small : ℝ) + 1 = 2 * ((L_G : ℝ) + 1) + 2 * (k : ℝ) * ((n : ℝ) + 1) + 23 := by
      dsimp only [L_small]; push_cast; ring
    have hdist : K_s * ((n : ℝ) + 1) ^ 2 =
        32 * ((n : ℝ) + 1) ^ 2 + 2 * (k : ℝ) * ((n : ℝ) + 1) ^ 2 + 24 * ((n : ℝ) + 1) ^ 2 := by
      dsimp only [K_s]; ring
    have hk_mul : 2 * (k : ℝ) * ((n : ℝ) + 1) ≤ 2 * (k : ℝ) * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [hLG_le, hcast, hdist, hk_mul, h2]
  have hpow_Ls : ∀ d, d ≤ d_max →
      ((L_small : ℝ) + 1) ^ d ≤ K_s ^ (d_max + 2) * ((n : ℝ) + 1) ^ (2 * d_max + 2) := by
    intro d hd
    calc ((L_small : ℝ) + 1) ^ d
        ≤ (K_s * ((n : ℝ) + 1) ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hLs_le d
      _ = K_s ^ d * ((n : ℝ) + 1) ^ (2 * d) := by rw [mul_pow, ← pow_mul]
      _ ≤ K_s ^ (d_max + 2) * ((n : ℝ) + 1) ^ (2 * d_max + 2) :=
          mul_le_mul (pow_le_pow_right₀ hKs1 (by omega)) (pow_le_pow_right₀ hnr1 (by omega))
            (by positivity) (by positivity)
  have hpow_LG : ∀ d, d ≤ d_max →
      ((L_G : ℝ) + 1) ^ d ≤ K_s ^ (d_max + 2) * ((n : ℝ) + 1) ^ (2 * d_max + 2) := by
    intro d hd
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [hLG_le_Ls]) d).trans (hpow_Ls d hd)
  set P_inner : ℝ := (2 : ℝ) ^ (δ_m * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_max + 2)
  have hP_nn : 0 ≤ P_inner := by dsimp only [P_inner]; positivity
  have hP_ge_poly : ((n : ℝ) + 1) ^ (2 * d_max + 2) ≤ P_inner :=
    le_mul_of_one_le_left (by positivity) h2m_ge1
  have hP_ge_2m : (2 : ℝ) ^ (δ_m * (n : ℝ)) ≤ P_inner :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnr1)
  have hP_ge1 : (1 : ℝ) ≤ P_inner := (one_le_pow₀ hnr1).trans hP_ge_poly
  have hEm_le : E_m ≤ 2 * (C_m : ℝ) * P_inner := by
    dsimp only [E_m]; rw [h2m_eq]
    have h1 := mul_le_mul_of_nonneg_left hP_ge_2m (Nat.cast_nonneg C_m)
    have h2 : (C_m : ℝ) ≤ (C_m : ℝ) * P_inner :=
      le_mul_of_one_le_right (Nat.cast_nonneg C_m) hP_ge1
    linarith only [h1, h2]
  have hmk_le : ((L_small : ℝ) + 1) ^ d_mk ≤ K_s ^ (d_max + 2) * P_inner :=
    (hpow_Ls d_mk ((le_max_left _ _).trans (le_max_right _ _))).trans
      (mul_le_mul_of_nonneg_left hP_ge_poly (by positivity))
  have hinc_le : ((L_small : ℝ) + 1) ^ d_inc ≤ K_s ^ (d_max + 2) * P_inner :=
    (hpow_Ls d_inc ((le_max_right _ _).trans (le_max_right _ _))).trans
      (mul_le_mul_of_nonneg_left hP_ge_poly (by positivity))
  have hLs_P : (L_small : ℝ) ≤ K_s ^ (d_max + 2) * P_inner := by
    have hpow2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (2 * d_max + 2) :=
      pow_le_pow_right₀ hnr1 (by omega)
    have h1 : (L_small : ℝ) ≤ K_s * ((n : ℝ) + 1) ^ (2 * d_max + 2) :=
      (by linarith only [hLs_le] : (L_small : ℝ) ≤ K_s * ((n : ℝ) + 1) ^ 2).trans
        (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    exact (h1.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hKs1 (by omega)) (by positivity))).trans
      (mul_le_mul_of_nonneg_left hP_ge_poly (by positivity))
  have hlog_sq : ((k : ℝ) * ((n : ℝ) + 1) + 8) ^ 2 ≤ ((k : ℝ) + 8) ^ 2 * P_inner := by
    have h1 : (k : ℝ) * ((n : ℝ) + 1) + 8 ≤ ((k : ℝ) + 8) * ((n : ℝ) + 1) := by nlinarith
    calc ((k : ℝ) * ((n : ℝ) + 1) + 8) ^ 2
        ≤ (((k : ℝ) + 8) * ((n : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = ((k : ℝ) + 8) ^ 2 * ((n : ℝ) + 1) ^ 2 := mul_pow _ _ _
      _ ≤ ((k : ℝ) + 8) ^ 2 * ((n : ℝ) + 1) ^ (2 * d_max + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnr1 (by omega)) (by positivity)
      _ ≤ ((k : ℝ) + 8) ^ 2 * P_inner := mul_le_mul_of_nonneg_left hP_ge_poly (by positivity)
  have hinner : E_m + ((L_small : ℝ) + 1) ^ d_mk + ((L_small : ℝ) + 1) ^ d_inc +
      (L_small : ℝ) + ((k : ℝ) * ((n : ℝ) + 1) + 8) ^ 2 + 16 ≤
      (3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) * P_inner := by
    have h16 : (16 : ℝ) ≤ 16 * P_inner := by linarith only [hP_ge1]
    have hdist : (3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) * P_inner =
        3 * (K_s ^ (d_max + 2) * P_inner) + 2 * (C_m : ℝ) * P_inner +
        ((k : ℝ) + 8) ^ 2 * P_inner + 16 * P_inner := by ring
    linarith only [hEm_le, hmk_le, hinc_le, hLs_P, hlog_sq, h16, hdist]
  have hN_le : (N_prof + 1 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ k := by
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k := one_le_pow₀ hnr1
    have heq : (N_prof : ℝ) = ((n : ℝ) + 1) ^ k := by dsimp only [N_prof]; push_cast; rfl
    linarith only [hge1, heq]
  set E_full : ℝ := (2 : ℝ) ^ (δ_m * (n : ℝ)) * ((n : ℝ) + 1) ^ e_fin
  have hP_to_full : ((n : ℝ) + 1) ^ k * P_inner ≤ E_full := by
    have heq : ((n : ℝ) + 1) ^ k * P_inner =
        (2 : ℝ) ^ (δ_m * (n : ℝ)) * ((n : ℝ) + 1) ^ (k + (2 * d_max + 2)) := by
      dsimp only [P_inner]; rw [pow_add]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnr1 (by omega)) (by positivity)
  have hP_le_full : P_inner ≤ E_full :=
    (le_mul_of_one_le_left hP_nn (one_le_pow₀ hnr1)).trans hP_to_full
  have hE_ge1 : (1 : ℝ) ≤ E_full := hP_ge1.trans hP_le_full
  have hloop_le : (N_prof + 1 : ℝ) *
      (E_m + ((L_small : ℝ) + 1) ^ d_mk + ((L_small : ℝ) + 1) ^ d_inc +
        (L_small : ℝ) + ((k : ℝ) * ((n : ℝ) + 1) + 8) ^ 2 + 16) * 64 ≤
      128 * (3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) * E_full := by
    have hEm_nn : 0 ≤ E_m := by
      have : (0 : ℝ) ≤ (2 - ε_m) ^ n := pow_nonneg (by linarith only [hε1]) _
      positivity
    have hinner_nn : 0 ≤ E_m + ((L_small : ℝ) + 1) ^ d_mk + ((L_small : ℝ) + 1) ^ d_inc +
        (L_small : ℝ) + ((k : ℝ) * ((n : ℝ) + 1) + 8) ^ 2 + 16 := by positivity
    have h1 := mul_le_mul hN_le hinner hinner_nn (by positivity)
    have h2 : 2 * ((n : ℝ) + 1) ^ k *
        ((3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) * P_inner) * 64 =
        128 * (3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) *
          (((n : ℝ) + 1) ^ k * P_inner) := by ring
    calc _ ≤ (2 * ((n : ℝ) + 1) ^ k *
          ((3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) * P_inner)) * 64 :=
          mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = 128 * (3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) *
          (((n : ℝ) + 1) ^ k * P_inner) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left hP_to_full (by positivity)
  have hdef_le : ((L_G : ℝ) + 1) ^ d_def ≤ K_s ^ (d_max + 2) * E_full :=
    ((hpow_LG d_def ((le_max_left _ _).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_left hP_ge_poly (by positivity))).trans
      (mul_le_mul_of_nonneg_left hP_le_full (by positivity))
  have hpow_le : ((L_G : ℝ) + 1) ^ d_pow ≤ K_s ^ (d_max + 2) * E_full :=
    ((hpow_LG d_pow ((le_max_right _ _).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_left hP_ge_poly (by positivity))).trans
      (mul_le_mul_of_nonneg_left hP_le_full (by positivity))
  have hLG_full : (L_G : ℝ) ≤ K_s ^ (d_max + 2) * E_full :=
    (hLG_le_Ls.trans hLs_P).trans (mul_le_mul_of_nonneg_left hP_le_full (by positivity))
  have hEm_full : 64 * E_m ≤ 128 * (C_m : ℝ) * E_full := by
    have h1 := hEm_le.trans (mul_le_mul_of_nonneg_left hP_le_full (by positivity))
    linarith only [h1]
  have hLs_full : 64 * (L_small : ℝ) ≤ 64 * K_s ^ (d_max + 2) * E_full := by
    have h1 := hLs_P.trans (mul_le_mul_of_nonneg_left hP_le_full (by positivity))
    linarith only [h1]
  have htotal : (L_G : ℝ) + ((L_G : ℝ) + 1) ^ d_def + ((L_G : ℝ) + 1) ^ d_pow +
      (N_prof + 1 : ℝ) *
        (E_m + ((L_small : ℝ) + 1) ^ d_mk + ((L_small : ℝ) + 1) ^ d_inc +
          (L_small : ℝ) + ((k : ℝ) * ((n : ℝ) + 1) + 8) ^ 2 + 16) * 64 +
      64 * E_m + 64 * (L_small : ℝ) + 64 ≤ K_tot * E_full := by
    have hKs_nn : (0 : ℝ) ≤ K_s ^ (d_max + 2) := by positivity
    have hCm_nn : (0 : ℝ) ≤ (C_m : ℝ) := Nat.cast_nonneg C_m
    have hkq_nn : (0 : ℝ) ≤ ((k : ℝ) + 8) ^ 2 := by positivity
    have h64 : (64 : ℝ) ≤ 64 * E_full := by linarith only [hE_ge1]
    have hcoef : 67 * K_s ^ (d_max + 2) + 128 * (C_m : ℝ) + 64 +
        128 * (3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) ≤ K_tot := by
      dsimp only [K_tot]; linarith only [hKs_nn, hCm_nn, hkq_nn]
    have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ E_full)
    have hdist : (67 * K_s ^ (d_max + 2) + 128 * (C_m : ℝ) + 64 +
        128 * (3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16)) * E_full =
        3 * (K_s ^ (d_max + 2) * E_full) + 64 * K_s ^ (d_max + 2) * E_full +
        128 * (C_m : ℝ) * E_full + 64 * E_full +
        128 * (3 * K_s ^ (d_max + 2) + 2 * (C_m : ℝ) + ((k : ℝ) + 8) ^ 2 + 16) * E_full := by ring
    linarith only [hLG_full, hdef_le, hpow_le, hloop_le, hEm_full, hLs_full, h64, hmul, hdist]
  have hC_ge : C_sub * K_tot ≤ (C : ℝ) := by
    have hceil := Nat.le_ceil (C_sub * K_tot)
    dsimp only [C]; rw [Nat.cast_add]; linarith only [hceil]
  calc _ ≤ K_tot * (C_sub * (2 - ε) ^ n) :=
        htotal.trans (mul_le_mul_of_nonneg_left (hsub n) (by positivity))
    _ = C_sub * K_tot * (2 - ε) ^ n := by ring
    _ ≤ (C : ℝ) * (2 - ε) ^ n :=
        mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith only [hε1']) _)
    _ ≤ (C : ℝ) * (2 - ε) ^ n + (C : ℝ) := by exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-! ### `Theorem thm:fin` (`main.tex:101-103`) -/

/-- **`Theorem thm:fin` (`main.tex:101-103`) on canonical adjacency-matrix graphs**: for every
`k : ℕ`, there exists `ε ∈ (0, 1)` such that `AdjGraph.KColoringAdj k` is solved by a randomized
algorithm with one-sided `RP` error `1 / 3` (accepting yes-instances with probability at least
`2 / 3` and rejecting all no-instances) in multi-tape TM time `O((2 - ε) ^ n)`. -/
theorem theorem_fin_adj (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      SolvesWithErrorInTimeO (PromiseProblem.ofSet (AdjGraph.KColoringAdj k))
        AdjGraph.encAdjGraph
        (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
        (fun G => (2 - ε) ^ G.n) := by
  match k with
  | 0 =>
    have hf : ComputableInPolyTime (fun G : AdjGraph => decide (G.n = 0))
        AdjGraph.encAdjGraph encBool :=
      (unary_beq computableInPolyTime_adjGraph_n_unary (const 0)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
    refine fin_adj_of_polytime 0 _ hf fun G => ?_
    rw [AdjGraph.mem_KColoringAdj_iff, decide_eq_true_eq]
    constructor
    · intro hn0
      exact ⟨SimpleGraph.Coloring.mk (fun v => absurd v.isLt (by omega))
        (fun {v} => absurd v.isLt (by omega))⟩
    · rintro ⟨col⟩
      by_contra hne
      exact Fin.elim0 (col ⟨0, Nat.pos_of_ne_zero hne⟩)
  | 1 =>
    let f : AdjGraph → Bool := fun G => isIndepMask G (List.replicate G.n true)
    have hf : ComputableInPolyTime f AdjGraph.encAdjGraph encBool :=
      computableInPolyTime_isIndepMask.comp
        (id'.prod ((bitsReplicate true).comp computableInPolyTime_adjGraph_n_unary))
    refine fin_adj_of_polytime 1 f hf fun G => ?_
    rw [AdjGraph.mem_KColoringAdj_iff, isIndepMask_eq_true_iff]
    constructor
    · intro h
      refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} hadj => ?_⟩
      have hu : u ∈ setOfBits G.n (List.replicate G.n true) := by
        rw [mem_setOfBits_iff, List.getD_eq_getElem _ false (by simp [u.isLt]),
          List.getElem_replicate]
      have hv : v ∈ setOfBits G.n (List.replicate G.n true) := by
        rw [mem_setOfBits_iff, List.getD_eq_getElem _ false (by simp [v.isLt]),
          List.getElem_replicate]
      exact absurd hadj (h u v hu hv)
    · rintro ⟨col⟩ u v _ _ hadj
      exact col.valid hadj (Subsingleton.elim (col u) (col v))
  | 2 =>
    let f : AdjGraph → Bool := fun G =>
      (List.range (G.n + 1)).any fun t =>
        twoColorableExactSizes G (List.replicate G.n true) t (G.n - t)
    have hn := computableInPolyTime_adjGraph_n_unary
    have hall := (bitsReplicate true).comp (hn.comp (fst AdjGraph.encAdjGraph encUnary))
    have htest : ComputableInPolyTime
        (fun p : AdjGraph × ℕ =>
          twoColorableExactSizes p.1 (List.replicate p.1.n true) p.2 (p.1.n - p.2))
        (encPair AdjGraph.encAdjGraph encUnary) encBool :=
      computableInPolyTime_twoColorableExactSizes.comp
        (((fst _ _).prod hall).prod
          ((snd _ _).prod (unary_sub' (hn.comp (fst _ _)) (snd _ _))))
    have hf : ComputableInPolyTime f AdjGraph.encAdjGraph encBool :=
      anyWithInput (unary_range' (unary_add' hn (const 1))) htest
    have hall_set : ∀ G : AdjGraph, setOfBits G.n (List.replicate G.n true) = Finset.univ := by
      intro G; ext u
      simp only [mem_setOfBits_iff, Finset.mem_univ, iff_true]
      rw [List.getD_eq_getElem _ false (by simp [u.isLt]), List.getElem_replicate]
    refine fin_adj_of_polytime 2 f hf fun G => ?_
    rw [AdjGraph.mem_KColoringAdj_iff]
    dsimp only [f]
    simp only [List.any_eq_true, List.mem_range, twoColorableExactSizes_iff, hall_set]
    constructor
    · rintro ⟨_, _, _, col, hcol, _⟩
      exact ⟨SimpleGraph.Coloring.mk (fun u => if col u then 1 else 0) fun {u v} hadj => by
        have hne := hcol u (Finset.mem_univ _) v (Finset.mem_univ _) hadj
        cases hu : col u <;> cases hv : col v <;> simp_all⟩
    · rintro ⟨col⟩
      let t := (Finset.univ.filter fun u : Fin G.n => col u = 0).card
      have ht_le : t ≤ G.n := by
        simpa [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun u : Fin G.n => col u = 0)
      refine ⟨t, by omega, by simp; omega, fun u => decide (col u = 1), fun u _ v _ hadj => ?_, ?_⟩
      · have hne := col.valid hadj
        intro heq
        have h01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> simp
        rcases h01 (col u) with hu | hu <;> rcases h01 (col v) with hv | hv <;> simp_all
      · have heq : (Finset.univ.filter fun u : Fin G.n => decide (col u = 1) = false) =
            Finset.univ.filter fun u : Fin G.n => col u = 0 := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
          have h01 : col u = 0 ∨ col u = 1 := by
            have hall2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> simp
            exact hall2 (col u)
          constructor
          · intro hne
            rcases h01 with h | h
            · exact h
            · exact absurd h hne
          · intro h0'; rw [h0']; decide
        rw [heq]
  | k + 3 =>
    have hk1 : 1 ≤ k + 3 := by omega
    obtain ⟨ε_m, ℓ_m, V_m, Tℓ_m, Sℓ_m, Tv_m, Sv_m, C_m,
      hεm0, hεm1, hℓ_m, hV_m, hℓ_m_n, hbd_cm, hbd_vm, hsound_m, hcomp_m⟩ :=
      theorem_main_raw (k + 3)
    let defProf : AdjGraph → ProfileInput (k + 3) := fun G => ⟨G, defaultProfile (k + 3) G.n hk1⟩
    have hdef_poly : ComputableInPolyTime defProf AdjGraph.encAdjGraph (encProfileInput (k + 3)) :=
      (id'.prod (cons' computableInPolyTime_adjGraph_n_unary
        (const (List.replicate (k + 2) 0)))).of_enc_eq fun G => by
        rw [encProfileInput_apply]; dsimp only [defProf]
        rw [profileCountsList_defaultProfile (k + 3) G.n hk1]; rfl
    obtain ⟨d_def, _, hdef_deg⟩ := hdef_poly.exists_degree
    let ℓ_fin : AdjGraph → ℕ := fun G => ℓ_m (defProf G)
    have hℓ_fin : ComputableInO ℓ_fin AdjGraph.encAdjGraph encUnary
        (fun G => ((AdjGraph.encAdjGraph G).length + 1) ^ d_def + Tℓ_m (defProf G))
        (fun G => ((AdjGraph.encAdjGraph G).length + 1) ^ d_def + Sℓ_m (defProf G)) :=
      hℓ_m.comp hdef_deg.inO
    let encSmall := encPair AdjGraph.encAdjGraph (encPair encNat encBool)
    let encSt := encPair encBits encSmall
    let step : List Bool × (AdjGraph × (ℕ × Bool)) → List Bool × (AdjGraph × (ℕ × Bool)) :=
      fun st =>
        let w := st.1
        let G := st.2.1
        let idx := st.2.2.1
        let found := st.2.2.2
        let prof := mkProfileOrDefault (k + 3) hk1 G (decodeProfileCounts (k + 3) (G.n + 1) idx)
        (w, (G, (idx + 1, if found then true else V_m (prof, w))))
    let init : AdjGraph × List Bool → List Bool × (AdjGraph × (ℕ × Bool)) :=
      fun p => (p.2, (p.1, (0, false)))
    let numIters : AdjGraph × List Bool → ℕ := fun p => (p.1.n + 1) ^ (k + 3)
    let V_fin : AdjGraph × List Bool → Bool := fun p => (step^[numIters p] (init p)).2.2.2
    have hiter_inv : ∀ (G : AdjGraph) (w : List Bool) (j : ℕ),
        (step^[j] (init (G, w))).1 = w ∧
        (step^[j] (init (G, w))).2.1 = G ∧
        (step^[j] (init (G, w))).2.2.1 = j ∧
        ((step^[j] (init (G, w))).2.2.2 = true ↔
          ∃ i < j, V_m (mkProfileOrDefault (k + 3) hk1 G
            (decodeProfileCounts (k + 3) (G.n + 1) i), w) = true) := by
      intro G w j
      induction j with
      | zero => simp [init]
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨h1, h2, h3, h4⟩ := ih
        dsimp only [step]
        rw [h1, h2, h3]
        refine ⟨rfl, rfl, rfl, ?_⟩
        constructor
        · intro ht
          split_ifs at ht with hf
          · obtain ⟨i, hi, hvi⟩ := h4.mp hf
            exact ⟨i, by omega, hvi⟩
          · exact ⟨j, by omega, ht⟩
        · rintro ⟨i, hi, hvi⟩
          split_ifs with hf
          · rfl
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact absurd (h4.mpr ⟨i, hlt, hvi⟩) hf
            · exact hvi
    have hpow_poly : ComputableInPolyTime (fun G : AdjGraph => (G.n + 1) ^ (k + 3))
        AdjGraph.encAdjGraph encNat :=
      (computableInPolyTime_natPowConst (k + 3)).comp
        (binary_add' (unary_to_binary.comp computableInPolyTime_adjGraph_n_unary) (const 1))
    obtain ⟨d_pow, _, hpow_deg⟩ := hpow_poly.exists_degree
    have hnumIters_o := hpow_deg.inO.comp (ComputableInO.fst AdjGraph.encAdjGraph encBits)
    have hinit_o : ComputableInO init (encPair AdjGraph.encAdjGraph encBits) encSt
        (fun p => (encPair AdjGraph.encAdjGraph encBits p).length +
          ((encPair AdjGraph.encAdjGraph encBits p).length +
            (encPair AdjGraph.encAdjGraph encBits p).length))
        (fun p => (encPair AdjGraph.encAdjGraph encBits p).length +
          ((encPair AdjGraph.encAdjGraph encBits p).length + 0)) :=
      (ComputableInO.snd AdjGraph.encAdjGraph encBits).prod
        ((ComputableInO.fst AdjGraph.encAdjGraph encBits).prod (ComputableInO.constZero (0, false)))
    have hmk_small : ComputableInPolyTime
        (fun q : AdjGraph × (ℕ × Bool) =>
          mkProfileOrDefault (k + 3) hk1 q.1 (decodeProfileCounts (k + 3) (q.1.n + 1) q.2.1))
        encSmall (encProfileInput (k + 3)) :=
      (computableInPolyTime_mkProfileFromIdx (k + 3) hk1).comp
        ((fst _ _).prod ((fst encNat encBool).comp (snd _ _)))
    obtain ⟨d_mk, _, hmk_deg⟩ := hmk_small.exists_degree
    have hinc_small : ComputableInPolyTime (fun q : AdjGraph × (ℕ × Bool) => q.2.1 + 1)
        encSmall encNat :=
      binary_add' ((fst encNat encBool).comp (snd _ _)) (const 1)
    obtain ⟨d_inc, _, hinc_deg⟩ := hinc_small.exists_degree
    have hG_st := (ComputableInO.fst AdjGraph.encAdjGraph (encPair encNat encBool)).comp
      (ComputableInO.snd encBits encSmall)
    have hfound_st := (ComputableInO.snd encNat encBool).comp
      ((ComputableInO.snd AdjGraph.encAdjGraph (encPair encNat encBool)).comp
        (ComputableInO.snd encBits encSmall))
    have hinc_st := hinc_deg.inO.comp (ComputableInO.snd encBits encSmall)
    have hprof_st := hmk_deg.inO.comp (ComputableInO.snd encBits encSmall)
    have hVm_st := hV_m.comp (hprof_st.prod (ComputableInO.fst encBits encSmall))
    have hfound'_st := hfound_st.ite (ComputableInO.constZero true) hVm_st
    have hstep_o := (ComputableInO.fst encBits encSmall).prod
      (hG_st.prod (hinc_st.prod hfound'_st))
    let LsmallFn (G : AdjGraph) : ℕ :=
      2 * (AdjGraph.encAdjGraph G).length + 2 * ((k + 3) * (G.n + 1) + 4) + 16
    let vmCost (p : AdjGraph × List Bool) (j : ℕ) : ℕ :=
      Tv_m (mkProfileOrDefault (k + 3) hk1 p.1 (decodeProfileCounts (k + 3) (p.1.n + 1) j), p.2) +
      Sv_m (mkProfileOrDefault (k + 3) hk1 p.1 (decodeProfileCounts (k + 3) (p.1.n + 1) j), p.2)
    let maxVm (p : AdjGraph × List Bool) : ℕ :=
      listMax (vmCost p) (List.range ((p.1.n + 1) ^ (k + 3) + 1))
    let B_it (p : AdjGraph × List Bool) : ℕ := 2 * p.2.length + LsmallFn p.1 + 1
    let R_it (p : AdjGraph × List Bool) : ℕ :=
      16 * B_it p + (LsmallFn p.1 + 1) ^ d_mk + (LsmallFn p.1 + 1) ^ d_inc + maxVm p
    have hlog_pow : ∀ (n : ℕ) (j : ℕ), j ≤ (n + 1) ^ (k + 3) →
        (encNat j).length ≤ (k + 3) * (n + 1) + 2 := by
      intro n j hj
      have h1 : (n + 1) ^ (k + 3) ≤ 2 ^ ((k + 3) * (n + 1)) := by
        calc (n + 1) ^ (k + 3) ≤ (2 ^ (n + 1)) ^ (k + 3) :=
              Nat.pow_le_pow_left Nat.lt_two_pow_self.le (k + 3)
          _ = 2 ^ ((k + 3) * (n + 1)) := by rw [← pow_mul, mul_comm]
      have hlen := length_encNat_le_log2_add_two (j := j) (N := 2 ^ ((k + 3) * (n + 1)))
        (hj.trans (h1.trans (Nat.le_succ _)))
      have hlog : Nat.log2 (2 ^ ((k + 3) * (n + 1))) ≤ (k + 3) * (n + 1) := by
        rw [Nat.log2_two_pow]
      omega
    have hsmall_le : ∀ (p : AdjGraph × List Bool) (j : ℕ), j ≤ numIters p →
        (encSmall (step^[j] (init p)).2).length ≤ LsmallFn p.1 := by
      intro ⟨G, w⟩ j hj
      obtain ⟨_, h2, h3, _⟩ := hiter_inv G w j
      dsimp only [encSmall]
      rw [length_encPair, length_encPair, encBool_apply, List.length_singleton, h2, h3]
      have hlj := hlog_pow G.n j hj
      dsimp only [LsmallFn]; omega
    have hstate_le : ∀ (p : AdjGraph × List Bool) (j : ℕ), j ≤ numIters p →
        (encSt (step^[j] (init p))).length ≤ B_it p := by
      intro ⟨G, w⟩ j hj
      obtain ⟨h1, _, _, _⟩ := hiter_inv G w j
      dsimp only [encSt]
      rw [length_encPair, encBits_apply, h1]
      have hs := hsmall_le (G, w) j hj
      dsimp only [B_it] at hs ⊢; omega
    have hmaxVm_ge : ∀ (p : AdjGraph × List Bool) (j : ℕ), j ≤ numIters p →
        vmCost p j ≤ maxVm p := fun p j hj =>
      le_listMax (List.mem_range.mpr (by dsimp only [numIters] at hj; omega))
    have hround_le : ∀ (p : AdjGraph × List Bool) (j : ℕ), j ≤ numIters p →
        let st := step^[j] (init p)
        (encSt st).length +
          (((encSt st).length + (encSmall st.2).length) +
            (((encSt st).length + ((encSmall st.2).length + 1) ^ d_inc) +
              ((((encSt st).length + (encSmall st.2).length) +
                (encPair encNat encBool st.2.2).length) +
                if st.2.2.2 = true then (encSt st).length
                else ((encSt st).length + ((encSmall st.2).length + 1) ^ d_mk) + (encSt st).length +
                  Tv_m (mkProfileOrDefault (k + 3) hk1 st.2.1
                    (decodeProfileCounts (k + 3) (st.2.1.n + 1) st.2.2.1), st.1)))) ≤
          R_it p := by
      intro ⟨G, w⟩ j hj st
      obtain ⟨h1, h2, h3, _⟩ := hiter_inv G w j
      have hstB := hstate_le (G, w) j hj
      have hsmL := hsmall_le (G, w) j hj
      dsimp only at hsmL
      have hsmB : (encSmall st.2).length ≤ B_it (G, w) := hsmL.trans (by dsimp only [B_it]; omega)
      have hpair2_le : (encPair encNat encBool st.2.2).length ≤ (encSmall st.2).length := by
        dsimp only [encSmall]
        rw [length_encPair (enc₁ := AdjGraph.encAdjGraph)]
        omega
      have hmk_p : ((encSmall st.2).length + 1) ^ d_mk ≤ (LsmallFn G + 1) ^ d_mk :=
        Nat.pow_le_pow_left (Nat.succ_le_succ hsmL) d_mk
      have hinc_p : ((encSmall st.2).length + 1) ^ d_inc ≤ (LsmallFn G + 1) ^ d_inc :=
        Nat.pow_le_pow_left (Nat.succ_le_succ hsmL) d_inc
      have hvm : vmCost (G, w) j ≤ maxVm (G, w) := hmaxVm_ge (G, w) j hj
      dsimp only [st] at h1 h2 h3 hstB hsmL hsmB hpair2_le hmk_p hinc_p ⊢
      rw [h1, h2, h3]
      dsimp only [vmCost] at hvm
      split_ifs <;> (dsimp only [R_it]; omega)
    have hspace_le : ∀ (p : AdjGraph × List Bool) (j : ℕ), j ≤ numIters p →
        let st := step^[j] (init p)
        (encSt st).length +
          (((encSt st).length + (encSmall st.2).length) +
            (((encSt st).length + ((encSmall st.2).length + 1) ^ d_inc) +
              ((((encSt st).length + (encSmall st.2).length) +
                (encPair encNat encBool st.2.2).length) +
                if st.2.2.2 = true then 0
                else ((encSt st).length + ((encSmall st.2).length + 1) ^ d_mk) + (encSt st).length +
                  Sv_m (mkProfileOrDefault (k + 3) hk1 st.2.1
                    (decodeProfileCounts (k + 3) (st.2.1.n + 1) st.2.2.1), st.1)))) ≤
          R_it p := by
      intro ⟨G, w⟩ j hj st
      obtain ⟨h1, h2, h3, _⟩ := hiter_inv G w j
      have hstB := hstate_le (G, w) j hj
      have hsmL := hsmall_le (G, w) j hj
      dsimp only at hsmL
      have hsmB : (encSmall st.2).length ≤ B_it (G, w) := hsmL.trans (by dsimp only [B_it]; omega)
      have hpair2_le : (encPair encNat encBool st.2.2).length ≤ (encSmall st.2).length := by
        dsimp only [encSmall]
        rw [length_encPair (enc₁ := AdjGraph.encAdjGraph)]
        omega
      have hmk_p : ((encSmall st.2).length + 1) ^ d_mk ≤ (LsmallFn G + 1) ^ d_mk :=
        Nat.pow_le_pow_left (Nat.succ_le_succ hsmL) d_mk
      have hinc_p : ((encSmall st.2).length + 1) ^ d_inc ≤ (LsmallFn G + 1) ^ d_inc :=
        Nat.pow_le_pow_left (Nat.succ_le_succ hsmL) d_inc
      have hvm : vmCost (G, w) j ≤ maxVm (G, w) := hmaxVm_ge (G, w) j hj
      dsimp only [st] at h1 h2 h3 hstB hsmL hsmB hpair2_le hmk_p hinc_p ⊢
      rw [h1, h2, h3]
      dsimp only [vmCost] at hvm
      split_ifs <;> (dsimp only [R_it]; omega)
    let _ : Inhabited AdjGraph :=
      ⟨⟨0, [], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi _ _ => absurd hi (Nat.not_lt_zero _)⟩⟩
    have hloop_o := ComputableInO.iterate hnumIters_o hinit_o hstep_o hround_le hspace_le hstate_le
    have hV_fin : ComputableInO V_fin (encPair AdjGraph.encAdjGraph encBits) encBool _ _ :=
      ((ComputableInO.snd encNat encBool).comp
        ((ComputableInO.snd AdjGraph.encAdjGraph (encPair encNat encBool)).comp
          (ComputableInO.snd encBits encSmall))).comp hloop_o
    obtain ⟨ε, C, hε0, hε1, hbd_fin⟩ := fin_adj_ge3_asymptotics
      (k := k + 3) (C_m := C_m) (d_def := d_def) (d_pow := d_pow) (d_mk := d_mk) (d_inc := d_inc)
      hεm0 hεm1
    have h34 : SolvesWithErrorInTimeO (PromiseProblem.ofSet (AdjGraph.KColoringAdj (k + 3)))
        AdjGraph.encAdjGraph
        (ErrorModel.oneSidedRP (3 / 4) (by norm_num) (by norm_num))
        (fun G => (2 - ε) ^ G.n) := by
      refine ⟨ℓ_fin, V_fin, _, _, _, _, C, hℓ_fin, hV_fin, fun G w hw => ?_, fun G hG => ?_,
        fun G hG => ?_⟩
      · have hw_m : w.length = ℓ_m (defProf G) := hw
        have hcm := hbd_cm (defProf G)
        have hlen_w : (w.length : ℝ) ≤ (C_m : ℝ) * (2 - ε_m) ^ G.n + C_m := by
          rw [hw_m]
          have hTℓ : (0 : ℝ) ≤ Tℓ_m (defProf G) := Nat.cast_nonneg _
          have hSℓ : (0 : ℝ) ≤ Sℓ_m (defProf G) := Nat.cast_nonneg _
          linarith only [hcm, hTℓ, hSℓ]
        have hTℓ_le : (Tℓ_m (defProf G) : ℝ) ≤ (C_m : ℝ) * (2 - ε_m) ^ G.n + C_m := by
          have h1 : (0 : ℝ) ≤ ℓ_m (defProf G) := Nat.cast_nonneg _
          have h2 : (0 : ℝ) ≤ Sℓ_m (defProf G) := Nat.cast_nonneg _
          linarith only [hcm, h1, h2]
        have hmaxVm_le : (maxVm (G, w) : ℝ) ≤ (C_m : ℝ) * (2 - ε_m) ^ G.n + C_m := by
          have hreal : ∀ (f : ℕ → ℕ) (l : List ℕ),
              (∀ a ∈ l, (f a : ℝ) ≤ (C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) →
              (listMax f l : ℝ) ≤ (C_m : ℝ) * (2 - ε_m) ^ G.n + C_m := by
            intro f l hl
            induction l with
            | nil =>
              have h0 : listMax f [] = 0 := Nat.le_zero.mp (listMax_le fun _ h => by cases h)
              rw [h0, Nat.cast_zero]
              have : (0 : ℝ) ≤ (2 - ε_m) ^ G.n := pow_nonneg (by linarith only [hεm1]) _
              positivity
            | cons a l ih =>
              have ha := hl a (List.mem_cons_self ..)
              have hrest := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
              have hle : listMax f (a :: l) ≤ max (f a) (listMax f l) := by
                refine listMax_le fun x hx => ?_
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact le_max_left _ _
                · exact (le_listMax hmem).trans (le_max_right _ _)
              have hcast : (listMax f (a :: l) : ℝ) ≤ max (f a : ℝ) (listMax f l : ℝ) := by
                exact_mod_cast hle
              exact hcast.trans (max_le ha hrest)
          refine hreal (vmCost (G, w)) _ fun j _ => ?_
          set xj := mkProfileOrDefault (k + 3) hk1 G (decodeProfileCounts (k + 3) (G.n + 1) j)
          have hxjG : xj.G = G := mkProfileOrDefault_G _ _ _ _
          have hlen_j : w.length = ℓ_m xj :=
            hw_m.trans (hℓ_m_n (defProf G) xj (by rw [hxjG]))
          have hvm_j := hbd_vm xj w hlen_j
          rw [hxjG] at hvm_j
          have h1 : (0 : ℝ) ≤ (encProfileInput (k + 3) xj).length := Nat.cast_nonneg _
          have h2 : (0 : ℝ) ≤ Tℓ_m xj := Nat.cast_nonneg _
          have h3 : (0 : ℝ) ≤ Sℓ_m xj := Nat.cast_nonneg _
          dsimp only [vmCost]; rw [Nat.cast_add]; linarith only [hvm_j, h1, h2, h3]
        have hlogN : ((encNat (numIters (G, w))).length + 1 : ℝ) ^ 2 ≤
            (((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8) ^ 2 := by
          have h1 := hlog_pow G.n (numIters (G, w)) le_rfl
          have h2 : ((encNat (numIters (G, w))).length + 1 : ℝ) ≤
              ((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8 := by
            have : (encNat (numIters (G, w))).length + 1 ≤ (k + 3) * (G.n + 1) + 8 := by omega
            exact_mod_cast this
          exact pow_le_pow_left₀ (by positivity) h2 2
        have hst_fin_le : (encSt (step^[numIters (G, w)] (init (G, w)))).length ≤ B_it (G, w) :=
          hstate_le (G, w) (numIters (G, w)) le_rfl
        have hsm_fin_le : (encSmall (step^[numIters (G, w)] (init (G, w))).2).length ≤
            LsmallFn G := hsmall_le (G, w) (numIters (G, w)) le_rfl
        have hpair_in : ((encPair AdjGraph.encAdjGraph encBits (G, w)).length : ℝ) =
            2 * ((AdjGraph.encAdjGraph G).length : ℝ) + 1 + (w.length : ℝ) := by
          rw [length_encPair, encBits_apply]; push_cast; ring
        have hLG_le_Ls_nat : (AdjGraph.encAdjGraph G).length ≤ LsmallFn G := by
          dsimp only [LsmallFn]; omega
        have hLG_le_Ls : ((AdjGraph.encAdjGraph G).length : ℝ) ≤ (LsmallFn G : ℝ) := by
          exact_mod_cast hLG_le_Ls_nat
        have hB_le : (B_it (G, w) : ℝ) ≤
            2 * ((C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) + (LsmallFn G : ℝ) + 1 := by
          dsimp only [B_it]; push_cast; linarith only [hlen_w]
        have hR_le : (R_it (G, w) : ℝ) ≤
            33 * ((C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) + 16 * (LsmallFn G : ℝ) + 16 +
            ((LsmallFn G : ℝ) + 1) ^ d_mk + ((LsmallFn G : ℝ) + 1) ^ d_inc := by
          dsimp only [R_it]; push_cast; linarith only [hB_le, hmaxVm_le]
        have hstep_sum : (R_it (G, w) : ℝ) + (B_it (G, w) : ℝ) +
            ((encNat (numIters (G, w))).length + 1 : ℝ) ^ 2 ≤
            35 * (((C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) + ((LsmallFn G : ℝ) + 1) ^ d_mk +
              ((LsmallFn G : ℝ) + 1) ^ d_inc + (LsmallFn G : ℝ) +
              (((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8) ^ 2 + 16) := by
          have hEm_nn : (0 : ℝ) ≤ (C_m : ℝ) * (2 - ε_m) ^ G.n + C_m := by
            have : (0 : ℝ) ≤ (2 - ε_m) ^ G.n := pow_nonneg (by linarith only [hεm1]) _
            positivity
          have hLs_nn : (0 : ℝ) ≤ LsmallFn G := Nat.cast_nonneg _
          have hmk_nn : (0 : ℝ) ≤ ((LsmallFn G : ℝ) + 1) ^ d_mk := by positivity
          have hinc_nn : (0 : ℝ) ≤ ((LsmallFn G : ℝ) + 1) ^ d_inc := by positivity
          have hlog_nn : (0 : ℝ) ≤ (((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8) ^ 2 := by positivity
          linarith only [hR_le, hB_le, hlogN, hEm_nn, hLs_nn, hmk_nn, hinc_nn, hlog_nn]
        have hbdG := hbd_fin G
        have hN_nn : (0 : ℝ) ≤ ((G.n + 1) ^ (k + 3) : ℕ) + 1 := by positivity
        have hmul_loop := mul_le_mul_of_nonneg_left hstep_sum hN_nn
        have hst_r : ((encSt (step^[numIters (G, w)] (init (G, w)))).length : ℝ) ≤
            (B_it (G, w) : ℝ) := by exact_mod_cast hst_fin_le
        have hsm_r : ((encSmall (step^[numIters (G, w)] (init (G, w))).2).length : ℝ) ≤
            (LsmallFn G : ℝ) := by exact_mod_cast hsm_fin_le
        have hpair2_fin_nat :
            (encPair encNat encBool (step^[numIters (G, w)] (init (G, w))).2.2).length ≤
            LsmallFn G := by
          have hle : (encPair encNat encBool (step^[numIters (G, w)] (init (G, w))).2.2).length ≤
              (encSmall (step^[numIters (G, w)] (init (G, w))).2).length := by
            dsimp only [encSmall]
            rw [length_encPair (enc₁ := AdjGraph.encAdjGraph)]
            omega
          exact hle.trans hsm_fin_le
        have hpair2_fin :
            ((encPair encNat encBool (step^[numIters (G, w)] (init (G, w))).2.2).length : ℝ) ≤
            (LsmallFn G : ℝ) := by exact_mod_cast hpair2_fin_nat
        have hEm_nn : (0 : ℝ) ≤ (C_m : ℝ) * (2 - ε_m) ^ G.n + C_m := by
          have : (0 : ℝ) ≤ (2 - ε_m) ^ G.n := pow_nonneg (by linarith only [hεm1]) _
          positivity
        have hLs_nn : (0 : ℝ) ≤ LsmallFn G := Nat.cast_nonneg _
        have hmk_nn : (0 : ℝ) ≤ ((LsmallFn G : ℝ) + 1) ^ d_mk := by positivity
        have hinc_nn : (0 : ℝ) ≤ ((LsmallFn G : ℝ) + 1) ^ d_inc := by positivity
        have hlog_nn : (0 : ℝ) ≤ (((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8) ^ 2 := by positivity
        have hN_mul_ge : ((((G.n + 1) ^ (k + 3) : ℕ) : ℝ) + 1) *
            (35 * (((C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) + ((LsmallFn G : ℝ) + 1) ^ d_mk +
              ((LsmallFn G : ℝ) + 1) ^ d_inc + (LsmallFn G : ℝ) +
              (((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8) ^ 2 + 16)) ≤
            ((((G.n + 1) ^ (k + 3) : ℕ) : ℝ) + 1) *
            (((C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) + ((LsmallFn G : ℝ) + 1) ^ d_mk +
              ((LsmallFn G : ℝ) + 1) ^ d_inc + (LsmallFn G : ℝ) +
              (((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8) ^ 2 + 16) * 64 := by
          have hpos_inner : 0 ≤ ((C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) +
              ((LsmallFn G : ℝ) + 1) ^ d_mk + ((LsmallFn G : ℝ) + 1) ^ d_inc + (LsmallFn G : ℝ) +
              (((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8) ^ 2 + 16 := by
            linarith only [hEm_nn, hLs_nn, hmk_nn, hinc_nn, hlog_nn]
          have hprod_nn := mul_nonneg hN_nn hpos_inner
          linarith only [hprod_nn]
        have hbdG' : ((AdjGraph.encAdjGraph G).length : ℝ) +
            ((AdjGraph.encAdjGraph G).length + 1 : ℝ) ^ d_def +
            ((AdjGraph.encAdjGraph G).length + 1 : ℝ) ^ d_pow +
            ((((G.n + 1) ^ (k + 3) : ℕ) : ℝ) + 1) *
              (((C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) + ((LsmallFn G : ℝ) + 1) ^ d_mk +
                ((LsmallFn G : ℝ) + 1) ^ d_inc + (LsmallFn G : ℝ) +
                (((k + 3 : ℕ) : ℝ) * ((G.n : ℝ) + 1) + 8) ^ 2 + 16) * 64 +
            64 * ((C_m : ℝ) * (2 - ε_m) ^ G.n + C_m) + 64 * (LsmallFn G : ℝ) + 64 ≤
            (C : ℝ) * (2 - ε) ^ G.n + C := hbdG
        dsimp only [Function.comp_apply, numIters] at hmul_loop ⊢
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
          hpair_in] at hbdG' hmul_loop hN_mul_ge ⊢
        dsimp only [encSt, encSmall] at hst_r hsm_r
        linarith only [hbdG', hTℓ_le, hlen_w, hLG_le_Ls, hB_le, hst_r, hsm_r, hpair2_fin,
          hmul_loop, hN_mul_ge, hEm_nn, hLs_nn]
      · have hG' : G ∈ AdjGraph.KColoringAdj (k + 3) := hG
        rw [AdjGraph.mem_KColoringAdj_iff] at hG'
        obtain ⟨col⟩ := hG'
        let p : Profile (k + 3) G.n := coloringProfile col
        have hprof : HasProfileColoring G.toSimpleGraph p :=
          hasProfileColoring_iff.mpr ⟨col, coloringHasProfile_iff.mpr fun _ => rfl⟩
        have hlt_all : ∀ c ∈ profileCountsList p, c < G.n + 1 := by
          intro c hc
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hik : i < k + 3 := by rw [length_profileCountsList] at hi; exact hi
          rw [← List.getD_eq_getElem _ 0 hi, getD_profileCountsList p ⟨i, hik⟩]
          have hle : p.counts ⟨i, hik⟩ ≤ ∑ j : Fin (k + 3), p.counts j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          rw [p.sum_counts] at hle; omega
        obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := exists_decodeProfileCounts_eq (k + 3) (G.n + 1)
          (Nat.succ_pos G.n) (profileCountsList p) (length_profileCountsList p) hlt_all
        have hℓ_eq : ℓ_fin G = ℓ_m ⟨G, p⟩ := hℓ_m_n (defProf G) ⟨G, p⟩ rfl
        have hsub : acceptCount (fun q => !V_fin q) G (ℓ_fin G) ≤
            acceptCount (fun q => !V_m q) ⟨G, p⟩ (ℓ_m ⟨G, p⟩) := by
          rw [hℓ_eq, acceptCount, acceptCount]
          refine Finset.card_le_card fun w hw => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hw ⊢
          cases hVm : V_m (⟨G, p⟩, List.ofFn w)
          · rfl
          · exfalso
            have htrue : V_fin (G, List.ofFn w) = true := by
              dsimp only [V_fin]
              rw [(hiter_inv G (List.ofFn w) (numIters (G, List.ofFn w))).2.2.2]
              refine ⟨idx₀, hidx₀_lt, ?_⟩
              rw [hidx₀_eq, mkProfileOrDefault_eq_of_profile p]
              exact hVm
            rw [htrue] at hw; exact absurd hw (by decide)
        have hcast : (acceptCount (fun q => !V_fin q) G (ℓ_fin G) : ℝ) ≤
            (acceptCount (fun q => !V_m q) ⟨G, p⟩ (ℓ_m ⟨G, p⟩) : ℝ) := by exact_mod_cast hsub
        simpa only [ErrorModel.oneSidedRP, hℓ_eq] using hcast.trans (hcomp_m ⟨G, p⟩ hprof)
      · have hG' : G ∉ AdjGraph.KColoringAdj (k + 3) := hG
        rw [AdjGraph.mem_KColoringAdj_iff] at hG'
        have h0 : acceptCount V_fin G (ℓ_fin G) = 0 := by
          rw [acceptCount_eq_zero_iff]
          intro w
          cases hV : V_fin (G, List.ofFn w)
          · rfl
          · exfalso
            dsimp only [V_fin] at hV
            obtain ⟨i, _, hvi⟩ :=
              (hiter_inv G (List.ofFn w) (numIters (G, List.ofFn w))).2.2.2.mp hV
            have hcol := hsound_m _ _ hvi
            rw [mkProfileOrDefault_G] at hcol
            exact hG' hcol
        rw [h0]; simp [ErrorModel.oneSidedRP]
    exact ⟨ε, hε0, hε1, h34.amplify_oneSidedRP
      (fun G => pow_nonneg (by linarith only [hε1]) _) (by norm_num) (by norm_num)⟩

/-- **`Theorem thm:fin` (`main.tex:101-103`) on `Cslib.Complexity.KColoring k`**: for every
`k : ℕ`, there exists an exponential rate `δ ∈ [0, 1)` such that the upstream graph `k`-coloring
language `KColoring k` (encoded via `encGraph`, parameterized by the number of distinct vertices
`G.vertices.toFinset.card`) is solved with one-sided `RP` error `1 / 3` (accepting yes-instances
with probability at least `2 / 3` and rejecting all no-instances) in time
`2 ^ (δ * n) · poly(L)`. -/
theorem theorem_fin (k : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      SolvesWithErrorInExpTime (PromiseProblem.ofSet (KColoring k)) encGraph
        (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
        (fun G => G.vertices.toFinset.card) δ := by
  obtain ⟨ε, hε0, hε1, hadj⟩ := theorem_fin_adj k
  set δ := Real.logb 2 (2 - ε)
  have hδ0 : 0 ≤ δ := Real.logb_nonneg (by norm_num) (by linarith only [hε1])
  have hδ1 : δ < 1 := by
    calc δ < Real.logb 2 2 :=
          Real.logb_lt_logb (by norm_num) (by linarith only [hε1]) (by linarith only [hε0])
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have hexp_adj : SolvesWithErrorInExpTime (PromiseProblem.ofSet (AdjGraph.KColoringAdj k))
      AdjGraph.encAdjGraph (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
      (fun G => G.n) δ := by
    refine ⟨0, hadj.mono 1 (fun G => ?_) (fun _ => by positivity)⟩
    have heq : (2 - ε) ^ G.n = (2 : ℝ) ^ (δ * (G.n : ℝ)) := by
      dsimp only [δ]
      conv_lhs =>
        rw [← Real.rpow_logb (b := 2) (x := 2 - ε) (by norm_num) (by norm_num)
          (by linarith only [hε1])]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    simp only [pow_zero, mul_one, Nat.cast_one, one_mul, heq]
    linarith
  have hred := hexp_adj.of_promiseReduction (X := PromiseProblem.ofSet (KColoring k))
    (r := AdjGraph.ofCslibGraph) (μA := fun G => G.vertices.toFinset.card) (c := 1)
    computableInPolyTime_ofCslibGraph
    (fun G hG => AdjGraph.mem_KColoringAdj_iff.mpr (AdjGraph.mem_KColoring_iff_ofCslibGraph.mp hG))
    (fun G hG hmem => hG (AdjGraph.mem_KColoring_iff_ofCslibGraph.mpr
      (AdjGraph.mem_KColoringAdj_iff.mp hmem)))
    (fun G => by rw [AdjGraph.ofCslibGraph_n, Graph.length_distinctVertices]; omega)
    hδ0
  exact ⟨δ, hδ0, hδ1, by simpa only [Nat.cast_one, one_mul] using hred⟩

/-- **Explicit halting fair-coin `MultiTapePTM` form of `Theorem thm:fin` (`main.tex:101-103`)**:
for every `k : ℕ`, there exist `ε ∈ (0, 1)` and a closed fair-coin multi-tape probabilistic Turing
machine halting within clock `O((2 - ε) ^ G.n)` that accepts every `k`-colorable adjacency graph
with probability at least `2 / 3` and accepts every non-`k`-colorable graph with probability `0`. -/
theorem theorem_fin_ptm (k : ℕ) :
    ∃ (ε : ℝ) (c : ℕ) (clock : AdjGraph → ℕ) (m : ℕ) (State : Type) (_ : Finite State)
      (machine : MultiTapePTM m Bool State),
      0 < ε ∧ ε < 1 ∧
      (∀ G, (clock G : ℝ) ≤ c * (2 - ε) ^ G.n + c) ∧
      (∀ G, ∀ final ∈ (ProbComp.eval
          (machine.runClosedConfigFrom (clock G)
            (machine.initialConfig (AdjGraph.encAdjGraph G)))).support,
          final.tapes.state = none) ∧
      (∀ G ∈ AdjGraph.KColoringAdj k,
        (2 / 3 : ℝ) ≤
          ((ProbComp.eval (machine.runClosed (clock G) (AdjGraph.encAdjGraph G))) [true]).toReal) ∧
      (∀ G, G ∉ AdjGraph.KColoringAdj k →
        ((ProbComp.eval (machine.runClosed (clock G) (AdjGraph.encAdjGraph G))) [true]).toReal =
          0) := by
  obtain ⟨ε, hε0, hε1, hsol⟩ := theorem_fin_adj k
  obtain ⟨c, clock, m, State, hFin, P, hclk, hhalt, hyes, hno⟩ :=
    exists_ptm_of_solvesWithErrorInTimeO (fun G => pow_nonneg (by linarith only [hε1]) _) hsol
  refine ⟨ε, c, clock, m, State, hFin, P, hε0, hε1, hclk, hhalt, fun G hG => ?_, fun G hG => ?_⟩
  · have h := (hyes G hG).1
    simp only [ErrorModel.oneSidedRP] at h
    linarith only [h]
  · have h := hno G hG
    simp only [ErrorModel.oneSidedRP] at h
    exact le_antisymm h ENNReal.toReal_nonneg

end Papers.arxiv_2607_27159
