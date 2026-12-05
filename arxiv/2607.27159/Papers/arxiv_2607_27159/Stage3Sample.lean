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

public import Papers.arxiv_2607_27159.DegenWalk

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling and Combinatorial Analysis for Stage 3 of `alg:coloring` (`main.tex:409-513`)

This module implements and analyzes the sampling and averaging primitives for Stage 3 of
`Algorithm alg:coloring` (`main.tex:409-513`):

1. `stage3SampleS`: draws `m_S` vertices with replacement from `Fin n` using `n + 10` coin bits
   per draw.
2. `stage3VertsForPalette`: computes `V_R` (the vertices seeing exactly the colors of `R` in `S`).
3. `stage3SampleA`: partial Fisher–Yates sampling without replacement of `a_fixed` distinct
   vertices `A ⊆ V_R` using `2 * n + 10` coin bits per draw.
4. `exists_heavy_heavyClass` and `stage3_good_S_prob` (`main.tex:478-492`): shows that when
   fewer than `n / 100` vertices have degree `≤ d` and fewer than `(15 / 16) * n` vertices are
   mostly-light, at least half of all `w_S` seeds yield a heavy palette `R` with
   `|V_R| > 2 ^ (-2k - 6) * n` and `p(R) > 1 / 2 - η`.
5. `stage3_averaging_target` (`main.tex:496-511`): applies `lemma_averaging` (`Defs.lean`) to
   `D = Rᶜ` and the color distribution `u_R` on `V_R`.
6. `stage3_good_A_prob` (`main.tex:500-505`): proves the per-repetition success probability
   `≥ 2 ^ (-ζ_q * a_fixed)` of partial Fisher–Yates via `card_mod_hit_real_ge` and
   `acceptCount_chain_ge`.

## Main definitions

* `Papers.arxiv_2607_27159.stage3SampleS`,
  `Papers.arxiv_2607_27159.stage3VertsForPalette`,
  `Papers.arxiv_2607_27159.stage3SampleAList`,
  `Papers.arxiv_2607_27159.stage3SampleA`.

## Main results

* `Papers.arxiv_2607_27159.computableInPolyTime_stage3SampleS`,
  `Papers.arxiv_2607_27159.computableInPolyTime_stage3VertsForPalette`,
  `Papers.arxiv_2607_27159.computableInPolyTime_stage3SampleA`: polynomial-time certificates.
* `Papers.arxiv_2607_27159.exists_heavy_heavyClass`,
  `Papers.arxiv_2607_27159.stage3_good_S_prob`,
  `Papers.arxiv_2607_27159.stage3_averaging_target`,
  `Papers.arxiv_2607_27159.stage3_good_A_prob`: Stage 3 correctness and probability bounds.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-! ### With-replacement sampling `stage3SampleS` -/

/-- Sample `m_S` vertices with replacement from `[0, n)` using `n + 10` coin bits per draw. -/
def stage3SampleS (n m_S : ℕ) (w_S : List Bool) : List ℕ :=
  (List.range m_S).map fun j =>
    if n = 0 then 0
    else min n (bitsToNat ((w_S.drop (j * (n + 10))).take (n + 10)) % n)

/-- Equation lemma for `stage3SampleS`. -/
theorem stage3SampleS_eq (n m_S : ℕ) (w_S : List Bool) :
    stage3SampleS n m_S w_S =
      (List.range m_S).map fun j =>
        if n = 0 then 0
        else min n (bitsToNat ((w_S.drop (j * (n + 10))).take (n + 10)) % n) := by
  unfold stage3SampleS; rfl

/-- Length of `stage3SampleS n m_S w_S` is `m_S`. -/
theorem length_stage3SampleS (n m_S : ℕ) (w_S : List Bool) :
    (stage3SampleS n m_S w_S).length = m_S := by
  simp [stage3SampleS]

/-- Entry characterization of `stage3SampleS` when `1 ≤ n` and `j < m_S`. -/
theorem getD_stage3SampleS {n m_S : ℕ} (hn : 1 ≤ n) (w_S : List Bool) {j : ℕ} (hj : j < m_S)
    (d : ℕ) :
    (stage3SampleS n m_S w_S).getD j d =
      bitsToNat ((w_S.drop (j * (n + 10))).take (n + 10)) % n := by
  have hne : n ≠ 0 := by omega
  have hj' : j < (stage3SampleS n m_S w_S).length := by rw [length_stage3SampleS]; exact hj
  rw [List.getD_eq_getElem _ _ hj']
  simp only [stage3SampleS, List.getElem_map, List.getElem_range, hne, ↓reduceIte]
  exact Nat.min_eq_right (Nat.mod_lt _ hn).le

/-- Every sampled vertex of `stage3SampleS` lies below `n` when `1 ≤ n`. -/
theorem mem_stage3SampleS_lt {n m_S : ℕ} (hn : 1 ≤ n) (w_S : List Bool) {v : ℕ}
    (hv : v ∈ stage3SampleS n m_S w_S) : v < n := by
  rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
  have hne : n ≠ 0 := by omega
  have hjm : j < m_S := by rwa [length_stage3SampleS] at hj
  have hget := getD_stage3SampleS hn w_S hjm 0
  rw [List.getD_eq_getElem _ _ hj] at hget
  rw [hget]
  exact Nat.mod_lt _ hn

/-- `stage3SampleS` is polynomial-time computable. -/
theorem computableInPolyTime_stage3SampleS :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => stage3SampleS p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) encIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2) encIn encBits := snd _ _
  let encQ := encPair encIn encUnary
  have hqn := hn.comp (fst encIn encUnary)
  have hqw := hw.comp (fst encIn encUnary)
  have hqj : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.2) encQ encUnary :=
    snd _ _
  have hqb := unary_add' hqn (const 10)
  have hqblk := bitsTakeWithInput (bitsDropWithInput hqw (unary_mul' hqj hqb)) hqb
  have hqmod := binary_mod' (computableInPolyTime_bitsToNat.comp hqblk) (unary_to_binary.comp hqn)
  have hqval := binary_min_unary' hqn hqmod
  have hq0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ => decide (q.1.1.1 = 0))
      encQ encBool :=
    (unary_beq hqn (const 0)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
        if q.1.1.1 = 0 then 0
        else min q.1.1.1
          (bitsToNat ((q.1.2.drop (q.2 * (q.1.1.1 + 10))).take (q.1.1.1 + 10)) % q.1.1.1))
      encQ encUnary :=
    (hq0.ite' (const 0) hqval).of_enc_eq fun q => congrArg encUnary (by
      dsimp only [Function.comp_apply]
      by_cases h : q.1.1.1 = 0 <;> simp [h])
  exact (mapWithInput (unary_range' hm) hbody).of_enc_eq fun _ => rfl

/-! ### Palette neighborhood partition `V_R` (`stage3VertsForPalette`) -/

/-- Vertices `v < G.n` seeing exactly the colors of `R_bits` among the colored sample `(S, col_S)`
(`main.tex:415-416`). -/
def stage3VertsForPalette (k : ℕ) (G : AdjGraph) (S col_S : List ℕ) (R_bits : List Bool) :
    List ℕ :=
  (List.range G.n).filter fun v =>
    (List.range k).all fun c =>
      let sees := (List.range S.length).any fun j =>
        adjBit G v (S.getD j G.n) && decide (col_S.getD j k = c)
      sees == R_bits.getD c false

/-- Equation lemma for `stage3VertsForPalette`. -/
theorem stage3VertsForPalette_eq (k : ℕ) (G : AdjGraph) (S col_S : List ℕ) (R_bits : List Bool) :
    stage3VertsForPalette k G S col_S R_bits =
      (List.range G.n).filter fun v =>
        (List.range k).all fun c =>
          let sees := (List.range S.length).any fun j =>
            adjBit G v (S.getD j G.n) && decide (col_S.getD j k = c)
          sees == R_bits.getD c false := by
  unfold stage3VertsForPalette; rfl

/-- `stage3VertsForPalette` has no duplicate vertices. -/
theorem nodup_stage3VertsForPalette (k : ℕ) (G : AdjGraph) (S col_S : List ℕ) (R_bits : List Bool) :
    (stage3VertsForPalette k G S col_S R_bits).Nodup :=
  List.nodup_range.filter _

/-- Exact membership characterization of `stage3VertsForPalette` on `paletteBits k R`. -/
theorem mem_stage3VertsForPalette_iff {k : ℕ} (G : AdjGraph) (S col_S : List ℕ)
    (R : Finset (Fin k)) (v : ℕ) :
    v ∈ stage3VertsForPalette k G S col_S (paletteBits k R) ↔
      v < G.n ∧ ∀ c : Fin k,
        (∃ j < S.length, adjBit G v (S.getD j G.n) = true ∧ col_S.getD j k = c.val) ↔ c ∈ R := by
  rw [stage3VertsForPalette_eq, List.mem_filter, List.mem_range]
  refine and_congr_right fun _ => ?_
  rw [List.all_eq_true]
  constructor
  · intro hall c
    have hc := hall c.val (List.mem_range.mpr c.isLt)
    rw [getD_paletteBits R c, beq_iff_eq] at hc
    constructor
    · rintro ⟨j, hj, hadj, hcol⟩
      have hany : ((List.range S.length).any fun j =>
          adjBit G v (S.getD j G.n) && decide (col_S.getD j k = c.val)) = true :=
        List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, by rw [hadj, hcol]; simp⟩
      rw [hany] at hc
      exact decide_eq_true_eq.mp hc.symm
    · intro hcR
      have ht : decide (c ∈ R) = true := decide_eq_true hcR
      rw [ht] at hc
      obtain ⟨j, hj, hboth⟩ := List.any_eq_true.mp hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
      exact ⟨j, List.mem_range.mp hj, hboth.1, hboth.2⟩
  · intro hiff c hc
    have hck : c < k := List.mem_range.mp hc
    rw [getD_paletteBits R ⟨c, hck⟩, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hboth⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
      exact (hiff ⟨c, hck⟩).mp ⟨j, List.mem_range.mp hj, hboth.1, hboth.2⟩
    · intro hcR
      obtain ⟨j, hj, hadj, hcol⟩ := (hiff ⟨c, hck⟩).mpr hcR
      exact ⟨j, List.mem_range.mpr hj, by rw [hadj, hcol]; simp⟩

/-- When `col_S` restricts a proper coloring `col` to `S`, every vertex `v ∈ V_R` has color
in `Rᶜ` (`main.tex:496`). -/
theorem stage3VertsForPalette_color_compl {k : ℕ} {G : AdjGraph}
    (col : G.toSimpleGraph.Coloring (Fin k)) {S : List ℕ} (hS : ∀ u ∈ S, u < G.n)
    {R : Finset (Fin k)} {v : ℕ}
    (hv : v ∈ stage3VertsForPalette k G S
      (S.map fun u => if h : u < G.n then (col ⟨u, h⟩).val else k) (paletteBits k R)) :
    ∃ hvn : v < G.n, col ⟨v, hvn⟩ ∈ Rᶜ := by
  obtain ⟨hvn, hiff⟩ := (mem_stage3VertsForPalette_iff G S _ R v).mp hv
  refine ⟨hvn, Finset.mem_compl.mpr fun hmem => ?_⟩
  obtain ⟨j, hj, hadj, hcol⟩ := (hiff (col ⟨v, hvn⟩)).mpr hmem
  have hu_lt : S.getD j G.n < G.n := by
    rw [List.getD_eq_getElem _ _ hj]; exact hS _ (List.getElem_mem hj)
  have hcol_j : ((S.map fun u => if h : u < G.n then (col ⟨u, h⟩).val else k).getD j k) =
      (col ⟨S.getD j G.n, hu_lt⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
    have hget : S[j] = S.getD j G.n := (List.getD_eq_getElem _ _ hj).symm
    simp only [hget, hu_lt, ↓reduceDIte]
  rw [hcol_j] at hcol
  have hadj_g : G.toSimpleGraph.Adj ⟨v, hvn⟩ ⟨S.getD j G.n, hu_lt⟩ := by
    obtain ⟨_, _, hg⟩ := (adjBit_eq_true_iff G v (S.getD j G.n)).mp hadj
    exact hg
  exact col.valid hadj_g (Fin.ext hcol.symm)

/-- `stage3VertsForPalette k` is polynomial-time computable. -/
theorem computableInPolyTime_stage3VertsForPalette (k : ℕ) :
    ComputableInPolyTime
      (fun p : (AdjGraph × (List ℕ × List ℕ)) × List Bool =>
        stage3VertsForPalette k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair AdjGraph.encAdjGraph (encPair (encList encUnary) (encList encUnary)))
        encBits)
      (encList encUnary) := by
  let encIn := encPair
    (encPair AdjGraph.encAdjGraph (encPair (encList encUnary) (encList encUnary))) encBits
  have hG : ComputableInPolyTime (fun p : (AdjGraph × (List ℕ × List ℕ)) × List Bool => p.1.1)
      encIn AdjGraph.encAdjGraph := (fst _ _).comp (fst _ _)
  have hS : ComputableInPolyTime (fun p : (AdjGraph × (List ℕ × List ℕ)) × List Bool => p.1.2.1)
      encIn (encList encUnary) := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hC : ComputableInPolyTime (fun p : (AdjGraph × (List ℕ × List ℕ)) × List Bool => p.1.2.2)
      encIn (encList encUnary) := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hR : ComputableInPolyTime (fun p : (AdjGraph × (List ℕ × List ℕ)) × List Bool => p.2)
      encIn encBits := snd _ _
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  let encV := encPair encIn encUnary
  let encVC := encPair encV encUnary
  let encVCJ := encPair encVC encUnary
  have hvp : ComputableInPolyTime _ encV encIn := fst _ _
  have hvv : ComputableInPolyTime (fun q : ((AdjGraph × (List ℕ × List ℕ)) × List Bool) × ℕ => q.2)
      encV encUnary := snd _ _
  have hvc_v : ComputableInPolyTime _ encVC encV := fst _ _
  have hvc_c : ComputableInPolyTime _ encVC encUnary := snd _ _
  have hvc_p := hvp.comp hvc_v
  have hvc_G := hG.comp hvc_p
  have hvc_n := hn.comp hvc_p
  have hvc_S := hS.comp hvc_p
  have hvc_C := hC.comp hvc_p
  have hvc_R := hR.comp hvc_p
  have hvc_Slen := (ComputableInPolyTime.length (enc := encUnary)).comp hvc_S
  have hj_vc : ComputableInPolyTime _ encVCJ encVC := fst _ _
  have hj_j : ComputableInPolyTime _ encVCJ encUnary := snd _ _
  have hj_G := hvc_G.comp hj_vc
  have hj_v := (hvv.comp hvc_v).comp hj_vc
  have hj_c := hvc_c.comp hj_vc
  have hj_S_j := listGetDWithInput (hvc_S.comp hj_vc) hj_j 0
  have hj_S_jn : ComputableInPolyTime
      (fun q : ((((AdjGraph × (List ℕ × List ℕ)) × List Bool) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.1.2.1.getD q.2 q.1.1.1.1.1.n) encVCJ encUnary :=
    ((unary_lt' hj_j (hvc_Slen.comp hj_vc)).ite' hj_S_j (hvc_n.comp hj_vc)).of_enc_eq fun q => by
      congr 1; dsimp only [Function.comp_apply]
      by_cases h : q.2 < q.1.1.1.1.2.1.length
      · simp [h]
      · simp [h]
  have hj_C_j := listGetDWithInput (hvc_C.comp hj_vc) hj_j k
  have hj_adj := computableInPolyTime_adjBit.comp (hj_G.prod (hj_v.prod hj_S_jn))
  have hj_col : ComputableInPolyTime
      (fun q : ((((AdjGraph × (List ℕ × List ℕ)) × List Bool) × ℕ) × ℕ) × ℕ =>
        decide (q.1.1.1.1.2.2.getD q.2 k = q.1.2)) encVCJ encBool :=
    (unary_beq hj_C_j hj_c).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  let testJ : ((((AdjGraph × (List ℕ × List ℕ)) × List Bool) × ℕ) × ℕ) → ℕ → Bool :=
    fun p j => adjBit p.1.1.1.1 p.1.2 (p.1.1.1.2.1.getD j p.1.1.1.1.n) &&
      decide (p.1.1.1.2.2.getD j k = p.2)
  have hj_both : ComputableInPolyTime
      (fun q : ((((AdjGraph × (List ℕ × List ℕ)) × List Bool) × ℕ) × ℕ) × ℕ => testJ q.1 q.2)
      encVCJ encBool :=
    (bool_and' hj_adj hj_col).of_enc_eq fun _ => rfl
  have hsees := anyWithInput (test := testJ) (unary_range' hvc_Slen) hj_both
  have hRbit := bitsGetDWithInput hvc_R hvc_c false
  let testC : (((AdjGraph × (List ℕ × List ℕ)) × List Bool) × ℕ) → ℕ → Bool :=
    fun p c => ((List.range p.1.1.2.1.length).any (testJ (p, c))) == p.1.2.getD c false
  have hceq : ComputableInPolyTime
      (fun q : (((AdjGraph × (List ℕ × List ℕ)) × List Bool) × ℕ) × ℕ => testC q.1 q.2)
      encVC encBool :=
    (hsees.ite' hRbit (bool_not.comp hRbit)).of_enc_eq fun ⟨p, c⟩ => congrArg encBool (by
      have hbool : ∀ a b : Bool, (a == b) = if a = true then b else !b := by decide
      exact hbool _ _)
  have hpred := allWithInput (test := testC) (const (List.range k)) hceq
  exact (filterWithInput (unary_range' hn) hpred).of_enc_eq fun _ => rfl

/-! ### Partial Fisher–Yates sampling without replacement (`stage3SampleA`) -/

/-- One step of partial Fisher–Yates sampling without replacement using `2 * n + 10` coin bits. -/
def stage3SampleAStep (n : ℕ) (u : List Bool) (st : List ℕ × List ℕ) (step_i : ℕ) :
    List ℕ × List ℕ :=
  let b_A := 2 * n + 10
  let blk := (u.drop (step_i * b_A)).take b_A
  let rem := st.1
  let chosen := st.2
  if rem.length = 0 then (rem, chosen)
  else
    let idx := min rem.length (bitsToNat blk % rem.length)
    let v := rem.getD idx 0
    (rem.take idx ++ rem.drop (idx + 1), v :: chosen)

/-- List of `a_fixed` distinct vertices sampled without replacement from `V_R`. -/
def stage3SampleAList (n a_fixed : ℕ) (V_R : List ℕ) (u : List Bool) : List ℕ :=
  ((List.range a_fixed).foldl (stage3SampleAStep n u) (V_R, [])).2

/-- Length-`n` vertex bitmask for `stage3SampleAList n a_fixed V_R u`. -/
def stage3SampleA (n a_fixed : ℕ) (V_R : List ℕ) (u : List Bool) : List Bool :=
  let chosen := stage3SampleAList n a_fixed V_R u
  (List.range n).map fun v => chosen.any fun z => z == v

/-- Equation lemma for `stage3SampleA`. -/
theorem stage3SampleA_eq (n a_fixed : ℕ) (V_R : List ℕ) (u : List Bool) :
    stage3SampleA n a_fixed V_R u =
      (List.range n).map fun v => (stage3SampleAList n a_fixed V_R u).any fun z => z == v := by
  unfold stage3SampleA; rfl

/-- Length of `stage3SampleA` is always `n`. -/
theorem length_stage3SampleA (n a_fixed : ℕ) (V_R : List ℕ) (u : List Bool) :
    (stage3SampleA n a_fixed V_R u).length = n := by
  simp [stage3SampleA]

/-- Structural invariant of one Fisher–Yates removal step `rem.take idx ++ rem.drop (idx + 1)`. -/
private theorem eraseIdx_nodup_spec {rem : List ℕ} {idx : ℕ} (hnd : rem.Nodup)
    (hidx : idx < rem.length) :
    let v := rem.getD idx 0
    let rem' := rem.take idx ++ rem.drop (idx + 1)
    rem'.Nodup ∧
    rem'.length + 1 = rem.length ∧
    v ∈ rem ∧
    v ∉ rem' ∧
    (∀ x, x ∈ rem' ↔ x ∈ rem ∧ x ≠ v) := by
  intro v rem'
  have hsplit : rem = rem.take idx ++ [rem[idx]] ++ rem.drop (idx + 1) := by
    have h1 := List.take_append_drop idx rem
    have h2 : rem.drop idx = rem[idx] :: rem.drop (idx + 1) := List.drop_eq_getElem_cons hidx
    rw [h2] at h1
    rw [List.append_assoc, List.singleton_append]
    exact h1.symm
  have hv_eq : v = rem[idx] := List.getD_eq_getElem rem 0 hidx
  have hnd_split : (rem.take idx ++ [rem[idx]] ++ rem.drop (idx + 1)).Nodup := hsplit ▸ hnd
  rw [List.append_assoc, List.nodup_append] at hnd_split
  obtain ⟨hnd_take, hnd_tail, hdisj_left⟩ := hnd_split
  rw [List.singleton_append, List.nodup_cons] at hnd_tail
  obtain ⟨hnot_drop, hnd_drop⟩ := hnd_tail
  have hnd_rem' : rem'.Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd_take, hnd_drop, fun a ha b hb => hdisj_left a ha b (List.mem_cons_of_mem _ hb)⟩
  have hlen : rem'.length + 1 = rem.length := by
    dsimp only [rem']; rw [List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hidx.le]
    omega
  have hv_mem : v ∈ rem := hv_eq ▸ List.getElem_mem hidx
  have hv_not : v ∉ rem' := by
    dsimp only [rem']; rw [List.mem_append, not_or, hv_eq]
    exact ⟨fun ha => hdisj_left _ ha _ (List.mem_cons_self ..) rfl, hnot_drop⟩
  have hmem_iff : ∀ x, x ∈ rem' ↔ x ∈ rem ∧ x ≠ v := by
    intro x
    have hx_split : x ∈ rem ↔ x ∈ rem.take idx ∨ x = v ∨ x ∈ rem.drop (idx + 1) := by
      conv_lhs => rw [hsplit]
      simp only [List.mem_append, List.mem_singleton, hv_eq, or_assoc]
    dsimp only [rem']
    rw [List.mem_append, hx_split]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inl h, fun hxv => hv_not (List.mem_append_left _ (hxv ▸ h))⟩
      · exact ⟨Or.inr (Or.inr h), fun hxv => hv_not (List.mem_append_right _ (hxv ▸ h))⟩
    · rintro ⟨(h | rfl | h), hne⟩
      · exact Or.inl h
      · exact absurd rfl hne
      · exact Or.inr h
  exact ⟨hnd_rem', hlen, hv_mem, hv_not, hmem_iff⟩

/-- `bitWeight` of `stage3SampleA` equals `chosen.length` when `chosen.Nodup` and every element
lies below `n`. -/
theorem bitWeight_mask_of_nodup {n : ℕ} {chosen : List ℕ} (hnd : chosen.Nodup)
    (hlt : ∀ v ∈ chosen, v < n) :
    bitWeight ((List.range n).map fun v => chosen.any fun z => z == v) = chosen.length ∧
    ∀ v : Fin n, v ∈ setOfBits n ((List.range n).map fun v => chosen.any fun z => z == v) ↔
      v.val ∈ chosen := by
  set mask := (List.range n).map fun v => chosen.any fun z => z == v
  have hmem : ∀ v : Fin n, v ∈ setOfBits n mask ↔ v.val ∈ chosen := by
    intro v
    rw [mem_setOfBits_iff]
    dsimp only [mask]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range,
      List.any_eq_true]
    constructor
    · rintro ⟨z, hz, hzv⟩; exact (beq_iff_eq.mp hzv) ▸ hz
    · intro hv; exact ⟨v.val, hv, beq_self_eq_true _⟩
  have hbw : bitWeight mask = chosen.length := by
    rw [bitWeight_eq_card_setOfBits (n := n) (by simp [mask]), ← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun (v : Fin n) _ => v.val) ?_ ?_ ?_
    · intro v hv; exact List.mem_toFinset.mpr ((hmem v).mp hv)
    · intro _ _ _ _ h; exact Fin.ext h
    · intro x hx
      have hxc : x ∈ chosen := List.mem_toFinset.mp hx
      exact ⟨⟨x, hlt x hxc⟩, (hmem ⟨x, hlt x hxc⟩).mpr hxc, rfl⟩
  exact ⟨hbw, hmem⟩

/-- `stage3SampleA` is polynomial-time computable. -/
theorem computableInPolyTime_stage3SampleA :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List Bool => stage3SampleA p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encBits) encBits := by
  let encIn := encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encBits
  let encPar := encPair encUnary encBits
  let encSt := encPair (encList encUnary) (encList encUnary)
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List Bool => p.1.1.1)
      encIn encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List Bool => p.1.1.2)
      encIn encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hVR : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List Bool => p.1.2)
      encIn (encList encUnary) := (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List Bool => p.2)
      encIn encBits := snd _ _
  have hpar := hn.prod hu
  let encQ := encPair (encPair encPar encSt) encUnary
  have hqp : ComputableInPolyTime _ encQ encPar := (fst _ _).comp (fst _ _)
  have hqs : ComputableInPolyTime _ encQ encSt := (snd _ _).comp (fst _ _)
  have hqi : ComputableInPolyTime _ encQ encUnary := snd _ _
  have hqn := (fst _ _).comp hqp
  have hqu := (snd _ _).comp hqp
  have hqrem := (fst _ _).comp hqs
  have hqch := (snd _ _).comp hqs
  have hqb := unary_add' (unary_mul' (const 2) hqn) (const 10)
  have hqblk := bitsTakeWithInput (bitsDropWithInput hqu (unary_mul' hqi hqb)) hqb
  have hqlen := (ComputableInPolyTime.length (enc := encUnary)).comp hqrem
  have hq0 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List ℕ × List ℕ)) × ℕ => decide (q.1.2.1.length = 0))
      encQ encBool :=
    (unary_beq hqlen (const 0)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hqidx := binary_min_unary' hqlen
    (binary_mod' (computableInPolyTime_bitsToNat.comp hqblk) (unary_to_binary.comp hqlen))
  have hqv := listGetDWithInput hqrem hqidx 0
  have hqrem' := (listAppend encUnary).comp
    ((listTakeWithInput hqrem hqidx).prod
      (listDropWithInput hqrem (unary_add' hqidx (const 1))))
  have hqch' := (cons encUnary).comp (hqv.prod hqch)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List ℕ × List ℕ)) × ℕ =>
        stage3SampleAStep q.1.1.1 q.1.1.2 q.1.2 q.2) encQ encSt :=
    (hq0.ite' hqs (hqrem'.prod hqch')).of_enc_eq fun q => by
      dsimp only [stage3SampleAStep, Function.comp_apply]
      by_cases h : q.1.2.1.length = 0 <;> simp [h]
  -- Total encoded size of `(rem, chosen)` never exceeds `3 * (encList encUnary V_R).length + 4`.
  have hfold_enc : ∀ (par : ℕ × List Bool) (l : List ℕ) (st : List ℕ × List ℕ),
      (encList encUnary (l.foldl (stage3SampleAStep par.1 par.2) st).1).length +
        (encList encUnary (l.foldl (stage3SampleAStep par.1 par.2) st).2).length ≤
        (encList encUnary st.1).length + (encList encUnary st.2).length := by
    intro par l; induction l with
    | nil => intro st; exact le_rfl
    | cons a l ih =>
      intro st; rw [List.foldl_cons]
      refine (ih _).trans ?_
      dsimp only [stage3SampleAStep]
      split_ifs with h0
      · exact le_rfl
      · set idx := min st.1.length
          (bitsToNat ((par.2.drop (a * (2 * par.1 + 10))).take (2 * par.1 + 10)) % st.1.length)
        have hidx : idx < st.1.length := by
          dsimp only [idx]
          have hpos : 0 < st.1.length := Nat.pos_of_ne_zero h0
          rw [Nat.min_eq_right (Nat.mod_lt _ hpos).le]; exact Nat.mod_lt _ hpos
        have hsplit : st.1 = st.1.take idx ++ [st.1[idx]] ++ st.1.drop (idx + 1) := by
          have h1 := List.take_append_drop idx st.1
          have h2 : st.1.drop idx = st.1[idx] :: st.1.drop (idx + 1) :=
            List.drop_eq_getElem_cons hidx
          rw [h2] at h1; rw [List.append_assoc, List.singleton_append]; exact h1.symm
        have henc_app : ∀ xs ys : List ℕ,
            (encList encUnary (xs ++ ys)).length =
              (encList encUnary xs).length + (encList encUnary ys).length := fun xs ys => by
          induction xs with
          | nil => rw [List.nil_append, encList_nil, List.length_nil, zero_add]
          | cons z zs ih =>
              rw [List.cons_append, encList_cons, encList_cons, List.length_append,
                List.length_append, ih, Nat.add_assoc]
        have hget : st.1.getD idx 0 = st.1[idx] := List.getD_eq_getElem _ _ hidx
        rw [hget, encList_cons, List.length_append, henc_app]
        have htot : (encList encUnary st.1).length =
            (encList encUnary (st.1.take idx)).length +
              (frame (encUnary st.1[idx])).length +
              (encList encUnary (st.1.drop (idx + 1))).length := by
          conv_lhs => rw [hsplit]
          rw [henc_app, henc_app, encList_cons, encList_nil, List.append_nil]
        omega
  have hfold := foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encPar)
    (encB := encSt) (step := fun par => stage3SampleAStep par.1 par.2)
    hpar (unary_range' ha) (hVR.prod (const [])) hstep
    (B := fun p => 2 * (encList encUnary p.1.2).length + 4)
    (PolyBounded.of_forall_le 4 1 fun p => by
      have h1 : (encList encUnary p.1.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      simp only [pow_one]; omega)
    (fun p i _ => by
      have h := hfold_enc (p.1.1.1, p.2) ((List.range p.1.1.2).take i) (p.1.2, [])
      dsimp only at h
      rw [encList_nil, List.length_nil, add_zero] at h
      dsimp only [encSt]; rw [length_encPair]
      omega)
  have hchosen : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List Bool => stage3SampleAList p.1.1.1 p.1.1.2 p.1.2 p.2)
      encIn (encList encUnary) := ((snd _ _).comp hfold).of_enc_eq fun _ => rfl
  let encM := encPair encIn encUnary
  have hm_ch := hchosen.comp (fst encIn encUnary)
  have hm_v : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × List Bool) × ℕ => q.2)
      encM encUnary := snd _ _
  have hbit : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List Bool) × ℕ =>
        (stage3SampleAList q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2).any fun z => z == q.2)
      encM encBool :=
    anyWithInput hm_ch (unary_beq (snd encM encUnary) (hm_v.comp (fst encM encUnary)))
  exact (mapToBitsWithInput (unary_range' hn) hbit).of_enc_eq fun _ => rfl

/-! ### Existence of a heavy palette `R_0` and `stage3_good_S_prob` (`main.tex:478-492`) -/

/-- Deterministic averaging step (`main.tex:478-480`): if fewer than `n / 100` vertices have
degree `≤ d` and fewer than `(15 / 16) * n` vertices are mostly-light (`d, c = k * T, η`), then
some palette `R_0` with `¬ p.IsEtaGood η R_0` has `|U_{R_0}| > 2 ^ (-k - 5) * n`. -/
theorem exists_heavy_heavyClass {k d T : ℕ} {η : ℝ}
    {x : ProfileInput k} (hn : 1 ≤ x.G.n)
    (hnot_low : ¬ IsAlphaDeltaBounded x.G.toSimpleGraph ((1 : ℝ) / 100) d)
    {col : x.G.toSimpleGraph.Coloring (Fin k)}
    (hnot_ml : ¬ ((15 : ℝ) / 16 * (x.G.n : ℝ) ≤
      ((mostlyLightFinset x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d (k * T) η).card : ℝ))) :
    ∃ R₀ : Finset (Fin k),
      ¬ x.p.IsEtaGood η R₀ ∧
      (x.G.n : ℝ) < (2 : ℝ) ^ (k + 5) * ((heavyClass x.G.toSimpleGraph col T R₀).card : ℝ) := by
  classical
  let G := x.G.toSimpleGraph
  let p' : Profile k (Fintype.card (Fin x.G.n)) := by simpa [Fintype.card_fin] using x.p
  set Low := Finset.univ.filter fun v : Fin x.G.n => G.degree v ≤ d
  set ML := mostlyLightFinset G p' col d (k * T) η
  set BadPal := Finset.univ.filter fun R : Finset (Fin k) => ¬ x.p.IsEtaGood η R
  set Heavy := Finset.univ.filter fun v : Fin x.G.n => heavyPalette G col T v ∈ BadPal
  have hlow_lt : (Low.card : ℝ) < (1 : ℝ) / 100 * (x.G.n : ℝ) := by
    rw [isAlphaDeltaBounded_iff, Fintype.card_fin, not_le] at hnot_low
    exact hnot_low
  have hml_lt : (ML.card : ℝ) < (15 : ℝ) / 16 * (x.G.n : ℝ) := not_le.mp hnot_ml
  have hp'_good : ∀ R : Finset (Fin k), x.p.IsEtaGood η R → p'.IsEtaGood η R := by
    intro R hR
    have hcard : Fintype.card (Fin x.G.n) = x.G.n := Fintype.card_fin x.G.n
    have hp_eq : ∀ (m : ℕ) (hm : m = x.G.n) (q : Profile k m),
        HEq q x.p → (q.IsEtaGood η R ↔ x.p.IsEtaGood η R) := by
      rintro _ rfl q hq; rw [eq_of_heq hq]
    refine (hp_eq _ hcard p' ?_).mpr hR
    dsimp only [p']; simp
  -- Every vertex not in `Low` and not in `ML` lies in `Heavy`.
  have hcov : ∀ v : Fin x.G.n, v ∈ Low ∨ v ∈ ML ∨ v ∈ Heavy := by
    intro v
    by_cases hL : v ∈ Low
    · exact Or.inl hL
    · right
      have hdeg_ge : d ≤ G.degree v := by
        simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hL; omega
      set R := heavyPalette G col T v
      by_cases hgood : x.p.IsEtaGood η R
      · left
        refine mem_mostlyLightFinset_iff.mpr ⟨hdeg_ge, R, hp'_good R hgood, ?_⟩
        have hvR : v ∈ heavyClass G col T R := mem_heavyClass_iff.mpr rfl
        exact card_exceptional_neighbors_lt col hvR
      · right
        simp only [Heavy, BadPal, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgood
  have hcard_cov : x.G.n ≤ Low.card + ML.card + Heavy.card := by
    calc x.G.n = (Finset.univ : Finset (Fin x.G.n)).card := by simp
      _ ≤ (Low ∪ (ML ∪ Heavy)).card := Finset.card_le_card fun v _ => by
          rcases hcov v with h | h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
      _ ≤ Low.card + (ML ∪ Heavy).card := Finset.card_union_le _ _
      _ ≤ Low.card + (ML.card + Heavy.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = Low.card + ML.card + Heavy.card := by omega
  have hHeavy_gt : (x.G.n : ℝ) / 32 < (Heavy.card : ℝ) := by
    have hcov_r : (x.G.n : ℝ) ≤ (Low.card : ℝ) + (ML.card : ℝ) + (Heavy.card : ℝ) := by
      exact_mod_cast hcard_cov
    have hn_pos : (0 : ℝ) < (x.G.n : ℝ) := by exact_mod_cast hn
    linarith
  -- Partition `Heavy` by `heavyPalette G col T` over `BadPal`.
  have hpart : Heavy.card = ∑ R ∈ BadPal, (heavyClass G col T R).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := heavyPalette G col T) (t := BadPal) (s := Heavy)
      (fun v hv => (Finset.mem_filter.mp hv).2)]
    refine Finset.sum_congr rfl fun R hR => ?_
    congr 1; ext v
    simp only [Heavy, mem_heavyClass_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hR, h⟩⟩
  have hBad_ne : BadPal.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hpart
    rw [hpart, Nat.cast_zero] at hHeavy_gt
    have hn_pos : (0 : ℝ) < (x.G.n : ℝ) := by exact_mod_cast hn
    linarith
  have hBad_card : (BadPal.card : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : BadPal.card ≤ Fintype.card (Finset (Fin k)) := Finset.card_le_univ _
    rw [Fintype.card_finset, Fintype.card_fin] at h1
    exact_mod_cast h1
  -- Pigeonhole: some `R₀ ∈ BadPal` achieves at least the average `Heavy.card / BadPal.card`.
  obtain ⟨R₀, hR₀_mem, hR₀_ge⟩ := Finset.exists_le_of_sum_le hBad_ne
    (show ∑ _R ∈ BadPal, ((Heavy.card : ℝ) / (BadPal.card : ℝ)) ≤
        ∑ R ∈ BadPal, ((heavyClass G col T R).card : ℝ) by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _
        (by exact_mod_cast (Finset.card_pos.mpr hBad_ne).ne')]
      exact_mod_cast hpart.le)
  refine ⟨R₀, (Finset.mem_filter.mp hR₀_mem).2, ?_⟩
  have hBad_pos : (0 : ℝ) < (BadPal.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBad_ne
  have h1 : (Heavy.card : ℝ) ≤ (BadPal.card : ℝ) * ((heavyClass G col T R₀).card : ℝ) := by
    have := (div_le_iff₀ hBad_pos).mp hR₀_ge
    linarith
  have h2 : (Heavy.card : ℝ) ≤ (2 : ℝ) ^ k * ((heavyClass G col T R₀).card : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_right hBad_card (Nat.cast_nonneg _))
  have hpow : (2 : ℝ) ^ (k + 5) = 32 * (2 : ℝ) ^ k := by rw [pow_add]; ring
  have h3 : (x.G.n : ℝ) / 32 < (2 : ℝ) ^ k * ((heavyClass G col T R₀).card : ℝ) :=
    lt_of_lt_of_le hHeavy_gt h2
  rw [hpow, mul_assoc]; linarith

/-- **Stage 3 sampling-`S` probability bound (`main.tex:482-492`)**: given `R₀` with
`¬ p.IsEtaGood η R₀` and `n < 2 ^ (k + 5) * |U_{R₀}|`, sampling `m_S = ⌈2 (k + 4) n / T⌉`
vertices with replacement yields, for at least half of all `m_S * (n + 10)`-bit seeds `u`, some
palette `R ⊇ R₀` with `¬ p.IsEtaGood η R` and `n < 2 ^ (2 * k + 6) * |V_R|`. -/
theorem stage3_good_S_prob {k T : ℕ} {η : ℝ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    {x : ProfileInput k} (hn : 1 ≤ x.G.n)
    {col : x.G.toSimpleGraph.Coloring (Fin k)}
    {R₀ : Finset (Fin k)} (hR₀_bad : ¬ x.p.IsEtaGood η R₀)
    (hUR₀ : (x.G.n : ℝ) < (2 : ℝ) ^ (k + 5) * ((heavyClass x.G.toSimpleGraph col T R₀).card : ℝ)) :
    let m_S := (2 * (k + 4) * x.G.n + T - 1) / T
    let b_S := x.G.n + 10
    (1 / 2 : ℝ) * (2 : ℝ) ^ (m_S * b_S) ≤
      ((@Finset.filter (Fin (m_S * b_S) → Bool) (fun u =>
        let S := stage3SampleS x.G.n m_S (List.ofFn u)
        let col_S := S.map fun v => if h : v < x.G.n then (col ⟨v, h⟩).val else k
        ∃ R : Finset (Fin k), R₀ ⊆ R ∧ ¬ x.p.IsEtaGood η R ∧
          x.G.n < 2 ^ (2 * k + 6) *
            (stage3VertsForPalette k x.G S col_S (paletteBits k R)).length)
        (Classical.decPred _) Finset.univ).card : ℝ) := by
  intro m_S b_S
  classical
  let G := x.G.toSimpleGraph
  let UR := heavyClass G col T R₀
  have hUR_pos : 0 < UR.card := by
    by_contra h0
    have hz : UR.card = 0 := by omega
    have hUR₀' : (x.G.n : ℝ) < (2 : ℝ) ^ (k + 5) * (UR.card : ℝ) := hUR₀
    rw [hz, Nat.cast_zero, mul_zero] at hUR₀'
    have : (0 : ℝ) < (x.G.n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (x.G.n : ℝ) := by exact_mod_cast hn
  -- Step 1: For every `v ∈ UR` and `c ∈ R₀`, at most `(1 / (4 * k)) * 2 ^ (m_S * b_S)` miss `c`.
  let seesColor (u : Fin (m_S * b_S) → Bool) (v : Fin x.G.n) (c : Fin k) : Prop :=
    ∃ j < m_S,
      let S := stage3SampleS x.G.n m_S (List.ofFn u)
      adjBit x.G v.val (S.getD j x.G.n) = true ∧
      ∃ h : S.getD j x.G.n < x.G.n, col ⟨S.getD j x.G.n, h⟩ = c
  have hmiss_one : ∀ v ∈ UR, ∀ c ∈ R₀,
      ((Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ¬ seesColor u v c).card : ℝ) ≤
        (1 / (4 * (k : ℝ))) * (2 : ℝ) ^ (m_S * b_S) := by
    intro v hv c hc
    have hvc : T ≤ ((G.neighborFinset v).filter fun w => col w = c).card := by
      have hv' : heavyPalette G col T v = R₀ := mem_heavyClass_iff.mp hv
      rw [← hv'] at hc
      exact (mem_heavyPalette_iff.mp hc)
    set Hit : Finset (Fin x.G.n) := (G.neighborFinset v).filter fun w => col w = c
    have hT_le_n : T ≤ x.G.n := hvc.trans ((Finset.card_le_univ Hit).trans_eq (Fintype.card_fin _))
    -- Single-draw hit bound via `card_mod_hit_real_ge`.
    let P1 : List Bool → Bool := fun blk =>
      decide (⟨bitsToNat blk % x.G.n, Nat.mod_lt _ hn⟩ ∈ Hit)
    let V1 : Unit × List Bool → Bool := fun p =>
      decide (∃ j < m_S, P1 ((p.2.drop (j * b_S)).take b_S) = true)
    have hfail := acceptCount_repeat_blocks_fail_le P1 () b_S m_S V1 (fun w _ hf j hj => by
      by_contra hne
      have ht : P1 ((w.drop (j * b_S)).take b_S) = true := Bool.eq_true_of_not_eq_false hne
      have hVt : V1 ((), w) = true := decide_eq_true ⟨j, hj, ht⟩
      rw [hf] at hVt; exact Bool.false_ne_true hVt)
    have hsub_miss : (Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ¬ seesColor u v c).card ≤
        acceptCount (fun p => !V1 p) () (m_S * b_S) := by
      dsimp only [acceptCount]
      refine Finset.card_le_card fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨j, hj, hP1⟩
      apply hu
      simp only [P1, decide_eq_true_eq, Hit, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset] at hP1
      refine ⟨j, hj, ?_, ?_⟩
      · rw [getD_stage3SampleS hn _ hj, adjBit_eq_true_iff]
        exact ⟨v.isLt, Nat.mod_lt _ hn, hP1.1⟩
      · refine ⟨by rw [getD_stage3SampleS hn _ hj]; exact Nat.mod_lt _ hn, ?_⟩
        convert hP1.2 using 2
        exact Fin.ext (getD_stage3SampleS hn _ hj x.G.n)
    -- Bound single-draw bad count `≤ (1 - T / (2 * n)) * 2 ^ b_S`.
    set Bad1 := Finset.univ.filter fun blk : Fin b_S → Bool => P1 (List.ofFn blk) = false
    set Good1 := Finset.univ.filter fun blk : Fin b_S → Bool => P1 (List.ofFn blk) = true
    have hGood1_ge : ((Hit.card : ℝ) / (x.G.n : ℝ) - (Hit.card : ℝ) / (2 : ℝ) ^ b_S) *
        (2 : ℝ) ^ b_S ≤ (Good1.card : ℝ) := by
      have hcm := card_mod_hit_real_ge (b := b_S) hn Hit
      refine hcm.trans ?_
      exact_mod_cast Finset.card_le_card fun blk hblk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good1, P1,
          decide_eq_true_eq] at hblk ⊢
        exact hblk
    have h2n_le : (2 * (x.G.n : ℝ)) ≤ (2 : ℝ) ^ b_S := by
      have hnat : 2 * x.G.n ≤ 2 ^ b_S := by
        calc 2 * x.G.n ≤ 2 * 2 ^ x.G.n := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
          _ = 2 ^ (x.G.n + 1) := by rw [pow_succ']
          _ ≤ 2 ^ b_S := Nat.pow_le_pow_right (by omega) (by dsimp only [b_S]; omega)
      exact_mod_cast hnat
    have hrate1 : (T : ℝ) / (2 * (x.G.n : ℝ)) ≤
        (Hit.card : ℝ) / (x.G.n : ℝ) - (Hit.card : ℝ) / (2 : ℝ) ^ b_S := by
      have h1 : (Hit.card : ℝ) / (2 : ℝ) ^ b_S ≤ (Hit.card : ℝ) / (2 * (x.G.n : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2n_le
      have h2 : (Hit.card : ℝ) / (x.G.n : ℝ) - (Hit.card : ℝ) / (2 * (x.G.n : ℝ)) =
          (Hit.card : ℝ) / (2 * (x.G.n : ℝ)) := by field_simp [hn_pos.ne']; ring
      have h3 : (T : ℝ) / (2 * (x.G.n : ℝ)) ≤ (Hit.card : ℝ) / (2 * (x.G.n : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hvc) (by positivity)
      linarith
    have hpart1 : Bad1.card + Good1.card = 2 ^ b_S := by
      have h1 : Bad1 = Finset.univ.filter fun blk : Fin b_S → Bool =>
          ¬ (P1 (List.ofFn blk) = true) :=
        Finset.filter_congr fun blk _ => by cases P1 (List.ofFn blk) <;> simp
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin b_S → Bool))) (p := fun blk => P1 (List.ofFn blk) = true)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h2
      rw [h1, add_comm]; exact h2
    have hBad1_le : (Bad1.card : ℝ) ≤ (1 - (T : ℝ) / (2 * (x.G.n : ℝ))) * (2 : ℝ) ^ b_S := by
      have hsum : (Bad1.card : ℝ) + (Good1.card : ℝ) = (2 : ℝ) ^ b_S := by exact_mod_cast hpart1
      have hmul := mul_le_mul_of_nonneg_right hrate1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b_S)
      linarith
    have h1sub_nn : 0 ≤ 1 - (T : ℝ) / (2 * (x.G.n : ℝ)) := by
      have h1 : (T : ℝ) ≤ 2 * (x.G.n : ℝ) := by
        have : (T : ℝ) ≤ (x.G.n : ℝ) := by exact_mod_cast hT_le_n
        linarith
      rw [sub_nonneg, div_le_one (by positivity)]; exact h1
    have hprod_mS : ((k + 4 : ℕ) : ℝ) ≤ (m_S : ℝ) * ((T : ℝ) / (2 * (x.G.n : ℝ))) := by
      have hmul_ge : 2 * (k + 4) * x.G.n ≤ T * m_S := by
        have hdm := Nat.div_add_mod (2 * (k + 4) * x.G.n + T - 1) T
        have hlt := Nat.mod_lt (2 * (k + 4) * x.G.n + T - 1) hT
        dsimp only [m_S] at hdm ⊢; omega
      have hcast : 2 * ((k + 4 : ℕ) : ℝ) * (x.G.n : ℝ) ≤ (T : ℝ) * (m_S : ℝ) := by
        exact_mod_cast hmul_ge
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    have hexp_lt : Real.exp (-((k + 4 : ℕ) : ℝ)) ≤ 1 / (4 * (k : ℝ)) := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      have h2k : 4 * k ≤ 2 ^ (k + 4) := by
        have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        have h2 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
        omega
      have h2e : (2 : ℝ) ^ (k + 4) ≤ Real.exp ((k + 4 : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ (k + 4) ≤ (Real.exp 1) ^ (k + 4) :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) (k + 4)
          _ = Real.exp ((k + 4 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have h2k_r : 4 * (k : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by exact_mod_cast h2k
      linarith
    have hmiss_r :
        ((Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ¬ seesColor u v c).card : ℝ) ≤
          (Bad1.card : ℝ) ^ m_S := by exact_mod_cast hsub_miss.trans hfail
    calc ((Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ¬ seesColor u v c).card : ℝ)
        ≤ (Bad1.card : ℝ) ^ m_S := hmiss_r
      _ ≤ ((1 - (T : ℝ) / (2 * (x.G.n : ℝ))) * (2 : ℝ) ^ b_S) ^ m_S :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hBad1_le m_S
      _ = (1 - (T : ℝ) / (2 * (x.G.n : ℝ))) ^ m_S * (2 : ℝ) ^ (m_S * b_S) := by
            rw [mul_pow, ← pow_mul, mul_comm b_S m_S]
      _ ≤ (Real.exp (-((T : ℝ) / (2 * (x.G.n : ℝ))))) ^ m_S * (2 : ℝ) ^ (m_S * b_S) := by
            have hexp1 : 1 - (T : ℝ) / (2 * (x.G.n : ℝ)) ≤
                Real.exp (-((T : ℝ) / (2 * (x.G.n : ℝ)))) := by
              linarith [Real.add_one_le_exp (-((T : ℝ) / (2 * (x.G.n : ℝ))))]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1sub_nn hexp1 m_S) (by positivity)
      _ = Real.exp (-((m_S : ℝ) * ((T : ℝ) / (2 * (x.G.n : ℝ))))) * (2 : ℝ) ^ (m_S * b_S) := by
            rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ Real.exp (-((k + 4 : ℕ) : ℝ)) * (2 : ℝ) ^ (m_S * b_S) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ ≤ (1 / (4 * (k : ℝ))) * (2 : ℝ) ^ (m_S * b_S) :=
            mul_le_mul_of_nonneg_right hexp_lt (by positivity)
  -- Step 2: Union bound over `c ∈ R₀` → each `v ∈ UR` sees all of `R₀` for `≥ 3 / 4` of seeds.
  have hsees_all : ∀ v ∈ UR,
      (3 / 4 : ℝ) * (2 : ℝ) ^ (m_S * b_S) ≤
        ((Finset.univ.filter fun u : Fin (m_S * b_S) → Bool =>
          ∀ c ∈ R₀, seesColor u v c).card : ℝ) := by
    intro v hv
    set BadV := Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ∃ c ∈ R₀, ¬ seesColor u v c
    set GoodV := Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ∀ c ∈ R₀, seesColor u v c
    have hbad_sub : BadV ⊆ R₀.biUnion fun c =>
        Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ¬ seesColor u v c := by
      intro u hu
      obtain ⟨c, hc, hns⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hns⟩⟩
    have hbad_le : (BadV.card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (m_S * b_S) := by
      have h1 : (BadV.card : ℝ) ≤ ∑ c ∈ R₀,
          ((Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ¬ seesColor u v c).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
      have h2 : ∑ c ∈ R₀,
          ((Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => ¬ seesColor u v c).card : ℝ) ≤
          ∑ _c ∈ R₀, ((1 / (4 * (k : ℝ))) * (2 : ℝ) ^ (m_S * b_S)) :=
        Finset.sum_le_sum fun c hc => hmiss_one v hv c hc
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have hR_le : (R₀.card : ℝ) ≤ (k : ℝ) := by
        have := Finset.card_le_univ R₀; rw [Fintype.card_fin] at this; exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h3 : (R₀.card : ℝ) * ((1 / (4 * (k : ℝ))) * (2 : ℝ) ^ (m_S * b_S)) ≤
          (k : ℝ) * ((1 / (4 * (k : ℝ))) * (2 : ℝ) ^ (m_S * b_S)) :=
        mul_le_mul_of_nonneg_right hR_le (by positivity)
      have h4 : (k : ℝ) * ((1 / (4 * (k : ℝ))) * (2 : ℝ) ^ (m_S * b_S)) =
          (1 / 4 : ℝ) * (2 : ℝ) ^ (m_S * b_S) := by field_simp [hk_pos.ne']
      linarith
    have hpart : GoodV.card + BadV.card = 2 ^ (m_S * b_S) := by
      have h1 : BadV = Finset.univ.filter fun u : Fin (m_S * b_S) → Bool =>
          ¬ (∀ c ∈ R₀, seesColor u v c) := by
        ext u; simp [BadV]
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (m_S * b_S) → Bool)))
        (p := fun u => ∀ c ∈ R₀, seesColor u v c)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h2
      rw [h1]; exact h2
    have hsum_r : (GoodV.card : ℝ) + (BadV.card : ℝ) = (2 : ℝ) ^ (m_S * b_S) := by
      exact_mod_cast hpart
    linarith
  -- Step 3: Double counting + reverse Markov → ≥ 1 / 2 of seeds satisfy `2 * |goodVerts u| ≥ |UR|`.
  let goodVerts (u : Fin (m_S * b_S) → Bool) : Finset (Fin x.G.n) :=
    UR.filter fun v => ∀ c ∈ R₀, seesColor u v c
  have hdouble : (3 / 4 : ℝ) * (UR.card : ℝ) * (2 : ℝ) ^ (m_S * b_S) ≤
      ∑ u : Fin (m_S * b_S) → Bool, ((goodVerts u).card : ℝ) := by
    have hsum_v : (3 / 4 : ℝ) * (UR.card : ℝ) * (2 : ℝ) ^ (m_S * b_S) ≤
        ∑ v ∈ UR, ((Finset.univ.filter fun u : Fin (m_S * b_S) → Bool =>
          ∀ c ∈ R₀, seesColor u v c).card : ℝ) := by
      calc _ = ∑ _v ∈ UR, ((3 / 4 : ℝ) * (2 : ℝ) ^ (m_S * b_S)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hsees_all
    have hswap : (∑ v ∈ UR, (Finset.univ.filter fun u : Fin (m_S * b_S) → Bool =>
          ∀ c ∈ R₀, seesColor u v c).card) =
        ∑ u : Fin (m_S * b_S) → Bool, (goodVerts u).card := by
      simp_rw [goodVerts, Finset.card_filter]
      exact Finset.sum_comm
    exact hsum_v.trans_eq (by exact_mod_cast hswap)
  set GoodU := Finset.univ.filter fun u : Fin (m_S * b_S) → Bool => UR.card ≤ 2 * (goodVerts u).card
  have hGoodU_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (m_S * b_S) ≤ (GoodU.card : ℝ) := by
    set BadU := Finset.univ.filter fun u : Fin (m_S * b_S) → Bool =>
      ¬ (UR.card ≤ 2 * (goodVerts u).card)
    have hsplit : ∑ u : Fin (m_S * b_S) → Bool, ((goodVerts u).card : ℝ) =
        (∑ u ∈ GoodU, ((goodVerts u).card : ℝ)) + ∑ u ∈ BadU, ((goodVerts u).card : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have h1 : ∑ u ∈ GoodU, ((goodVerts u).card : ℝ) ≤ (GoodU.card : ℝ) * (UR.card : ℝ) := by
      calc _ ≤ ∑ _u ∈ GoodU, (UR.card : ℝ) :=
            Finset.sum_le_sum fun u _ => by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (GoodU.card : ℝ) * (UR.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ u ∈ BadU, ((goodVerts u).card : ℝ) ≤
        (BadU.card : ℝ) * ((UR.card : ℝ) / 2) := by
      calc _ ≤ ∑ _u ∈ BadU, ((UR.card : ℝ) / 2) := Finset.sum_le_sum fun u hu => by
            have hlt : 2 * (goodVerts u).card < UR.card :=
              Nat.lt_of_not_ge (Finset.mem_filter.mp hu).2
            have hlt_r : 2 * ((goodVerts u).card : ℝ) < (UR.card : ℝ) := by exact_mod_cast hlt
            linarith
        _ = (BadU.card : ℝ) * ((UR.card : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_sum : (GoodU.card : ℝ) + (BadU.card : ℝ) = (2 : ℝ) ^ (m_S * b_S) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (m_S * b_S) → Bool)))
        (p := fun u => UR.card ≤ 2 * (goodVerts u).card)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
      exact_mod_cast h
    have hUR_rpos : (0 : ℝ) < (UR.card : ℝ) := by exact_mod_cast hUR_pos
    nlinarith
  -- Step 4: Every `u ∈ GoodU` admits a palette `R ⊇ R₀` with `¬ IsEtaGood η R` and large `V_R`.
  refine hGoodU_ge.trans ?_
  exact_mod_cast Finset.card_le_card fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodU] at hu ⊢
    set S := stage3SampleS x.G.n m_S (List.ofFn u)
    set col_S := S.map fun v => if h : v < x.G.n then (col ⟨v, h⟩).val else k
    let seen (v : Fin x.G.n) : Finset (Fin k) :=
      Finset.univ.filter fun c : Fin k => seesColor u v c
    have hpart_gv : (goodVerts u).card =
        ∑ R : Finset (Fin k), ((goodVerts u).filter fun v => seen v = R).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hne_all : (Finset.univ : Finset (Finset (Fin k))).Nonempty := ⟨∅, Finset.mem_univ _⟩
    obtain ⟨R, _, hR_ge⟩ := Finset.exists_le_of_sum_le hne_all
      (show ∑ _R : Finset (Fin k), (((goodVerts u).card : ℝ) / (2 : ℝ) ^ k) ≤
          ∑ R : Finset (Fin k), (((goodVerts u).filter fun v => seen v = R).card : ℝ) by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
        exact_mod_cast hpart_gv.le)
    have hR_big_r : (x.G.n : ℝ) <
        (2 : ℝ) ^ (2 * k + 6) * (((goodVerts u).filter fun v => seen v = R).card : ℝ) := by
      have h1 : ((goodVerts u).card : ℝ) ≤
          (2 : ℝ) ^ k * (((goodVerts u).filter fun v => seen v = R).card : ℝ) := by
        have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hR_ge
        linarith
      have h2 : (UR.card : ℝ) ≤ 2 * ((goodVerts u).card : ℝ) := by exact_mod_cast hu
      have hUR₀' : (x.G.n : ℝ) < (2 : ℝ) ^ (k + 5) * (UR.card : ℝ) := hUR₀
      have hpow : (2 : ℝ) ^ (2 * k + 6) = (2 : ℝ) ^ (k + 5) * (2 * (2 : ℝ) ^ k) := by
        rw [show 2 * k + 6 = (k + 5) + (1 + k) by omega, pow_add, pow_add]; ring
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 5) := by positivity
      rw [hpow]; nlinarith
    have hR_big_nat :
        x.G.n < 2 ^ (2 * k + 6) * ((goodVerts u).filter fun v => seen v = R).card := by
      exact_mod_cast hR_big_r
    have hR_ne : ((goodVerts u).filter fun v => seen v = R).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, Finset.card_empty, mul_zero] at hR_big_nat; omega
    obtain ⟨v₀, hv₀⟩ := hR_ne
    have hR₀_sub : R₀ ⊆ R := by
      obtain ⟨hv₀_gv, hv₀_R⟩ := Finset.mem_filter.mp hv₀
      rw [← hv₀_R]
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hv₀_gv).2 c hc⟩
    have hR_bad : ¬ x.p.IsEtaGood η R := by
      intro hgood; apply hR₀_bad
      rw [Profile.isEtaGood_iff, Profile.paletteMass_eq_div] at hgood ⊢
      have hcnt : x.p.paletteCount R₀ ≤ x.p.paletteCount R := by
        rw [Profile.paletteCount_eq, Profile.paletteCount_eq]
        exact Finset.sum_le_sum_of_subset hR₀_sub
      have hdiv : (x.p.paletteCount R₀ : ℝ) / (x.G.n : ℝ) ≤
          (x.p.paletteCount R : ℝ) / (x.G.n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (Nat.cast_nonneg _)
      linarith
    -- Every `v ∈ (goodVerts u).filter (seen v = R)` lies in `stage3VertsForPalette`.
    have hS_len : S.length = m_S := length_stage3SampleS _ _ _
    have hVR_ge : ((goodVerts u).filter fun v => seen v = R).card ≤
        (stage3VertsForPalette k x.G S col_S (paletteBits k R)).length := by
      rw [← List.toFinset_card_of_nodup
        (nodup_stage3VertsForPalette k x.G S col_S (paletteBits k R))]
      refine Finset.card_le_card_of_injOn (fun v : Fin x.G.n => v.val) ?_
        (fun _ _ _ _ h => Fin.ext h)
      intro v hv
      have hseen : seen v = R := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_coe, List.mem_toFinset, mem_stage3VertsForPalette_iff]
      refine ⟨v.isLt, fun c => ?_⟩
      rw [← hseen]
      simp only [seen, Finset.mem_filter, Finset.mem_univ, true_and, seesColor]
      constructor
      · rintro ⟨j, hj, hadj, hcol⟩
        have hjm : j < m_S := hS_len ▸ hj
        have hs_lt : S.getD j x.G.n < x.G.n := by
          dsimp only [S]
          rw [getD_stage3SampleS hn _ hjm]; exact Nat.mod_lt _ hn
        have hcj : col_S.getD j k = (col ⟨S.getD j x.G.n, hs_lt⟩).val := by
          dsimp only [col_S]
          rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
          have hget : S[j]'hj = S.getD j x.G.n := (List.getD_eq_getElem _ _ hj).symm
          simp only [hget, hs_lt, ↓reduceDIte]
        rw [hcj] at hcol
        exact ⟨j, hjm, hadj, hs_lt, Fin.ext hcol⟩
      · rintro ⟨j, hjm, hadj, hs_lt, hcol⟩
        have hj : j < S.length := hS_len.symm ▸ hjm
        have hcj : col_S.getD j k = (col ⟨S.getD j x.G.n, hs_lt⟩).val := by
          dsimp only [col_S]
          rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
          have hget : S[j]'hj = S.getD j x.G.n := (List.getD_eq_getElem _ _ hj).symm
          have hs_lt' : S.getD j x.G.n < x.G.n := hs_lt
          rw [hget]; simp only [hs_lt', ↓reduceDIte]
        exact ⟨j, hj, hadj, by rw [hcj, hcol]⟩
    refine ⟨R, hR₀_sub, hR_bad, ?_⟩
    exact hR_big_nat.trans_le (Nat.mul_le_mul_left _ hVR_ge)

/-! ### Averaging target selection and partial Fisher–Yates probability (`main.tex:496-511`) -/

/-- Applying `lemma_averaging` (`Defs.lean`) to `D = Rᶜ` and the color distribution `u_R` on
`V_R` (`main.tex:496-511`). -/
theorem stage3_averaging_target {k : ℕ} (hk : 3 ≤ k) {η : ℝ}
    (hη : η ≤ 1 / (6 * ((k : ℝ) - 1)))
    {x : ProfileInput k} (hn : 1 ≤ x.G.n)
    {col : x.G.toSimpleGraph.Coloring (Fin k)} (hcol_p : ColoringHasProfile col x.p)
    {R : Finset (Fin k)} (hR_bad : ¬ x.p.IsEtaGood η R)
    {V_R : List ℕ} (hVR_ne : 0 < V_R.length)
    (hVR_in : ∀ v ∈ V_R, ∃ h : v < x.G.n, col ⟨v, h⟩ ∈ Rᶜ) :
    (∃ i j : Fin k,
      (1 / 2 + 1 / (6 * (k : ℝ))) * (V_R.length : ℝ) <
        ((V_R.filter fun v =>
          if h : v < x.G.n then decide (col ⟨v, h⟩ = i ∨ col ⟨v, h⟩ = j) else false).length :
          ℝ)) ∨
    (∃ i : Fin k, x.p.IsEtaGood η (Rᶜ.erase i) ∧
      (1 / 2 + 1 / (6 * (k : ℝ))) * (V_R.length : ℝ) <
        ((V_R.filter fun v =>
          if h : v < x.G.n then decide (col ⟨v, h⟩ ∈ Rᶜ.erase i) else false).length : ℝ)) := by
  set D := Rᶜ
  have hD_ne : D.Nonempty := by
    have hv0 : V_R[0] ∈ V_R := List.getElem_mem hVR_ne
    obtain ⟨h0, hc0⟩ := hVR_in _ hv0
    exact ⟨col ⟨V_R[0], h0⟩, hc0⟩
  let u : Fin k → ℝ := fun c =>
    ((V_R.filter fun v => if h : v < x.G.n then decide (col ⟨v, h⟩ = c) else false).length : ℝ) /
      (V_R.length : ℝ)
  have hp_sum : ∑ i : Fin k, x.p.mass i = 1 := by
    rw [← Profile.paletteMass_eq]; exact x.p.paletteMass_univ hn
  have hpD_lt : ∑ i ∈ D, x.p.mass i < 1 / 2 + η := by
    have hcomp := x.p.paletteMass_compl hn R
    rw [Profile.isEtaGood_iff, not_le] at hR_bad
    rw [← Profile.paletteMass_eq]
    linarith
  have hpD_pos : 0 < ∑ i ∈ D, x.p.mass i := by
    have hv0 : V_R[0] ∈ V_R := List.getElem_mem hVR_ne
    obtain ⟨h0, hc0⟩ := hVR_in _ hv0
    set c0 := col ⟨V_R[0], h0⟩
    have hc0_pos : 0 < x.p.counts c0 := by
      have hcnt := (coloringHasProfile_iff.mp hcol_p) c0
      rw [← hcnt]
      exact Finset.card_pos.mpr ⟨⟨V_R[0], h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hmass_pos : 0 < x.p.mass c0 := by
      rw [Profile.mass_eq]; exact div_pos (by exact_mod_cast hc0_pos) (by exact_mod_cast hn)
    have hle : x.p.mass c0 ≤ ∑ i ∈ D, x.p.mass i :=
      Finset.single_le_sum (fun i _ => by rw [Profile.mass_eq]; positivity) hc0
    linarith
  have hu_nonneg : ∀ i ∈ D, 0 ≤ u i := fun _ _ => by dsimp only [u]; positivity
  -- Helper: filtering a list by disjoint color predicates sums lengths.
  have hsum_filt : ∀ (l : List ℕ) (S : Finset (Fin k)),
      (∑ c ∈ S, (l.filter fun v =>
          if h : v < x.G.n then decide (col ⟨v, h⟩ = c) else false).length) =
        (l.filter fun v => if h : v < x.G.n then decide (col ⟨v, h⟩ ∈ S) else false).length := by
    intro l S
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons]
      by_cases ha : a < x.G.n
      · have h1 : (∑ c ∈ S, (if (if h : a < x.G.n then decide (col ⟨a, h⟩ = c) else false) then
            a :: l.filter (fun v => if h : v < x.G.n then decide (col ⟨v, h⟩ = c) else false)
            else l.filter (fun v =>
              if h : v < x.G.n then decide (col ⟨v, h⟩ = c) else false)).length) =
            (∑ c ∈ S, (l.filter fun v =>
              if h : v < x.G.n then decide (col ⟨v, h⟩ = c) else false).length) +
            (if col ⟨a, ha⟩ ∈ S then 1 else 0) := by
          have hstep : ∀ c ∈ S,
              (if (if h : a < x.G.n then decide (col ⟨a, h⟩ = c) else false) then
                a :: l.filter (fun v => if h : v < x.G.n then decide (col ⟨v, h⟩ = c) else false)
                else l.filter (fun v =>
                  if h : v < x.G.n then decide (col ⟨v, h⟩ = c) else false)).length =
              (l.filter fun v => if h : v < x.G.n then decide (col ⟨v, h⟩ = c) else false).length +
              (if col ⟨a, ha⟩ = c then 1 else 0) := fun c _ => by
            by_cases hca : col ⟨a, ha⟩ = c <;> simp [ha, hca]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq]
        rw [h1, ih]
        by_cases hmem : col ⟨a, ha⟩ ∈ S <;> simp [ha, hmem]
      · simp [ha, ← ih]
  have hu_sum : ∑ i ∈ D, u i = 1 := by
    dsimp only [u]
    rw [← Finset.sum_div]
    have hsum_nat := hsum_filt V_R D
    have hfull : (V_R.filter fun v =>
        if h : v < x.G.n then decide (col ⟨v, h⟩ ∈ D) else false) = V_R :=
      List.filter_eq_self.mpr fun v hv => by
        obtain ⟨h, hc⟩ := hVR_in v hv
        simp [h, hc]
    rw [hfull] at hsum_nat
    have hcast : (∑ i ∈ D,
        ((V_R.filter fun v =>
          if h : v < x.G.n then decide (col ⟨v, h⟩ = i) else false).length : ℝ)) =
        (V_R.length : ℝ) := by exact_mod_cast hsum_nat
    rw [hcast, div_self (by exact_mod_cast hVR_ne.ne')]
  have hVR_pos : (0 : ℝ) < (V_R.length : ℝ) := by exact_mod_cast hVR_ne
  rcases lemma_averaging hk hη hp_sum hD_ne hpD_pos hpD_lt hu_nonneg hu_sum with
    ⟨i, _, j, _, hij⟩ | ⟨i, _, hp_er, hu_er⟩
  · left
    refine ⟨i, j, ?_⟩
    have hsum_eq : ∑ c ∈ ({i, j} : Finset (Fin k)), u c =
        ((V_R.filter fun v =>
          if h : v < x.G.n then decide (col ⟨v, h⟩ = i ∨ col ⟨v, h⟩ = j) else false).length :
          ℝ) / (V_R.length : ℝ) := by
      dsimp only [u]; rw [← Finset.sum_div]
      congr 1
      have h1 := hsum_filt V_R ({i, j} : Finset (Fin k))
      have h2 : (V_R.filter fun v =>
            if h : v < x.G.n then decide (col ⟨v, h⟩ ∈ ({i, j} : Finset _)) else false) =
          V_R.filter fun v =>
            if h : v < x.G.n then decide (col ⟨v, h⟩ = i ∨ col ⟨v, h⟩ = j) else false := by
        congr 1; funext v; split_ifs <;> simp
      rw [h2] at h1; exact_mod_cast h1
    rw [hsum_eq, lt_div_iff₀ hVR_pos] at hij
    exact hij
  · right
    refine ⟨i, ?_, ?_⟩
    · rw [Profile.isEtaGood_iff, Profile.paletteMass_eq]; exact hp_er.le
    · have hsum_eq : ∑ c ∈ D.erase i, u c =
          ((V_R.filter fun v =>
            if h : v < x.G.n then decide (col ⟨v, h⟩ ∈ D.erase i) else false).length : ℝ) /
            (V_R.length : ℝ) := by
        dsimp only [u]; rw [← Finset.sum_div]
        congr 1; exact_mod_cast hsum_filt V_R (D.erase i)
      rw [hsum_eq, lt_div_iff₀ hVR_pos] at hu_er
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have h63 : 1 / (6 * (k : ℝ)) < 1 / (3 * (k : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      nlinarith

/-- **Single-repetition Fisher–Yates success probability (`main.tex:500-505`)**:
drawing `a_fixed` distinct vertices without replacement from `V_R` using `2 * n + 10` coin bits
per draw hits a target subset `Q` of relative size `> 1 / 2 + 1 / (6 * k)` with probability at
least `2 ^ (-ζ_q * a_fixed)` whenever `6 * k * a_fixed ≤ |V_R|` and `n` is large enough for the
modulo rounding gap. -/
theorem stage3_good_A_prob {k n a_fixed : ℕ} (hk : 1 ≤ k) (ha1 : 1 ≤ a_fixed)
    {V_R : List ℕ} (hVR_nd : V_R.Nodup) (hVR_lt : ∀ v ∈ V_R, v < n)
    (ha_le : 6 * k * a_fixed ≤ V_R.length)
    (inQ : ℕ → Bool)
    (hQ_gt : (1 / 2 + 1 / (6 * (k : ℝ))) * (V_R.length : ℝ) <
      ((V_R.filter inQ).length : ℝ))
    {ζ_q : ℚ}
    (hgap : (n : ℝ) / (2 : ℝ) ^ (2 * n + 10) ≤
      1 / (2 - 1 / (3 * (k : ℝ))) - (2 : ℝ) ^ (-(ζ_q : ℝ))) :
    let b_A := 2 * n + 10
    (2 : ℝ) ^ (-(ζ_q : ℝ) * (a_fixed : ℝ)) * (2 : ℝ) ^ (a_fixed * b_A) ≤
      ((Finset.univ.filter fun u : Fin (a_fixed * b_A) → Bool =>
        let A_mask := stage3SampleA n a_fixed V_R (List.ofFn u)
        bitWeight A_mask = a_fixed ∧
        ∀ v : Fin n, v ∈ setOfBits n A_mask → inQ v.val = true).card : ℝ) := by
  intro b_A
  classical
  set m_R := V_R.length
  set q0 := (V_R.filter inQ).length
  have ha_lt_mR : a_fixed < m_R := by
    have h6 : 6 * a_fixed ≤ 6 * k * a_fixed := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmR_le_n : m_R ≤ n := by
    have h1 : V_R.toFinset.card ≤ (Finset.range n).card :=
      Finset.card_le_card fun v hv => Finset.mem_range.mpr (hVR_lt v (List.mem_toFinset.mp hv))
    rw [List.toFinset_card_of_nodup hVR_nd, Finset.card_range] at h1
    exact h1
  let next (st : List ℕ × List ℕ) (blk : List Bool) : List ℕ × List ℕ :=
    if st.1.length = 0 then st
    else
      let idx := min st.1.length (bitsToNat blk % st.1.length)
      (st.1.take idx ++ st.1.drop (idx + 1), st.1.getD idx 0 :: st.2)
  let Good (st : List ℕ × List ℕ) : Prop :=
    st.1.Nodup ∧ st.2.Nodup ∧ (∀ v ∈ st.1, v < n) ∧
    (∀ v ∈ st.2, v < n ∧ inQ v = true) ∧
    (∀ v ∈ st.1, v ∉ st.2) ∧
    st.1.length + st.2.length = m_R ∧
    (st.1.filter inQ).length + st.2.length = q0 ∧
    st.2.length ≤ a_fixed
  -- Algebraic lower bound `(q0 - ℓ) / (m_R - ℓ) ≥ 1 / (2 - 1 / (3 * k))` for all `ℓ < a_fixed`.
  have hratio_ge : ∀ ℓ < a_fixed,
      1 / (2 - 1 / (3 * (k : ℝ))) ≤ ((q0 - ℓ : ℕ) : ℝ) / ((m_R - ℓ : ℕ) : ℝ) := by
    intro ℓ hℓ
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have h2_pos : 0 < 2 - 1 / (3 * (k : ℝ)) := by
      have : 1 / (3 * (k : ℝ)) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hm_sub_pos : (0 : ℝ) < ((m_R - ℓ : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m_R - ℓ by omega)
    have hq_le_m : q0 ≤ m_R := List.length_filter_le inQ V_R
    have hq_ge_a : a_fixed ≤ q0 := by
      have h1 : (a_fixed : ℝ) ≤ (1 / 2 + 1 / (6 * (k : ℝ))) * (m_R : ℝ) := by
        have h6k : (6 * (k : ℝ)) * (a_fixed : ℝ) ≤ (m_R : ℝ) := by exact_mod_cast ha_le
        have h6 : (6 : ℝ) ≤ 6 * (k : ℝ) := by linarith
        have ha_nn : (0 : ℝ) ≤ (a_fixed : ℝ) := Nat.cast_nonneg _
        have h6a : 6 * (a_fixed : ℝ) ≤ (m_R : ℝ) := by nlinarith
        have hpos_term : 0 ≤ 1 / (6 * (k : ℝ)) * (m_R : ℝ) := by positivity
        nlinarith
      have h2 : (a_fixed : ℝ) < (q0 : ℝ) := lt_of_le_of_lt h1 hQ_gt
      exact_mod_cast h2.le
    rw [div_le_div_iff₀ h2_pos hm_sub_pos, one_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    have hℓa : (ℓ : ℝ) ≤ (a_fixed : ℝ) := by exact_mod_cast hℓ.le
    have hqm : (q0 : ℝ) ≤ (m_R : ℝ) := by exact_mod_cast hq_le_m
    have hstep1 : ((q0 : ℝ) - (a_fixed : ℝ)) * ((m_R : ℝ) - (ℓ : ℝ)) ≤
        ((q0 : ℝ) - (ℓ : ℝ)) * ((m_R : ℝ) - (a_fixed : ℝ)) := by nlinarith
    have hma_pos : 0 < (m_R : ℝ) - (a_fixed : ℝ) := by
      have : (a_fixed : ℝ) < (m_R : ℝ) := by exact_mod_cast ha_lt_mR
      linarith
    -- Check `((1/2 + α) * m_R - a_fixed) * (2 - 2α) ≥ m_R - a_fixed` with `α = 1 / (6 * k)`.
    set α : ℝ := 1 / (6 * (k : ℝ))
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hα_le : α ≤ 1 / 6 := by
      dsimp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have ha_αm : (a_fixed : ℝ) ≤ α * (m_R : ℝ) := by
      dsimp only [α]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have : (6 * (k : ℝ)) * (a_fixed : ℝ) ≤ (m_R : ℝ) := by exact_mod_cast ha_le
      linarith
    have h2α : 2 - 1 / (3 * (k : ℝ)) = 2 * (1 - α) := by
      dsimp only [α]; field_simp [hk_pos.ne']; ring
    have hstep2 : (m_R : ℝ) - (a_fixed : ℝ) ≤
        ((q0 : ℝ) - (a_fixed : ℝ)) * (2 - 1 / (3 * (k : ℝ))) := by
      rw [h2α]
      have h1 : (1 / 2 + α) * (m_R : ℝ) < (q0 : ℝ) := hQ_gt
      have h2 : 0 ≤ (1 - 2 * α) * (α * (m_R : ℝ) - (a_fixed : ℝ)) := by nlinarith
      nlinarith
    have hprod := mul_le_mul_of_nonneg_right hstep2 (by linarith : 0 ≤ (m_R : ℝ) - (ℓ : ℝ))
    nlinarith
  -- Step probability for `acceptCount_chain_ge`.
  have hstep_prob : ∀ st, Good st →
      (2 : ℝ) ^ (-(ζ_q : ℝ)) * (2 : ℝ) ^ b_A ≤
        ((Finset.univ.filter fun blk : Fin b_A → Bool =>
          st.2.length < a_fixed → Good (next st (List.ofFn blk))).card : ℝ) := by
    intro st hst
    by_cases hlt : st.2.length < a_fixed
    · obtain ⟨hnd1, hnd2, hlt1, hlt2, hdisj, hlen_sum, hq_sum, _⟩ := hst
      have hrem_pos : 0 < st.1.length := by omega
      have hrem_ne : st.1.length ≠ 0 := by omega
      set G_rem : Finset (Fin st.1.length) :=
        Finset.univ.filter fun j : Fin st.1.length => inQ st.1[j.val] = true
      have hG_card : G_rem.card = (st.1.filter inQ).length := by
        have haux : ∀ (l : List ℕ),
            (Finset.univ.filter fun j : Fin l.length => inQ l[j.val] = true).card =
              (l.filter inQ).length := fun l => by
          induction l with
          | nil => simp
          | cons a l ih =>
            have hsum : (Finset.univ.filter fun j : Fin (a :: l).length =>
                inQ (a :: l)[j.val] = true).card =
                (if inQ a = true then 1 else 0) +
                  (Finset.univ.filter fun j : Fin l.length => inQ l[j.val] = true).card := by
              have h := Fin.card_filter_univ_succ (n := l.length)
                (fun j : Fin (l.length + 1) => inQ (a :: l)[j.val] = true)
              change (Finset.univ.filter fun j : Fin (l.length + 1) =>
                inQ (a :: l)[j.val] = true).card = _
              rw [h]; cases ha : inQ a <;> simp [ha, Nat.add_comm]
            rw [hsum, ih, List.filter_cons]
            cases inQ a <;> simp [Nat.add_comm]
        exact haux st.1
      have hcm := card_mod_hit_real_ge (b := b_A) hrem_pos G_rem
      have hq_eq : G_rem.card = q0 - st.2.length := by omega
      have hm_eq : st.1.length = m_R - st.2.length := by omega
      have hG_le_n : (G_rem.card : ℝ) ≤ (n : ℝ) := by
        have : G_rem.card ≤ n := by
          have := (Finset.card_le_univ G_rem).trans_eq (Fintype.card_fin _)
          omega
        exact_mod_cast this
      have hprob_ge : (2 : ℝ) ^ (-(ζ_q : ℝ)) ≤
          (G_rem.card : ℝ) / (st.1.length : ℝ) - (G_rem.card : ℝ) / (2 : ℝ) ^ b_A := by
        have h1 := hratio_ge st.2.length hlt
        rw [← hq_eq, ← hm_eq] at h1
        have h2 : (G_rem.card : ℝ) / (2 : ℝ) ^ b_A ≤ (n : ℝ) / (2 : ℝ) ^ b_A :=
          div_le_div_of_nonneg_right hG_le_n (by positivity)
        linarith
      refine (mul_le_mul_of_nonneg_right hprob_ge (by positivity)).trans (hcm.trans ?_)
      exact_mod_cast Finset.card_le_card fun blk hblk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hblk ⊢
        intro _
        set idx := bitsToNat (List.ofFn blk) % st.1.length
        have hidx_lt : idx < st.1.length := Nat.mod_lt _ hrem_pos
        have hmin : min st.1.length idx = idx := Nat.min_eq_right hidx_lt.le
        have hnext_eq : next st (List.ofFn blk) =
            (st.1.take idx ++ st.1.drop (idx + 1), st.1.getD idx 0 :: st.2) := by
          dsimp only [next]
          rw [ite_eq_right_iff.mpr fun h => absurd h hrem_ne]
          simp only [idx, hmin]
        rw [hnext_eq]
        obtain ⟨hnd', hlen', hv_mem, hv_not, hmem_iff⟩ := eraseIdx_nodup_spec hnd1 hidx_lt
        have hv_inQ : inQ (st.1.getD idx 0) = true := by
          rw [List.getD_eq_getElem _ _ hidx_lt]
          exact (Finset.mem_filter.mp hblk).2
        have hfilt_eq : ((st.1.take idx ++ st.1.drop (idx + 1)).filter inQ).length + 1 =
            (st.1.filter inQ).length := by
          have hsplit : st.1 = st.1.take idx ++ [st.1[idx]] ++ st.1.drop (idx + 1) := by
            have h1 := List.take_append_drop idx st.1
            have h2 : st.1.drop idx = st.1[idx] :: st.1.drop (idx + 1) :=
              List.drop_eq_getElem_cons hidx_lt
            rw [h2] at h1; rw [List.append_assoc, List.singleton_append]; exact h1.symm
          have hv_at : inQ st.1[idx] = true := (Finset.mem_filter.mp hblk).2
          have hlen_split : (st.1.filter inQ).length =
              ((st.1.take idx).filter inQ).length + 1 +
                ((st.1.drop (idx + 1)).filter inQ).length := by
            conv_lhs => rw [hsplit]
            rw [List.filter_append, List.filter_append, List.filter_cons, hv_at]
            simp; omega
          rw [List.filter_append, List.length_append, hlen_split]; omega
        refine ⟨hnd', List.nodup_cons.mpr ⟨hdisj _ hv_mem, hnd2⟩,
          fun v hv => hlt1 v ((hmem_iff v).mp hv).1,
          fun v hv => by
            rcases List.mem_cons.mp hv with rfl | h
            · exact ⟨hlt1 _ hv_mem, hv_inQ⟩
            · exact hlt2 v h,
          fun v hv hmem2 => by
            rcases List.mem_cons.mp hmem2 with rfl | h
            · exact hv_not hv
            · exact hdisj v ((hmem_iff v).mp hv).1 h,
          by simp only [List.length_cons]; omega,
          by simp only [List.length_cons]; omega,
          by simp only [List.length_cons]; omega⟩
    · -- If `st.2.length = a_fixed`, the implication is vacuously true for ALL `2 ^ b_A` blocks.
      have hall : (Finset.univ.filter fun blk : Fin b_A → Bool =>
          st.2.length < a_fixed → Good (next st (List.ofFn blk))) = Finset.univ :=
        Finset.filter_eq_self.mpr fun _ _ h => absurd h hlt
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      have h2le1 : (2 : ℝ) ^ (-(ζ_q : ℝ)) ≤ 1 := by
        have h1 : (2 : ℝ) ^ (-(ζ_q : ℝ)) ≤ 1 / (2 - 1 / (3 * (k : ℝ))) := by
          have hnn : 0 ≤ (n : ℝ) / (2 : ℝ) ^ b_A := by positivity
          linarith
        have h2 : 1 / (2 - 1 / (3 * (k : ℝ))) ≤ 1 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hden : (1 : ℝ) ≤ 2 - 1 / (3 * (k : ℝ)) := by
            have : 1 / (3 * (k : ℝ)) ≤ 1 / 3 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          exact (div_le_one (by linarith)).mpr hden
        linarith
      push_cast
      exact mul_le_of_le_one_left (by positivity) h2le1
  -- Stronger invariant tracking `Good_step` via `acceptCount_chain_ge` on `(st, step_count)`.
  let GoodC (st : List ℕ × List ℕ) : Prop := Good st
  have hstep_c : ∀ st, GoodC st →
      (2 : ℝ) ^ (-(ζ_q : ℝ)) * (2 : ℝ) ^ b_A ≤
        ((Finset.univ.filter fun blk : Fin b_A → Bool =>
          GoodC (if st.2.length < a_fixed then next st (List.ofFn blk) else st)).card : ℝ) := by
    intro st hst
    by_cases hlt : st.2.length < a_fixed
    · refine (hstep_prob st hst).trans ?_
      exact_mod_cast Finset.card_le_card fun blk hblk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt, ↓reduceIte,
          forall_true_left] at hblk ⊢
        exact hblk
    · have hall : (Finset.univ.filter fun blk : Fin b_A → Bool =>
          GoodC (if st.2.length < a_fixed then next st (List.ofFn blk) else st)) = Finset.univ :=
        Finset.filter_eq_self.mpr fun _ _ => by simp only [hlt, ↓reduceIte]; exact hst
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      have h2le1 : (2 : ℝ) ^ (-(ζ_q : ℝ)) ≤ 1 := by
        have h1 : (2 : ℝ) ^ (-(ζ_q : ℝ)) ≤ 1 / (2 - 1 / (3 * (k : ℝ))) := by
          have hnn : 0 ≤ (n : ℝ) / (2 : ℝ) ^ b_A := by positivity
          linarith
        have h2 : 1 / (2 - 1 / (3 * (k : ℝ))) ≤ 1 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hden : (1 : ℝ) ≤ 2 - 1 / (3 * (k : ℝ)) := by
            have : 1 / (3 * (k : ℝ)) ≤ 1 / 3 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          exact (div_le_one (by linarith)).mpr hden
        linarith
      push_cast; exact mul_le_of_le_one_left (by positivity) h2le1
  have hinit_good : GoodC (V_R, []) :=
    ⟨hVR_nd, List.nodup_nil, hVR_lt, fun _ h => absurd h List.not_mem_nil,
      fun _ _ => List.not_mem_nil, by simp [m_R], by simp [q0], Nat.zero_le _⟩
  let nextC (st : List ℕ × List ℕ) (blk : List Bool) : List ℕ × List ℕ :=
    if st.2.length < a_fixed then next st blk else st
  have hchain := acceptCount_chain_ge nextC GoodC b_A ((2 : ℝ) ^ (-(ζ_q : ℝ)))
    (by positivity) hstep_c a_fixed (V_R, []) hinit_good
  -- `nextC` fold on `List.range t` (`t ≤ a_fixed`) agrees identically with `stage3SampleAStep`.
  have hfold_agree : ∀ (u : List Bool) (t : ℕ), t ≤ a_fixed →
      let st1 := (List.range t).foldl
        (fun st i => nextC st ((u.drop (i * b_A)).take b_A)) (V_R, [])
      let st2 := (List.range t).foldl (stage3SampleAStep n u) (V_R, [])
      st1 = st2 ∧ st2.1.length + t = m_R ∧ st2.2.length = t := by
    intro u t; induction t with
    | zero => intro _; simp [m_R]
    | succ t ih =>
      intro ht
      obtain ⟨heq, hlen1, hlen2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
        List.foldl_nil, List.foldl_nil, heq]
      set st := (List.range t).foldl (stage3SampleAStep n u) (V_R, [])
      have hst_lt : st.2.length < a_fixed := by omega
      have hrem_pos : 0 < st.1.length := by omega
      have hrem_ne : st.1.length ≠ 0 := by omega
      have hstep_eq : nextC st ((u.drop (t * b_A)).take b_A) = stage3SampleAStep n u st t := by
        dsimp only [nextC, next, stage3SampleAStep]
        simp only [hst_lt, ↓reduceIte, b_A]
      rw [hstep_eq]
      refine ⟨rfl, ?_, ?_⟩
      · dsimp only [stage3SampleAStep]
        rw [ite_eq_right_iff.mpr fun h => absurd h hrem_ne]
        set idx := min st.1.length (bitsToNat ((u.drop (t * b_A)).take b_A) % st.1.length)
        have hidx_lt : idx < st.1.length := by
          dsimp only [idx]
          rw [Nat.min_eq_right (Nat.mod_lt _ hrem_pos).le]; exact Nat.mod_lt _ hrem_pos
        rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hidx_lt.le]
        omega
      · dsimp only [stage3SampleAStep]
        rw [ite_eq_right_iff.mpr fun h => absurd h hrem_ne]
        simp [hlen2]
  have hpow_eq : ((2 : ℝ) ^ (-(ζ_q : ℝ))) ^ a_fixed =
      (2 : ℝ) ^ (-(ζ_q : ℝ) * (a_fixed : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [← hpow_eq]
  refine hchain.trans ?_
  exact_mod_cast Finset.card_le_card fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨heq, _, hlen2⟩ := hfold_agree (List.ofFn u) a_fixed le_rfl
    rw [heq] at hu
    obtain ⟨_, hnd2, _, hlt2, _, _, _, _⟩ := hu
    have hch_eq : stage3SampleAList n a_fixed V_R (List.ofFn u) =
        ((List.range a_fixed).foldl (stage3SampleAStep n (List.ofFn u)) (V_R, [])).2 := rfl
    rw [stage3SampleA_eq, hch_eq]
    obtain ⟨hbw, hmem⟩ := bitWeight_mask_of_nodup hnd2 (fun v hv => (hlt2 v hv).1)
    refine ⟨hbw.trans hlen2, fun v hv => (hlt2 v.val ((hmem v).mp hv)).2⟩

end Papers.arxiv_2607_27159
