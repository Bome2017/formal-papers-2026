module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2606_31369.BallBounds
public import Papers.arxiv_2606_31369.GargKonemann

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Polynomial-Time Approximation Algorithm for Maximum Distance-2 Independent Set

Implements the deterministic polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`)
approximation algorithm `miisApproxAlg : Cslib.Complexity.Graph → List ℕ` combining the
Garg–Könemann fractional LP solver (`GargKonemann.lean`) with greedy minimum-weight radius-`2`
ball rounding (`BallBounds.lean`), proving:

- `computableInPolyTime_miisApproxAlg`: `miisApproxAlg` is computable in deterministic polynomial
  time on a multi-tape Turing machine, without requiring any merge sequence or contraction sequence
  as input.
- `miisApproxAlg_isDist2IndepSet`, `miisApproxAlg_nodup`, `miisApproxAlg_subset_vertices`:
  `miisApproxAlg G` always outputs a duplicate-free distance-`2` independent set of `G.induced`.
- **Theorem 3.3** (`thm_miis_approx`, `thm:miis_approx`, `main.tex:475-477`):
  `3 · min(6 k₂ d², 8 k₃)`-approximation against `\alpha_2^*(G.induced)` and `\alpha_2(G.induced)`.
- **Theorem 1.1** (`thm_main`, `thm:main`, `main.tex:251-254`):
  constant-factor `O(k³)`-approximation for graphs of radius-`2` merge-width `≤ k`.
- **Corollary 3.5** (`cor_twinWidth_approx`, `main.tex:508-509`):
  `3 · (k² + 2 k + 2)`-approximation for graphs of twin-width `≤ k`, without needing a
  contraction sequence.
-/

public section

namespace Papers.arxiv_2606_31369

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section MIISAlgorithm

/-! ### 1. Executable Greedy Rounding on `Cslib.Complexity.Graph` -/

/-- State of executable greedy rounding: `(remaining integer weights, chosen vertex indices)`. -/
abbrev MIISState := List ℕ × List ℕ

/-- Canonical Turing-machine encoding of `MIISState`: weights in binary, indices in unary. -/
abbrev encMIISState : MIISState ↪ List Bool :=
  encPair (encList encNat) (encList encUnary)

/-- Sum of integer weights in the radius-`2` ball around vertex index `v`. -/
@[expose] def miisBall2Weight (G : Cslib.Complexity.Graph) (vs : List ℕ) (w : List ℕ) (v : ℕ) : ℕ :=
  (w.zipIdx.map fun p ↦ if dist2AdjBool G vs p.2 v then p.1 else 0).sum

/-- Positive-weight vertex index minimizing `miisBall2Weight G vs w v`. -/
@[expose] def miisMinPosIdx (G : Cslib.Complexity.Graph) (vs : List ℕ) (w : List ℕ) : ℕ :=
  (List.range vs.length).foldl
    (fun best j ↦
      if decide (0 < w.getD j 0) &&
          (decide (w.getD best 0 ≤ 0) ||
            decide (miisBall2Weight G vs w j < miisBall2Weight G vs w best))
      then j else best) 0

/-- One greedy rounding step: pick minimum-ball-weight positive vertex `v*` and zero
`Ball_2(v*)`. -/
@[expose] def miisGreedyStep (par : Cslib.Complexity.Graph × List ℕ) (st : MIISState) : MIISState :=
  let G := par.1
  let vs := par.2
  let w := st.1
  let chosen := st.2
  if w.any fun a ↦ decide (0 < a) then
    let vStar := miisMinPosIdx G vs w
    let w' := w.zipIdx.map fun p ↦ if dist2AdjBool G vs vStar p.2 then 0 else p.1
    (w', vStar :: chosen)
  else st

/-- Vertex indices chosen by running `|V|` greedy rounding iterations from `gkPrimalCounts G`. -/
@[expose] def miisApproxIdx (G : Cslib.Complexity.Graph) : List ℕ :=
  ((miisGreedyStep (G, G.distinctVertices))^[G.distinctVertices.length] (gkPrimalCounts G, [])).2

/-- **Deterministic polynomial-time approximation algorithm for MIIS**
(Theorems 1.1, 3.3, Corollary 3.5): runs Garg–Könemann fractional LP solving followed by
minimum-weight radius-`2` ball greedy rounding, outputting vertex labels in `G.vertices`. -/
@[expose] def miisApproxAlg (G : Cslib.Complexity.Graph) : List ℕ :=
  (miisApproxIdx G).map fun i ↦ G.distinctVertices.getD i 0

/-! ### 2. Basic Structural & Sum Lemmas -/

private theorem list_getD_eq' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_sum_eq_finset' (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l.getD i.val 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih]

private theorem sum_zipIdx_map_eq_finset' (l : List ℕ) (f : ℕ → ℕ → ℕ) :
    (l.zipIdx.map fun p ↦ f p.1 p.2).sum =
      ∑ i : Fin l.length, f (l.getD i.val 0) i.val := by
  have haux : ∀ (l : List ℕ) (k : ℕ),
      ((l.zipIdx k).map fun p ↦ f p.1 p.2).sum =
        ∑ i : Fin l.length, f (l.getD i.val 0) (k + i.val) := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a t ih =>
      intro k
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
        Fin.sum_univ_succ, Fin.val_zero, List.getD_cons_zero, Nat.add_zero, Fin.val_succ,
        List.getD_cons_succ, ih (k + 1)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; omega
  simpa only [Nat.zero_add] using haux l 0

private theorem miisBall2Weight_eq_finset (G : Cslib.Complexity.Graph) (vs : List ℕ) (w : List ℕ)
    (v : ℕ) :
    miisBall2Weight G vs w v =
      ∑ i : Fin w.length, if dist2AdjBool G vs i.val v then w.getD i.val 0 else 0 := by
  unfold miisBall2Weight
  exact sum_zipIdx_map_eq_finset' w fun a idx ↦ if dist2AdjBool G vs idx v then a else 0

private theorem miisMinPosIdx_spec (G : Cslib.Complexity.Graph) (vs : List ℕ) (w : List ℕ)
    (hpos : ∃ j < vs.length, 0 < w.getD j 0) :
    let vStar := miisMinPosIdx G vs w
    vStar < vs.length ∧ 0 < w.getD vStar 0 ∧
      ∀ j < vs.length, 0 < w.getD j 0 →
        miisBall2Weight G vs w vStar ≤ miisBall2Weight G vs w j := by
  let f : ℕ → ℕ := miisBall2Weight G vs w
  let step : ℕ → ℕ → ℕ := fun best j ↦
    if decide (0 < w.getD j 0) &&
        (decide (w.getD best 0 ≤ 0) || decide (f j < f best))
    then j else best
  have hfold : ∀ m : ℕ,
      let r := (List.range m).foldl step 0
      (0 < m → r < m) ∧
      ((∃ j < m, 0 < w.getD j 0) →
        0 < w.getD r 0 ∧ ∀ j < m, 0 < w.getD j 0 → f r ≤ f j) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun h ↦ by omega, fun ⟨j, hj, _⟩ ↦ by omega⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set r := (List.range k).foldl step 0
      obtain ⟨hr_lt, hr_opt⟩ := ih
      constructor
      · intro _
        dsimp only [step]
        split_ifs
        · exact Nat.lt_succ_self k
        · cases k with
          | zero => simp [r]
          | succ k' => exact Nat.lt_succ_of_lt (hr_lt (Nat.succ_pos k'))
      · intro ⟨j₀, hj₀_lt, hj₀_pos⟩
        by_cases hex_prev : ∃ j < k, 0 < w.getD j 0
        · obtain ⟨hr_pos, hr_min⟩ := hr_opt hex_prev
          have hnot0 : decide (w.getD r 0 ≤ 0) = false := decide_eq_false (by omega)
          dsimp only [step]
          rw [hnot0, Bool.false_or]
          by_cases hk_pos : 0 < w.getD k 0
          · rw [decide_eq_true hk_pos, Bool.true_and]
            split_ifs with hlt
            · rw [decide_eq_true_eq] at hlt
              refine ⟨hk_pos, fun j hj hjpos ↦ ?_⟩
              by_cases hjk : j = k
              · rw [hjk]
              · exact hlt.le.trans (hr_min j (by omega) hjpos)
            · rw [decide_eq_true_eq] at hlt
              refine ⟨hr_pos, fun j hj hjpos ↦ ?_⟩
              by_cases hjk : j = k
              · rw [hjk]; exact Nat.le_of_not_lt hlt
              · exact hr_min j (by omega) hjpos
          · simp only [decide_eq_false hk_pos, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hr_pos, fun j hj hjpos ↦ ?_⟩
            by_cases hjk : j = k
            · exfalso; exact hk_pos (hjk ▸ hjpos)
            · exact hr_min j (by omega) hjpos
        · have hj₀_eq : j₀ = k := by
            by_contra hne
            exact hex_prev ⟨j₀, by omega, hj₀_pos⟩
          have hk_pos : 0 < w.getD k 0 := hj₀_eq ▸ hj₀_pos
          cases k with
          | zero =>
            have hr0 : r = 0 := by simp [r]
            dsimp only [step]
            rw [hr0]
            have hcond : (if (decide (0 < w.getD 0 0) &&
                (decide (w.getD 0 0 ≤ 0) || decide (f 0 < f 0))) = true then 0 else 0) = 0 := by
              split_ifs <;> rfl
            rw [hcond]
            exact ⟨hk_pos, fun j hj _ ↦ by
              have h0 : j = 0 := by omega
              rw [h0]⟩
          | succ k' =>
            have hlt' := hr_lt (Nat.succ_pos k')
            have hr_zero : w.getD r 0 ≤ 0 := by
              by_contra hgt; push Not at hgt
              exact hex_prev ⟨r, hlt', hgt⟩
            dsimp only [step]
            simp only [decide_eq_true hk_pos, decide_eq_true hr_zero, Bool.true_or, Bool.true_and,
              ↓reduceIte]
            refine ⟨hk_pos, fun j hj hjpos ↦ ?_⟩
            have hjeq : j = k' + 1 := by
              by_contra hne
              exact hex_prev ⟨j, by omega, hjpos⟩
            rw [hjeq]
  obtain ⟨h1, h2⟩ := hfold vs.length
  have hvs_pos : 0 < vs.length := by
    obtain ⟨j, hj, _⟩ := hpos; omega
  obtain ⟨h3, h4⟩ := h2 hpos
  exact ⟨h1 hvs_pos, h3, h4⟩

/-! ### 3. Polynomial-Time Certificates for `miisApproxAlg` -/

private theorem computableInPolyTime_miisBall2Weight :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ ↦
        miisBall2Weight p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary) encNat := by
  unfold miisBall2Weight
  let encIn := encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary
  have hw : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ ↦ p.1.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.fst _ _).snd'
  have hzip := (ComputableInPolyTime.zipIdx encNat).comp hw
  have hq1 := ComputableInPolyTime.fst encIn (encPair encNat encUnary)
  have hq2 := ComputableInPolyTime.snd encIn (encPair encNat encUnary)
  have hcond : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦
        dist2AdjBool q.1.1.1.1 q.1.1.1.2 q.2.2 q.1.2)
      (encPair encIn (encPair encNat encUnary)) encBool :=
    computableInPolyTime_dist2AdjBool.comp
      ((hq1.fst'.fst').prod (hq2.snd'.prod hq1.snd'))
  have hterm := hcond.ite' hq2.fst' (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hzip hterm)

private theorem computableInPolyTime_miisMinPosIdx :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ ↦ miisMinPosIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary := by
  unfold miisMinPosIdx
  let encP := encPair (encPair encGraph (encList encNat)) (encList encNat)
  have hlist : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ ↦ List.range p.1.2.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.fst _ _).snd')
  have hstep : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ ↦
        if decide (0 < q.1.1.2.getD q.2 0) &&
            (decide (q.1.1.2.getD q.1.2 0 ≤ 0) ||
              decide (miisBall2Weight q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 <
                miisBall2Weight q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2))
        then q.2 else q.1.2)
      (encPair (encPair encP encUnary) encUnary) encUnary := by
    have hq1 := ComputableInPolyTime.fst (encPair encP encUnary) encUnary
    have hq2 := ComputableInPolyTime.snd (encPair encP encUnary) encUnary
    have hw := hq1.fst'.snd'
    have hbest := hq1.snd'
    have hwj := ComputableInPolyTime.listGetDWithInput hw hq2 0
    have hwb := ComputableInPolyTime.listGetDWithInput hw hbest 0
    have hposj := ComputableInPolyTime.binary_pos.comp hwj
    have hzerob := ComputableInPolyTime.binary_le' hwb (ComputableInPolyTime.const 0)
    have hbj := computableInPolyTime_miisBall2Weight.comp (hq1.fst'.prod hq2)
    have hbb := computableInPolyTime_miisBall2Weight.comp (hq1.fst'.prod hbest)
    have hlt := ComputableInPolyTime.binary_lt' hbj hbb
    have hcond := ComputableInPolyTime.bool_and' hposj (ComputableInPolyTime.bool_or' hzerob hlt)
    exact hcond.ite' hq2 hbest
  refine (ComputableInPolyTime.foldlWith_spec
    (encIn := encP) (encP := encP) (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (par := id) (list := fun p ↦ List.range p.1.2.length) (init := fun _ ↦ 0)
    (step := fun p best j ↦
      if decide (0 < p.2.getD j 0) &&
          (decide (p.2.getD best 0 ≤ 0) ||
            decide (miisBall2Weight p.1.1 p.1.2 p.2 j < miisBall2Weight p.1.1 p.1.2 p.2 best))
      then j else best)
    ComputableInPolyTime.id' hlist (ComputableInPolyTime.const 0) hstep
    (fun p _ best ↦ best ≤ p.1.2.length)
    (fun _ ↦ Nat.zero_le _)
    (fun p _ best j hpref hinv ↦ by
      have hj : j < p.1.2.length := List.mem_range.mp (hpref.subset (by simp))
      split_ifs
      · exact hj.le
      · exact hinv)
    (size := fun p ↦ (encP p).length) PolyBounded.self
    (fun p _ best _ hinv ↦ by
      simp only [encUnary_apply, List.length_replicate]
      have h1 : p.1.2.length ≤ (encList encNat p.1.2).length :=
        length_le_length_encList encNat p.1.2
      have h2 : (encList encNat p.1.2).length ≤ (encPair encGraph (encList encNat) p.1).length :=
        length_le_encPair_right _ _ _
      have h3 : (encPair encGraph (encList encNat) p.1).length ≤ (encP p).length :=
        length_le_encPair_left _ _ _
      omega)).1

private theorem computableInPolyTime_miisGreedyStep :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × MIISState ↦ miisGreedyStep q.1 q.2)
      (encPair (encPair encGraph (encList encNat)) encMIISState) encMIISState := by
  unfold miisGreedyStep
  let encPar := encPair encGraph (encList encNat)
  let encIn := encPair encPar encMIISState
  have hpar := ComputableInPolyTime.fst encPar encMIISState
  have hst := ComputableInPolyTime.snd encPar encMIISState
  have hw := hst.fst'
  have hch := hst.snd'
  have hany : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × MIISState ↦
        q.2.1.any fun a ↦ decide (0 < a)) encIn encBool :=
    ComputableInPolyTime.anyWithInput hw
      (ComputableInPolyTime.binary_pos.comp (ComputableInPolyTime.snd encIn encNat))
  have hvStar := computableInPolyTime_miisMinPosIdx.comp (hpar.prod hw)
  have hw' : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × MIISState ↦
        q.2.1.zipIdx.map fun p ↦
          if dist2AdjBool q.1.1 q.1.2 (miisMinPosIdx q.1.1 q.1.2 q.2.1) p.2 then 0 else p.1)
      encIn (encList encNat) := by
    have hzip := (ComputableInPolyTime.zipIdx encNat).comp hw
    have hr1 := ComputableInPolyTime.fst encIn (encPair encNat encUnary)
    have hr2 := ComputableInPolyTime.snd encIn (encPair encNat encUnary)
    have hcond := computableInPolyTime_dist2AdjBool.comp
      ((hpar.comp hr1).prod ((hvStar.comp hr1).prod hr2.snd'))
    exact ComputableInPolyTime.mapWithInput hzip
      (hcond.ite' (ComputableInPolyTime.const 0) hr2.fst')
  have hch' := (ComputableInPolyTime.cons encUnary).comp (hvStar.prod hch)
  exact hany.ite' (hw'.prod hch') hst

/-! ### 4. Loop Invariant, PolyTime Certificate, and Validity of `miisApproxAlg` -/

/-- Structural invariant for `miisGreedyStep` after `t` iterations on `G`. -/
private def MIISInv (G : Cslib.Complexity.Graph) (t : ℕ) (st : MIISState) : Prop :=
  let vs := G.distinctVertices
  let n := vs.length
  let w := st.1
  let chosen := st.2
  w.length = n ∧
  (∀ i < n, w.getD i 0 ≤ (gkPrimalCounts G).getD i 0) ∧
  chosen.Nodup ∧
  chosen.length ≤ t ∧
  (∀ i ∈ chosen, i < n) ∧
  (∀ i ∈ chosen, ∀ j < n, dist2AdjBool G vs i j = true → w.getD j 0 = 0) ∧
  (∀ i ∈ chosen, ∀ j ∈ chosen, i ≠ j → dist2AdjBool G vs i j = false) ∧
  (t + (Finset.univ.filter fun i : Fin n ↦ 0 < w.getD i.val 0).card ≤ n ∨
    ∀ i < n, w.getD i 0 = 0)

private theorem miisInv_init (G : Cslib.Complexity.Graph) :
    MIISInv G 0 (gkPrimalCounts G, []) := by
  refine ⟨length_gkPrimalCounts G, fun _ _ ↦ le_rfl, List.nodup_nil, le_rfl,
    fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, Or.inl ?_⟩
  simp only [Nat.zero_add]
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem miisInv_step (G : Cslib.Complexity.Graph) (t : ℕ) (st : MIISState)
    (hinv : MIISInv G t st) :
    MIISInv G (t + 1) (miisGreedyStep (G, G.distinctVertices) st) := by
  rcases st with ⟨w, chosen⟩
  dsimp only [MIISInv] at hinv
  obtain ⟨hw_len, hw_le, hnodup, hch_len, hch_lt, hzero, hindep, hprog⟩ := hinv
  dsimp only [miisGreedyStep]
  by_cases hany : w.any (fun a ↦ decide (0 < a)) = true
  · simp only [hany, ↓reduceIte]
    have hpos : ∃ j < G.distinctVertices.length, 0 < w.getD j 0 := by
      obtain ⟨a, ha, hapos⟩ := List.any_eq_true.mp hany
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      rw [decide_eq_true_eq] at hapos
      exact ⟨j, hw_len ▸ hj, by rw [list_getD_eq' _ _ hj]; exact hapos⟩
    set vStar := miisMinPosIdx G G.distinctVertices w
    obtain ⟨hv_lt, hv_pos, _⟩ := miisMinPosIdx_spec G G.distinctVertices w hpos
    set w' := w.zipIdx.map fun p ↦ if dist2AdjBool G G.distinctVertices vStar p.2 then 0 else p.1
    have hw'_len : w'.length = G.distinctVertices.length := by simp [w', hw_len]
    have hw'_getD : ∀ j < G.distinctVertices.length,
        w'.getD j 0 = if dist2AdjBool G G.distinctVertices vStar j then 0 else w.getD j 0 := by
      intro j hj
      have hjw : j < w.length := hw_len.symm ▸ hj
      have hjw' : j < w'.length := hw'_len.symm ▸ hj
      rw [list_getD_eq' _ _ hjw', list_getD_eq' _ _ hjw]
      simp [w']
    have hv_not_mem : vStar ∉ chosen := by
      intro hmem
      have hz := hzero vStar hmem vStar hv_lt (dist2AdjBool_self G G.distinctVertices vStar)
      dsimp only [vStar] at hz
      omega
    have hw'_le : ∀ j < G.distinctVertices.length, w'.getD j 0 ≤ (gkPrimalCounts G).getD j 0 := by
      intro j hj
      rw [hw'_getD j hj]
      split_ifs
      · exact Nat.zero_le _
      · exact hw_le j hj
    have hzero' : ∀ i ∈ vStar :: chosen, ∀ j < G.distinctVertices.length,
        dist2AdjBool G G.distinctVertices i j = true → w'.getD j 0 = 0 := by
      intro i hi j hj hadj
      rw [hw'_getD j hj]
      rcases List.mem_cons.mp hi with rfl | hi'
      · simp [hadj]
      · split_ifs
        · rfl
        · exact hzero i hi' j hj hadj
    have hindep' : ∀ i ∈ vStar :: chosen, ∀ j ∈ vStar :: chosen, i ≠ j →
        dist2AdjBool G G.distinctVertices i j = false := by
      intro i hi j hj hne
      rcases List.mem_cons.mp hi with rfl | hi' <;> rcases List.mem_cons.mp hj with rfl | hj'
      · exact absurd rfl hne
      · cases hb : dist2AdjBool G G.distinctVertices vStar j
        · rfl
        · rw [dist2AdjBool_comm] at hb
          have hz := hzero j hj' vStar hv_lt hb
          dsimp only [vStar] at hz
          omega
      · cases hb : dist2AdjBool G G.distinctVertices i vStar
        · rfl
        · have hz := hzero i hi' vStar hv_lt hb
          dsimp only [vStar] at hz
          omega
      · exact hindep i hi' j hj' hne
    have hprog' : t + 1 +
        (Finset.univ.filter fun i : Fin G.distinctVertices.length ↦ 0 < w'.getD i.val 0).card ≤
          G.distinctVertices.length ∨
        ∀ i < G.distinctVertices.length, w'.getD i 0 = 0 := by
      rcases hprog with hle | hall0
      · left
        have hsub :
            (Finset.univ.filter fun i : Fin G.distinctVertices.length ↦ 0 < w'.getD i.val 0) ⊆
            (Finset.univ.filter fun i : Fin G.distinctVertices.length ↦
              0 < w.getD i.val 0).erase ⟨vStar, hv_lt⟩ := by
          intro i hi
          have hipos : 0 < w'.getD i.val 0 := (Finset.mem_filter.mp hi).2
          rw [hw'_getD i.val i.2] at hipos
          have hnot : dist2AdjBool G G.distinctVertices vStar i.val = false := by
            cases hb : dist2AdjBool G G.distinctVertices vStar i.val
            · rfl
            · simp [hb] at hipos
          have hne : i ≠ ⟨vStar, hv_lt⟩ := by
            intro heq
            have : i.val = vStar := congrArg Fin.val heq
            rw [this, dist2AdjBool_self] at hnot
            exact Bool.noConfusion hnot
          refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simpa [hnot] using hipos
        have hv_mem : ⟨vStar, hv_lt⟩ ∈
            Finset.univ.filter fun i : Fin G.distinctVertices.length ↦ 0 < w.getD i.val 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pos⟩
        have hlt :
            (Finset.univ.filter fun i : Fin G.distinctVertices.length ↦ 0 < w'.getD i.val 0).card <
            (Finset.univ.filter fun i : Fin G.distinctVertices.length ↦ 0 < w.getD i.val 0).card :=
          (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hv_mem)
        omega
      · exfalso
        have hz := hall0 vStar hv_lt
        dsimp only [vStar] at hz
        omega
    exact ⟨hw'_len, hw'_le, List.nodup_cons.mpr ⟨hv_not_mem, hnodup⟩,
      by simp; omega,
      fun i hi ↦ (List.mem_cons.mp hi).elim (fun h ↦ h ▸ hv_lt) (hch_lt i),
      hzero', hindep', hprog'⟩
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    have hall0 : ∀ i < G.distinctVertices.length, w.getD i 0 = 0 := by
      intro i hi
      have hiw : i < w.length := hw_len.symm ▸ hi
      rw [list_getD_eq' _ _ hiw]
      by_contra hne
      have hpos : 0 < w[i] := Nat.pos_of_ne_zero hne
      exact hany (List.any_eq_true.mpr ⟨w[i], List.getElem_mem hiw, decide_eq_true hpos⟩)
    exact ⟨hw_len, hw_le, hnodup, hch_len.trans (Nat.le_succ t), hch_lt, hzero, hindep,
      Or.inr hall0⟩

private theorem length_encNat_le_add_one' (m : ℕ) : (encNat m).length ≤ m + 1 := by
  have h1 := length_encNat_le_log2 (j := m) (N := m) le_rfl
  have h2 : Nat.log2 m ≤ m := Nat.log2_le_self m
  omega

private theorem length_encMIISState_le_of_inv (G : Cslib.Complexity.Graph) (t : ℕ)
    (ht : t ≤ G.distinctVertices.length) (st : MIISState) (hinv : MIISInv G t st) :
    (encMIISState st).length ≤ 100 * ((encGraph G).length + 3) ^ 3 := by
  rcases st with ⟨w, chosen⟩
  dsimp only [MIISInv] at hinv
  obtain ⟨hw_len, hw_le, _, hch_len, hch_lt, _, _, _⟩ := hinv
  have hnL : G.distinctVertices.length ≤ (encGraph G).length := G.length_distinctVertices_le
  have hK_le : gkK G ≤ 3 * ((encGraph G).length + 2) := (gkK_le_three_mul G).trans (by omega)
  have hw_bound : ∀ a ∈ w, a ≤ G.distinctVertices.length * gkK G := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have hjn : j < G.distinctVertices.length := hw_len ▸ hj
    have h1 := hw_le j hjn
    rw [list_getD_eq' _ _ hj] at h1
    have hjx : j < (gkPrimalCounts G).length := (length_gkPrimalCounts G).symm ▸ hjn
    rw [list_getD_eq' _ _ hjx] at h1
    exact h1.trans ((List.le_sum_of_mem (List.getElem_mem hjx)).trans (sum_gkPrimalCounts_le G))
  have hw_enc : (encList encNat w).length ≤
      G.distinctVertices.length * (2 * (G.distinctVertices.length * gkK G + 1) + 1) := by
    rw [length_encList]
    have haux : ∀ l : List ℕ, (∀ a ∈ l, a ≤ G.distinctVertices.length * gkK G) →
        (l.map fun a ↦ 2 * (encNat a).length + 1).sum ≤
          l.length * (2 * (G.distinctVertices.length * gkK G + 1) + 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        have ha := (length_encNat_le_add_one' a).trans
          (Nat.add_le_add_right (hl a (List.mem_cons_self ..)) 1)
        have htl := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
        simp only [List.map_cons, List.sum_cons, List.length_cons] at htl ⊢
        nlinarith
    exact (haux w hw_bound).trans (by rw [hw_len])
  have hch_enc : (encList encUnary chosen).length ≤
      G.distinctVertices.length * (2 * G.distinctVertices.length + 1) := by
    rw [length_encList]
    have haux : ∀ l : List ℕ, (∀ a ∈ l, a ≤ G.distinctVertices.length) →
        (l.map fun a ↦ 2 * (encUnary a).length + 1).sum ≤
          l.length * (2 * G.distinctVertices.length + 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        have ha := hl a (List.mem_cons_self ..)
        have htl := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
        simp only [List.map_cons, List.sum_cons, List.length_cons, encUnary_apply,
          List.length_replicate] at htl ⊢
        nlinarith
    exact (haux chosen fun a ha ↦ (hch_lt a ha).le).trans
      (Nat.mul_le_mul_right _ (hch_len.trans ht))
  simp only [encMIISState, length_encPair]
  have hnk : G.distinctVertices.length * gkK G ≤ 3 * ((encGraph G).length + 3) ^ 2 := by nlinarith
  have h1 : G.distinctVertices.length * (2 * (G.distinctVertices.length * gkK G + 1) + 1) ≤
      7 * ((encGraph G).length + 3) ^ 3 := by
    have : 2 * (G.distinctVertices.length * gkK G + 1) + 1 ≤
        7 * ((encGraph G).length + 3) ^ 2 := by nlinarith
    calc G.distinctVertices.length * (2 * (G.distinctVertices.length * gkK G + 1) + 1)
        ≤ ((encGraph G).length + 3) * (7 * ((encGraph G).length + 3) ^ 2) :=
          Nat.mul_le_mul (by omega) this
      _ = 7 * ((encGraph G).length + 3) ^ 3 := by ring
  have h2 : G.distinctVertices.length * (2 * G.distinctVertices.length + 1) ≤
      3 * ((encGraph G).length + 3) ^ 2 := by nlinarith
  have h3 : ((encGraph G).length + 3) ^ 2 ≤ ((encGraph G).length + 3) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 1 ≤ ((encGraph G).length + 3) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  omega

private theorem miisIter_polyTime_and_inv :
    ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        (miisGreedyStep (G, G.distinctVertices))^[G.distinctVertices.length]
          (gkPrimalCounts G, []))
      encGraph encMIISState ∧
      ∀ G : Cslib.Complexity.Graph,
        MIISInv G G.distinctVertices.length
          ((miisGreedyStep (G, G.distinctVertices))^[G.distinctVertices.length]
            (gkPrimalCounts G, [])) := by
  have hpar := ComputableInPolyTime.id'.prod
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hcount : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hinit : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ (gkPrimalCounts G, ([] : List ℕ)))
      encGraph encMIISState :=
    computableInPolyTime_gkPrimalCounts.prod (ComputableInPolyTime.const [])
  have hsize : PolyBounded (fun G : Cslib.Complexity.Graph ↦ (encGraph G).length)
      (fun G ↦ 100 * ((encGraph G).length + 3) ^ 3) := by
    refine PolyBounded.of_forall_le 2700 3 fun G ↦ ?_
    have h3 : (encGraph G).length + 3 ≤ 3 * ((encGraph G).length + 1) := by omega
    calc 100 * ((encGraph G).length + 3) ^ 3
        ≤ 100 * (3 * ((encGraph G).length + 1)) ^ 3 :=
          Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left h3 3)
      _ = 2700 * ((encGraph G).length + 1) ^ 3 := by ring
  exact ComputableInPolyTime.iterateWith_spec hpar hcount hinit computableInPolyTime_miisGreedyStep
    MIISInv miisInv_init (fun G t st _ hinv ↦ miisInv_step G t st hinv) hsize
    (fun G t st ht hinv ↦ length_encMIISState_le_of_inv G t ht st hinv)

/-- **Deterministic polynomial-time Turing-machine certificate** for `miisApproxAlg`. -/
theorem computableInPolyTime_miisApproxAlg :
    ComputableInPolyTime miisApproxAlg encGraph (encList encNat) := by
  unfold miisApproxAlg miisApproxIdx
  have hidx : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        ((miisGreedyStep (G, G.distinctVertices))^[G.distinctVertices.length]
          (gkPrimalCounts G, [])).2)
      encGraph (encList encUnary) :=
    miisIter_polyTime_and_inv.1.snd'
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  exact ComputableInPolyTime.mapWithInput hidx
    (ComputableInPolyTime.listGetDWithInput (hvs.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) 0)

/-- Every vertex output by `miisApproxAlg G` belongs to `G.vertices`. -/
theorem miisApproxAlg_subset_vertices (G : Cslib.Complexity.Graph) :
    ∀ v ∈ miisApproxAlg G, v ∈ G.vertices := by
  obtain ⟨_, _, _, _, hch_lt, _, _, _⟩ := miisIter_polyTime_and_inv.2 G
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  have hilt : i < G.distinctVertices.length := hch_lt i hi
  rw [list_getD_eq' _ _ hilt]
  exact G.mem_distinctVertices.mp (List.getElem_mem hilt)

/-- The vertex list output by `miisApproxAlg G` has no duplicate vertices. -/
theorem miisApproxAlg_nodup (G : Cslib.Complexity.Graph) :
    (miisApproxAlg G).Nodup := by
  obtain ⟨_, _, hnodup, _, hch_lt, _, _, _⟩ := miisIter_polyTime_and_inv.2 G
  refine List.Nodup.map_on ?_ hnodup
  intro i hi j hj hEq
  have hilt : i < G.distinctVertices.length := hch_lt i hi
  have hjlt : j < G.distinctVertices.length := hch_lt j hj
  rw [list_getD_eq' _ _ hilt, list_getD_eq' _ _ hjlt] at hEq
  exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hEq

/-- The output of `miisApproxAlg G` is always a valid distance-`2` independent set of
`G.induced`. -/
theorem miisApproxAlg_isDist2IndepSet (G : Cslib.Complexity.Graph) :
    IsDist2IndepSet G.induced {v : {v // v ∈ G.vertices} | v.1 ∈ miisApproxAlg G} := by
  obtain ⟨_, _, _, _, hch_lt, _, hindep, _⟩ := miisIter_polyTime_and_inv.2 G
  intro u hu v hv huv
  obtain ⟨i, hi, hui⟩ := List.mem_map.mp hu
  obtain ⟨j, hj, hvj⟩ := List.mem_map.mp hv
  have hilt : i < G.distinctVertices.length := hch_lt i hi
  have hjlt : j < G.distinctVertices.length := hch_lt j hj
  have hueq : G.vertexEquiv ⟨i, hilt⟩ = u := by
    apply Subtype.ext
    rw [G.vertexEquiv_apply]; exact hui
  have hveq : G.vertexEquiv ⟨j, hjlt⟩ = v := by
    apply Subtype.ext
    rw [G.vertexEquiv_apply]; exact hvj
  have hij : i ≠ j := fun h ↦ huv (by rw [← hueq, ← hveq]; congr 1; exact Fin.ext h)
  have hf := hindep i hi j hj hij
  by_contra hle
  push Not at hle
  have hmem : G.vertexEquiv ⟨j, hjlt⟩ ∈ metricBallFinset G.induced (G.vertexEquiv ⟨i, hilt⟩) 2 := by
    rw [hueq, hveq]; exact mem_metricBallFinset.mpr hle
  have ht := (dist2AdjBool_eq_true_iff G ⟨i, hilt⟩ ⟨j, hjlt⟩).mpr hmem
  rw [hf] at ht
  exact Bool.noConfusion ht

/-- Cardinality of the distance-`2` independent set output by `miisApproxAlg G` equals its
length. -/
theorem card_miisApproxAlg_eq_length (G : Cslib.Complexity.Graph) :
    (Finset.univ.filter fun v : {v // v ∈ G.vertices} ↦ v.1 ∈ miisApproxAlg G).card =
      (miisApproxAlg G).length := by
  have hbij : (Finset.univ.filter fun v : {v // v ∈ G.vertices} ↦ v.1 ∈ miisApproxAlg G).card =
      (miisApproxAlg G).toFinset.card := by
    refine Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
      (fun v₁ _ v₂ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, miisApproxAlg_subset_vertices G x (List.mem_toFinset.mp hx)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩, rfl⟩)
  rw [hbij, List.toFinset_card_of_nodup (miisApproxAlg_nodup G)]

/-! ### 5. Approximation Ratio Guarantees: Theorems 3.3, 1.1, and Corollary 3.5 -/

/-- General greedy-rounding approximation theorem for `miisApproxAlg`:
if every nonzero fractional `2`-independence weight on `G.induced` has a positive-weight vertex
whose radius-`2` ball has weight `≤ B`, then `miisApproxAlg G` is a `3 B`-approximation to both
`\alpha_2^*(G.induced)` and `\alpha_2(G.induced)`. -/
theorem fracDist2IndepNum_le_of_ball_bound_miisApproxAlg (G : Cslib.Complexity.Graph) {B : ℝ}
    (hball : ∀ w' : {v // v ∈ G.vertices} → ℝ, IsFracDist2Indep G.induced w' →
      (∃ v, 0 < w' v) → ∃ x, 0 < w' x ∧ ∑ y ∈ metricBallFinset G.induced x 2, w' y ≤ B) :
    fracDist2IndepNum G.induced ≤ 3 * B * ((miisApproxAlg G).length : ℝ) ∧
      (dist2IndepNum G.induced : ℝ) ≤ 3 * B * ((miisApproxAlg G).length : ℝ) := by
  have hKpos : (0 : ℝ) < (gkK G : ℝ) := by
    have := six_le_gkK G
    exact_mod_cast (by omega : 0 < gkK G)
  let iter : ℕ → MIISState := fun t ↦
    (miisGreedyStep (G, G.distinctVertices))^[t] (gkPrimalCounts G, [])
  have hinv_all : ∀ t : ℕ, MIISInv G t (iter t) := by
    intro t
    induction t with
    | zero => exact miisInv_init G
    | succ t ih =>
      simpa only [iter, Function.iterate_succ_apply'] using miisInv_step G t (iter t) ih
  have hwt_inv : ∀ t : ℕ,
      ((gkPrimalCounts G).sum : ℝ) ≤
        ((iter t).1.sum : ℝ) + B * (gkK G : ℝ) * ((iter t).2.length : ℝ) := by
    intro t
    induction t with
    | zero => simp [iter]
    | succ t ih =>
      have hst_inv := hinv_all t
      set st := iter t
      rcases hst_eq : st with ⟨w, chosen⟩
      rw [hst_eq] at hst_inv ih
      dsimp only [MIISInv] at hst_inv
      obtain ⟨hw_len, hw_le, _, _, _, _, _, _⟩ := hst_inv
      have hstep_eq : iter (t + 1) = miisGreedyStep (G, G.distinctVertices) (w, chosen) := by
        simp only [iter, Function.iterate_succ_apply', st, hst_eq]
      rw [hstep_eq]
      dsimp only [miisGreedyStep]
      by_cases hany : w.any (fun a ↦ decide (0 < a)) = true
      · simp only [hany, ↓reduceIte]
        have hpos : ∃ j < G.distinctVertices.length, 0 < w.getD j 0 := by
          obtain ⟨a, ha, hapos⟩ := List.any_eq_true.mp hany
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
          rw [decide_eq_true_eq] at hapos
          exact ⟨j, hw_len ▸ hj, by rw [list_getD_eq' _ _ hj]; exact hapos⟩
        set vStar := miisMinPosIdx G G.distinctVertices w
        obtain ⟨hv_lt, _, hv_min⟩ := miisMinPosIdx_spec G G.distinctVertices w hpos
        set w' := w.zipIdx.map fun p ↦
          if dist2AdjBool G G.distinctVertices vStar p.2 then 0 else p.1
        -- Construct the corresponding fractional `2`-independence weight `wReal` on `G.induced`.
        let wReal : {v // v ∈ G.vertices} → ℝ :=
          fun v ↦ ((w.getD (G.vertexEquiv.symm v).val 0 : ℕ) : ℝ) / (gkK G : ℝ)
        have hwReal_le : ∀ v, wReal v ≤ gkPrimalWeight G v := fun v ↦
          div_le_div_of_nonneg_right (by exact_mod_cast hw_le _ (G.vertexEquiv.symm v).2) hKpos.le
        have hwReal_feas : IsFracDist2Indep G.induced wReal := by
          have hgk := gkPrimalWeight_isFracDist2Indep G
          refine ⟨fun v ↦ div_nonneg (Nat.cast_nonneg _) hKpos.le,
            fun v ↦ (hwReal_le v).trans (hgk.2.1 v),
            fun u ↦ (Finset.sum_le_sum fun y _ ↦ hwReal_le y).trans (hgk.2.2 u)⟩
        have hwReal_pos : ∃ v : {v // v ∈ G.vertices}, 0 < wReal v := by
          obtain ⟨j, hj, hjpos⟩ := hpos
          refine ⟨G.vertexEquiv ⟨j, hj⟩, ?_⟩
          simp only [wReal, Equiv.symm_apply_apply]
          exact div_pos (by exact_mod_cast hjpos) hKpos
        obtain ⟨x₀, hx₀_pos, hx₀_le⟩ := hball wReal hwReal_feas hwReal_pos
        set j₀ := (G.vertexEquiv.symm x₀).val
        have hj₀_lt : j₀ < G.distinctVertices.length := (G.vertexEquiv.symm x₀).2
        have hj₀_pos : 0 < w.getD j₀ 0 := by
          have h1 : (0 : ℝ) < ((w.getD j₀ 0 : ℕ) : ℝ) / (gkK G : ℝ) := hx₀_pos
          have h2 : (0 : ℝ) < (w.getD j₀ 0 : ℕ) := by
            by_contra hle; push Not at hle
            have : ((w.getD j₀ 0 : ℕ) : ℝ) / (gkK G : ℝ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg hle hKpos.le
            linarith
          exact_mod_cast h2
        -- Relate `miisBall2Weight G vs w j` to `∑ y ∈ metricBallFinset G.induced x 2, wReal y`.
        have hball_eq : ∀ j : Fin G.distinctVertices.length,
            (miisBall2Weight G G.distinctVertices w j.val : ℝ) / (gkK G : ℝ) =
              ∑ y ∈ metricBallFinset G.induced (G.vertexEquiv j) 2, wReal y := by
          intro j
          rw [miisBall2Weight_eq_finset]
          simp only [wReal]
          rw [← Finset.sum_div]
          congr 1
          rw [Nat.cast_sum]
          have hrew : (∑ i : Fin w.length,
              ((if dist2AdjBool G G.distinctVertices i.val j.val = true then
                w.getD i.val 0 else 0 : ℕ) : ℝ)) =
              ∑ i : Fin G.distinctVertices.length,
                if dist2AdjBool G G.distinctVertices j.val i.val = true then
                  ((w.getD i.val 0 : ℕ) : ℝ) else 0 := by
            refine Finset.sum_bij (fun i _ ↦ ⟨i.val, hw_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
              (fun k _ ↦ ⟨⟨k.val, hw_len.symm ▸ k.2⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ by rw [dist2AdjBool_comm]; split_ifs <;> simp)
          rw [hrew]
          have hfilt : (∑ i : Fin G.distinctVertices.length,
              if dist2AdjBool G G.distinctVertices j.val i.val = true then
                ((w.getD i.val 0 : ℕ) : ℝ) else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin G.distinctVertices.length ↦
                G.vertexEquiv i ∈ metricBallFinset G.induced (G.vertexEquiv j) 2),
                ((w.getD i.val 0 : ℕ) : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hiff := dist2AdjBool_eq_true_iff G j i
            by_cases h : G.vertexEquiv i ∈ metricBallFinset G.induced (G.vertexEquiv j) 2
            · simp only [h, hiff.mpr h, ↓reduceIte]
            · have hf : dist2AdjBool G G.distinctVertices j.val i.val = false := by
                cases hb : dist2AdjBool G G.distinctVertices j.val i.val
                · rfl
                · exact absurd (hiff.mp hb) h
              simp only [h, hf, Bool.false_eq_true, ↓reduceIte]
          rw [hfilt]
          refine Finset.sum_bij (fun i _ ↦ G.vertexEquiv i)
            (fun i hi ↦ (Finset.mem_filter.mp hi).2)
            (fun i₁ _ i₂ _ h ↦ G.vertexEquiv.injective h)
            (fun y hy ↦ ⟨G.vertexEquiv.symm y, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa using hy⟩, G.vertexEquiv.apply_symm_apply y⟩)
            (fun i _ ↦ by simp)
        have hball_vStar_le :
            (miisBall2Weight G G.distinctVertices w vStar : ℝ) ≤ B * (gkK G : ℝ) := by
          have hle1 : (miisBall2Weight G G.distinctVertices w vStar : ℝ) ≤
              (miisBall2Weight G G.distinctVertices w j₀ : ℝ) := by
            exact_mod_cast hv_min j₀ hj₀_lt hj₀_pos
          have hle2 : (miisBall2Weight G G.distinctVertices w j₀ : ℝ) / (gkK G : ℝ) ≤ B := by
            rw [hball_eq ⟨j₀, hj₀_lt⟩]
            simpa [j₀] using hx₀_le
          have hle3 : (miisBall2Weight G G.distinctVertices w j₀ : ℝ) ≤ B * (gkK G : ℝ) :=
            (div_le_iff₀ hKpos).mp hle2
          linarith
        -- Exact conservation `w.sum = miisBall2Weight G vs w vStar + w'.sum`.
        have hsplit : w.sum = miisBall2Weight G G.distinctVertices w vStar + w'.sum := by
          rw [list_sum_eq_finset' w, miisBall2Weight_eq_finset, list_sum_eq_finset' w']
          have hw'_len : w'.length = w.length := by simp [w']
          have hrew : (∑ i : Fin w'.length, w'.getD i.val 0) =
              ∑ i : Fin w.length,
                if dist2AdjBool G G.distinctVertices vStar i.val then 0 else w.getD i.val 0 := by
            refine Finset.sum_bij (fun i _ ↦ ⟨i.val, hw'_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
              (fun k _ ↦ ⟨⟨k.val, hw'_len.symm ▸ k.2⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ by
                have hiw : i.val < w.length := hw'_len ▸ i.2
                rw [list_getD_eq' _ _ i.2, list_getD_eq' _ _ hiw]
                simp [w'])
          rw [hrew, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dist2AdjBool_comm]
          split_ifs <;> omega
        have hsplitR :
            (w.sum : ℝ) = (miisBall2Weight G G.distinctVertices w vStar : ℝ) + (w'.sum : ℝ) := by
          exact_mod_cast hsplit
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        nlinarith
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        exact ih
  -- At `t = G.distinctVertices.length`, all remaining weights are `0`!
  have hfinal_zero : (iter G.distinctVertices.length).1.sum = 0 := by
    obtain ⟨hw_len, _, _, _, _, _, _, hprog⟩ := hinv_all G.distinctVertices.length
    have hall0 : ∀ i < G.distinctVertices.length,
        (iter G.distinctVertices.length).1.getD i 0 = 0 := by
      rcases hprog with hle | h
      · intro i hi
        have hcard0 : (Finset.univ.filter fun j : Fin G.distinctVertices.length ↦
            0 < (iter G.distinctVertices.length).1.getD j.val 0).card = 0 := by
          omega
        have hempty := Finset.card_eq_zero.mp hcard0
        by_contra hne
        have hmem : ⟨i, hi⟩ ∈ Finset.univ.filter fun j : Fin G.distinctVertices.length ↦
            0 < (iter G.distinctVertices.length).1.getD j.val 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
      · exact h
    rw [list_sum_eq_finset']
    exact Finset.sum_eq_zero fun i _ ↦ hall0 i.val (lt_of_lt_of_eq i.2 hw_len)
  have hwt_final := hwt_inv G.distinctVertices.length
  rw [hfinal_zero, Nat.cast_zero, zero_add] at hwt_final
  have hsum_primal := sum_gkPrimalWeight_eq G
  have hlen_eq : (miisApproxAlg G).length = (iter G.distinctVertices.length).2.length := by
    simp [miisApproxAlg, miisApproxIdx, iter]
  have h1 : ∑ v : {v // v ∈ G.vertices}, gkPrimalWeight G v ≤
      B * ((miisApproxAlg G).length : ℝ) := by
    rw [hsum_primal, hlen_eq, div_le_iff₀ hKpos]
    linarith
  have hfrac : fracDist2IndepNum G.induced ≤ 3 * B * ((miisApproxAlg G).length : ℝ) := by
    have hgk := fracDist2IndepNum_le_three_mul_gkPrimalWeight G
    linarith
  exact ⟨hfrac, (dist2IndepNum_le_fracDist2IndepNum G.induced).trans hfrac⟩

/-- **Theorem 3.3** (`thm:miis_approx`, full polynomial-time Turing-machine form,
`main.tex:475-477`): `miisApproxAlg` is a deterministic polynomial-time algorithm outputting a
distance-`2` independent set whose size approximates both `\alpha_2^*(G)` and `\alpha_2(G)` within
factor `3 · min(6 k₂ d², 8 k₃) = O(min(k₂ d², k₃))`. -/
theorem thm_miis_approx (G : Cslib.Complexity.Graph) {k₂ k₃ d : ℕ}
    (hk₂ : mergeWidth G.induced 2 ≤ k₂) (hk₃ : mergeWidth G.induced 3 ≤ k₃)
    (hD : HasDualityOrder G.induced d) :
    IsDist2IndepSet G.induced {v : {v // v ∈ G.vertices} | v.1 ∈ miisApproxAlg G} ∧
      fracDist2IndepNum G.induced ≤
        3 * min (6 * (k₂ : ℝ) * (d : ℝ) ^ 2) (8 * (k₃ : ℝ)) * ((miisApproxAlg G).length : ℝ) ∧
      (dist2IndepNum G.induced : ℝ) ≤
        3 * min (6 * (k₂ : ℝ) * (d : ℝ) ^ 2) (8 * (k₃ : ℝ)) * ((miisApproxAlg G).length : ℝ) := by
  let B := min (6 * (k₂ : ℝ) * (d : ℝ) ^ 2) (8 * (k₃ : ℝ))
  have hball : ∀ w' : {v // v ∈ G.vertices} → ℝ, IsFracDist2Indep G.induced w' →
      (∃ v, 0 < w' v) → ∃ x, 0 < w' x ∧ ∑ y ∈ metricBallFinset G.induced x 2, w' y ≤ B := by
    intro w' hw' hpos
    by_cases hle : 6 * (k₂ : ℝ) * (d : ℝ) ^ 2 ≤ 8 * (k₃ : ℝ)
    · obtain ⟨x, hxpos, hxle⟩ := exists_pos_ball_two_weight_le_of_mergeWidth_two hk₂ hD hw' hpos
      exact ⟨x, hxpos, hxle.trans (le_min le_rfl hle)⟩
    · obtain ⟨x, hxpos, hxle⟩ := exists_ball_two_weight_le_of_mergeWidth_three hk₃ hw' hpos
      exact ⟨x, hxpos, hxle.trans (le_min (le_of_not_ge hle) le_rfl)⟩
  obtain ⟨h1, h2⟩ := fracDist2IndepNum_le_of_ball_bound_miisApproxAlg G hball
  exact ⟨miisApproxAlg_isDist2IndepSet G, h1, h2⟩

/-- **Theorem 1.1** (`thm:main`, `main.tex:251-254`):
for every `k : ℕ`, `miisApproxAlg` is a deterministic polynomial-time constant-factor
approximation algorithm for Maximum Distance-`2` Independent Set on all graphs of radius-`2`
merge-width at most `k`, without requiring a merge sequence as input, achieving explicit factor
`18 · k · (2400 k + 40)² = O(k³)` against both `\alpha_2^*(G)` and `\alpha_2(G)`. -/
theorem thm_main (G : Cslib.Complexity.Graph) {k : ℕ} (hk : mergeWidth G.induced 2 ≤ k) :
    IsDist2IndepSet G.induced {v : {v // v ∈ G.vertices} | v.1 ∈ miisApproxAlg G} ∧
      fracDist2IndepNum G.induced ≤
        (18 * (k : ℝ) * (2400 * (k : ℝ) + 40) ^ 2) * ((miisApproxAlg G).length : ℝ) ∧
      (dist2IndepNum G.induced : ℝ) ≤
        (18 * (k : ℝ) * (2400 * (k : ℝ) + 40) ^ 2) * ((miisApproxAlg G).length : ℝ) := by
  have hk1 : mergeWidth G.induced 1 ≤ k :=
    (mergeWidth_mono_radius G.induced (by omega : 1 ≤ 2)).trans hk
  have hD : HasDualityOrder G.induced (2400 * k + 40) :=
    (hasDualityOrder_of_mergeWidth_one G.induced).mono (by omega)
  obtain ⟨h1, h2⟩ := fracDist2IndepNum_le_of_ball_bound_miisApproxAlg G
    (fun w' hw' hpos ↦ exists_pos_ball_two_weight_le_of_mergeWidth_two hk hD hw' hpos)
  have hconst : 3 * (6 * (k : ℝ) * ((2400 * k + 40 : ℕ) : ℝ) ^ 2) =
      18 * (k : ℝ) * (2400 * (k : ℝ) + 40) ^ 2 := by push_cast; ring
  rw [hconst] at h1 h2
  exact ⟨miisApproxAlg_isDist2IndepSet G, h1, h2⟩

/-- **Corollary 3.5** (full polynomial-time Turing-machine form without contraction sequence,
`main.tex:508-509`): for every graph `G` with `G.induced.twinWidth ≤ k`, the deterministic
polynomial-time algorithm `miisApproxAlg G` outputs a distance-`2` independent set achieving
approximation factor `3 · (k² + 2 k + 2) = O(k² + 1)` against both `\alpha_2^*(G)` and
`\alpha_2(G)`, without requiring a contraction sequence as input. -/
theorem cor_twinWidth_approx (G : Cslib.Complexity.Graph) {k : ℕ}
    (hG : G.induced.twinWidth ≤ k) :
    IsDist2IndepSet G.induced {v : {v // v ∈ G.vertices} | v.1 ∈ miisApproxAlg G} ∧
      fracDist2IndepNum G.induced ≤
        (3 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 2)) * ((miisApproxAlg G).length : ℝ) ∧
      (dist2IndepNum G.induced : ℝ) ≤
        (3 * ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 2)) * ((miisApproxAlg G).length : ℝ) := by
  obtain ⟨h1, h2⟩ := fracDist2IndepNum_le_of_ball_bound_miisApproxAlg G
    (fun w' hw' hpos ↦ exists_ball_two_weight_le_of_twinWidth hG hw' hpos)
  exact ⟨miisApproxAlg_isDist2IndepSet G, h1, h2⟩

end MIISAlgorithm

end Papers.arxiv_2606_31369
