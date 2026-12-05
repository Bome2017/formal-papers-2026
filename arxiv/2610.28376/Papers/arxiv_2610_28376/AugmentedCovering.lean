module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.MacroStages

/-!
# Augmented Dyadic Coverings and Shifted Step Replay on $\mathbb{R}$

This module constructs the finite outer dummy-chain augmentations `augState M k` (extending
`realConstrState k` up to outer dyadic level `M + 4`) and the step-choice shifting machinery
`shiftChoice` used to replay the micro-step construction up to macro stage `stageEnd M` in
Subsection 4.8 (`sec:extend`, `thm:Lason-counterex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».leftSeg`, `Papers.«arxiv-2610.28376».rightSeg`: finite outer
  dyadic dummy chains of length `d` starting at level `a`.
- `Papers.«arxiv-2610.28376».augState`, `Papers.«arxiv-2610.28376».augState_g`,
  `Papers.«arxiv-2610.28376».augState_S`, `Papers.«arxiv-2610.28376».augState_endpoints`,
  `Papers.«arxiv-2610.28376».augState_S_step`: augmented covering states up to `stageEnd M` and
  their step transition equations.
- `Papers.«arxiv-2610.28376».shiftChoice`, `Papers.«arxiv-2610.28376».shiftChoice_nextFun`,
  `Papers.«arxiv-2610.28376».shiftChoice_nextList`: lifting a `StepChoice` into an outer-padded
  covering.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsection 4.8 (`sec:extend`,
  `thm:Lason-counterex`).

-/

public section

namespace Papers.arxiv_2610_28376

/-! ### Finite outer dummy chains (`leftSeg`, `rightSeg`) -/

/-- Left dyadic dummy chain `[leftDummy (a + d - 1), ..., leftDummy a]` of length `d`. -/
def leftSeg (a : ℕ) : ℕ → List SquareArea
  | 0 => []
  | d + 1 => leftDummy (a + d) :: leftSeg a d

/-- Right dyadic dummy chain `[rightDummy a, ..., rightDummy (a + d - 1)]` of length `d`. -/
def rightSeg (a : ℕ) : ℕ → List SquareArea
  | 0 => []
  | d + 1 => rightSeg a d ++ [rightDummy (a + d)]

@[simp]
theorem leftSeg_zero (a : ℕ) : leftSeg a 0 = [] := by rfl

@[simp]
theorem rightSeg_zero (a : ℕ) : rightSeg a 0 = [] := by rfl

theorem leftSeg_succ (a d : ℕ) : leftSeg a (d + 1) = leftDummy (a + d) :: leftSeg a d := by rfl

theorem rightSeg_succ (a d : ℕ) :
    rightSeg a (d + 1) = rightSeg a d ++ [rightDummy (a + d)] := by
  rfl

@[simp]
theorem leftSeg_length (a d : ℕ) : (leftSeg a d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [leftSeg_succ, ih]

@[simp]
theorem rightSeg_length (a d : ℕ) : (rightSeg a d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [rightSeg_succ, ih]

theorem leftSeg_succ_inner (a d : ℕ) :
    leftSeg (a + 1) d ++ [leftDummy a] = leftSeg a (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [leftSeg_succ, List.cons_append, ih]
    rw [show a + 1 + d = a + (d + 1) by omega]

theorem rightSeg_succ_inner (a d : ℕ) :
    [rightDummy a] ++ rightSeg (a + 1) d = rightSeg a (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [rightSeg_succ, ← List.append_assoc, ih]
    rw [show a + 1 + d = a + (d + 1) by omega]

theorem leftSeg_exists_getElem :
    ∀ {a d j : ℕ}, a ≤ j → j < a + d →
      ∃ q : ℕ, ∃ hq : q < (leftSeg a d).length, (leftSeg a d)[q]'hq = leftDummy j
  | _, 0, _, haj, hlt => by omega
  | a, d + 1, j, haj, hlt => by
    rcases eq_or_lt_of_le (show j ≤ a + d by omega) with rfl | hlt'
    · exact ⟨0, by simp [leftSeg_succ], rfl⟩
    · obtain ⟨q, hq, hEq⟩ := leftSeg_exists_getElem (a := a) (d := d) haj hlt'
      exact ⟨q + 1, by rw [leftSeg_succ, List.length_cons]; exact Nat.succ_lt_succ hq,
        by simpa [leftSeg_succ] using hEq⟩

theorem rightSeg_exists_getElem :
    ∀ {a d j : ℕ}, a ≤ j → j < a + d →
      ∃ q : ℕ, ∃ hq : q < (rightSeg a d).length, (rightSeg a d)[q]'hq = rightDummy j
  | _, 0, _, haj, hlt => by omega
  | a, d + 1, j, haj, hlt => by
    rcases eq_or_lt_of_le (show j ≤ a + d by omega) with rfl | hlt'
    · refine ⟨(rightSeg a d).length, by simp [rightSeg_succ], ?_⟩
      simp [rightSeg_succ]
    · obtain ⟨q, hq, hEq⟩ := rightSeg_exists_getElem (a := a) (d := d) haj hlt'
      refine ⟨q, ?_, ?_⟩
      · rw [rightSeg_succ, List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt hq
      · simp only [rightSeg_succ]
        rw [List.getElem_append_left hq, hEq]

/-! ### Augmented covering states `augState` up to outer level `M + 4` -/

private structure LayerState (k j : ℕ) : Type where
  st : ConstrState k
  hfirst : st.S[0]'(by have := st.hlen; omega) = leftDummy j
  hlast : st.S[st.S.length - 1]'(by have := st.hlen; omega) = rightDummy j
  hout : ∀ t : ℝ, t ≤ -(2 : ℝ) ^ (j - 1) + 1 ∨ (2 : ℝ) ^ (j - 1) - 1 ≤ t →
    st.g t = dyadicBaseColouring t

private noncomputable def layerNext {k j : ℕ} (hj : 1 ≤ j) (ls : LayerState k j) :
    LayerState k (j + 1) :=
  have hq : (1 : ℝ) / 4 * deltaSeq k ≤ 1 := by have := deltaSeq_le_one k; linarith
  have hL_wit : (leftDummy (j + 1)).ValidWit ls.st.g (deltaSeq k / 4) :=
    (leftDummy_validWit_of_eqOn (by omega) fun t ht ↦ ls.hout t (Or.inl (by
      simpa only [show j + 1 - 2 = j - 1 by omega] using ht))).mono
      (by linarith [deltaSeq_pos k]) (by linarith)
  have hR_wit : (rightDummy (j + 1)).ValidWit ls.st.g (deltaSeq k / 4) :=
    (rightDummy_validWit_of_eqOn (by omega) fun t ht ↦ ls.hout t (Or.inr (by
      simpa only [show j + 1 - 2 = j - 1 by omega] using ht))).mono
      (by linarith [deltaSeq_pos k]) (by linarith)
  have hL_free : OverlapFree (leftDummy (j + 1)) (ls.st.S[0]'(by have := ls.st.hlen; omega)) := by
    rw [ls.hfirst]; exact overlapFree_leftDummy hj
  have hR_free : OverlapFree (ls.st.S[ls.st.S.length - 1]'(by have := ls.st.hlen; omega))
      (rightDummy (j + 1)) := by
    rw [ls.hlast]; exact overlapFree_rightDummy hj
  { st := expandConstrState ls.st (leftDummy (j + 1)) (rightDummy (j + 1))
      hL_wit hR_wit (leftDummy_kind _) (rightDummy_kind _) hL_free hR_free
    hfirst := by simp
    hlast := by simp
    hout := fun t ht ↦ by
      rw [expandConstrState_g]
      have hpow : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (j + 1 - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      refine ls.hout t ?_
      rcases ht with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith) }

private noncomputable def layerInit (k : ℕ) : LayerState k (stageOf k + 4) where
  st := realConstrState k
  hfirst := (realConstrState_endpoints k).1
  hlast := (realConstrState_endpoints k).2
  hout := fun t ht ↦ by
    have ht' : t ≤ -(2 : ℝ) ^ (stageOf k + 3) + 1 ∨ (2 : ℝ) ^ (stageOf k + 3) - 1 ≤ t := by
      simpa only [show stageOf k + 4 - 1 = stageOf k + 3 by omega] using ht
    rw [← realConstrFun_def k]
    exact realConstrFun_eqOn_outside k ht'

private noncomputable def layerIter (k : ℕ) : (d : ℕ) → LayerState k (stageOf k + 4 + d)
  | 0 => layerInit k
  | d + 1 => layerNext (j := stageOf k + 4 + d) (by omega) (layerIter k d)

private lemma layerIter_g (k d : ℕ) : (layerIter k d).st.g = realConstrFun k := by
  induction d with
  | zero => simp only [layerIter, layerInit]; exact (realConstrFun_def k).symm
  | succ d ih =>
    change (layerNext (j := stageOf k + 4 + d) (by omega) (layerIter k d)).st.g = realConstrFun k
    simp only [layerNext, expandConstrState_g]
    exact ih

private lemma layerIter_S (k d : ℕ) :
    (layerIter k d).st.S =
      leftSeg (stageOf k + 5) d ++ (realConstrState k).S ++ rightSeg (stageOf k + 5) d := by
  induction d with
  | zero => simp [layerIter, layerInit]
  | succ d ih =>
    change (layerNext (j := stageOf k + 4 + d) (by omega) (layerIter k d)).st.S = _
    simp only [layerNext, expandConstrState_S, ih, leftSeg_succ, rightSeg_succ]
    rw [show stageOf k + 4 + d + 1 = stageOf k + 5 + d by omega]
    simp only [List.cons_append, List.append_assoc]

/-- Augmented `ConstrState k` obtained by wrapping `realConstrState k` symmetrically with outer
dyadic dummy intervals up to level `M + 4`. -/
noncomputable def augState (M k : ℕ) (_hk : stageOf k ≤ M) : ConstrState k :=
  (layerIter k (M - stageOf k)).st

theorem augState_g (M k : ℕ) (hk : stageOf k ≤ M) :
    (augState M k hk).g = realConstrFun k :=
  layerIter_g k (M - stageOf k)

theorem augState_S (M k : ℕ) (hk : stageOf k ≤ M) :
    (augState M k hk).S =
      leftSeg (stageOf k + 5) (M - stageOf k) ++ (realConstrState k).S ++
        rightSeg (stageOf k + 5) (M - stageOf k) :=
  layerIter_S k (M - stageOf k)

theorem augState_endpoints (M k : ℕ) (hk : stageOf k ≤ M) :
    (augState M k hk).S[0]'(by have := (augState M k hk).hlen; omega) = leftDummy (M + 4) ∧
      (augState M k hk).S[(augState M k hk).S.length - 1]'(by
        have := (augState M k hk).hlen; omega) = rightDummy (M + 4) := by
  have hidx : stageOf k + 4 + (M - stageOf k) = M + 4 := by omega
  exact ⟨(layerIter k (M - stageOf k)).hfirst.trans (congrArg leftDummy hidx),
    (layerIter k (M - stageOf k)).hlast.trans (congrArg rightDummy hidx)⟩

theorem stageOf_lt_of_lt_stageEnd {k M : ℕ} (hk : k < stageEnd M) : stageOf k < M := by
  by_contra hle
  push Not at hle
  have h1 : stageEnd M ≤ stageEnd (stageOf k) := stageEnd_strictMono.monotone hle
  have h2 : stageEnd (stageOf k) ≤ k := stageEnd_stageOf_le k
  omega

theorem stageOf_le_of_le_stageEnd {k M : ℕ} (hk : k ≤ stageEnd M) : stageOf k ≤ M := by
  by_contra hlt
  push Not at hlt
  have h1 : stageEnd (M + 1) ≤ stageEnd (stageOf k) := stageEnd_strictMono.monotone (by omega)
  have h2 : stageEnd (stageOf k) ≤ k := stageEnd_stageOf_le k
  have h3 : stageEnd M < stageEnd (M + 1) := stageEnd_lt_succ M
  omega

theorem stageOf_zero_le (M : ℕ) : stageOf 0 ≤ M := by
  rw [stageOf_zero]
  exact Nat.zero_le M

theorem augState_S_step {M k : ℕ} (hk_lt : k < stageEnd M) (hk1 : stageOf (k + 1) ≤ M) :
    (augState M (k + 1) hk1).S =
      leftSeg (stageOf k + 5) (M - stageOf k) ++ (stepConstrState k (realConstrState k)).S ++
        rightSeg (stageOf k + 5) (M - stageOf k) := by
  have hm_lt : stageOf k < M := stageOf_lt_of_lt_stageEnd hk_lt
  have hle : k + 1 ≤ stageEnd (stageOf k + 1) := lt_stageEnd_stageOf_succ k
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [augState_S, stageOf_succ_lt hlt, realConstrState_S_succ_lt hlt]
  · rw [augState_S, stageOf_succ_eq heq, realConstrState_S_succ_eq heq]
    have hdiff : M - (stageOf k + 1) + 1 = M - stageOf k := by omega
    simp only [List.cons_append, List.append_assoc]
    rw [show stageOf k + 1 + 5 = stageOf k + 5 + 1 by omega]
    calc leftSeg (stageOf k + 5 + 1) (M - (stageOf k + 1)) ++
          leftDummy (stageOf k + 5) ::
            ((stepConstrState k (realConstrState k)).S ++
              (rightDummy (stageOf k + 5) :: rightSeg (stageOf k + 5 + 1) (M - (stageOf k + 1))))
        = (leftSeg (stageOf k + 5 + 1) (M - (stageOf k + 1)) ++ [leftDummy (stageOf k + 5)]) ++
            ((stepConstrState k (realConstrState k)).S ++
              ([rightDummy (stageOf k + 5)] ++
                rightSeg (stageOf k + 5 + 1) (M - (stageOf k + 1)))) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
      _ = leftSeg (stageOf k + 5) (M - (stageOf k + 1) + 1) ++
            ((stepConstrState k (realConstrState k)).S ++
              rightSeg (stageOf k + 5) (M - (stageOf k + 1) + 1)) := by
          rw [leftSeg_succ_inner, rightSeg_succ_inner]
      _ = leftSeg (stageOf k + 5) (M - stageOf k) ++
            ((stepConstrState k (realConstrState k)).S ++
              rightSeg (stageOf k + 5) (M - stageOf k)) := by
          rw [hdiff]

/-! ### Shifted step choices (`replaceAt3_append_mid`, `shiftChoice`) -/

theorem replaceAt3_append_mid (L S R : List SquareArea) {j : ℕ} (hj : j < S.length)
    (J1 J2 J3 : SquareArea) :
    replaceAt3 (L ++ S ++ R) (L.length + j) J1 J2 J3 =
      L ++ replaceAt3 S j J1 J2 J3 ++ R := by
  have hj1 : j + 1 ≤ S.length := by omega
  have htake : (L ++ (S ++ R)).take (L.length + j) = L ++ S.take j := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.take_append, show j - S.length = 0 by omega, List.take_zero, List.append_nil]
  have hdrop : (L ++ (S ++ R)).drop (L.length + j + 1) = S.drop (j + 1) ++ R := by
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      show L.length + j + 1 - L.length = j + 1 by omega, List.drop_append,
      show j + 1 - S.length = 0 by omega, List.drop_zero]
  rw [replaceAt3_def, List.append_assoc L S R, htake, hdrop, replaceAt3_def]
  simp only [List.append_assoc]

theorem getElem_append_mid (L S R : List SquareArea) {S' : List SquareArea}
    (hS : S' = L ++ S ++ R) {i : ℕ} (hi : i < S.length) :
    S'[L.length + i]'(by rw [hS]; simp only [List.length_append]; omega) = S[i]'hi := by
  subst hS
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

/-- Lift a `StepChoice S` into a wrapped covering `S' = L ++ S ++ R`. -/
def shiftChoice (L R : List SquareArea) {S S' : List SquareArea}
    (hS : S' = L ++ S ++ R) : StepChoice S → StepChoice S'
  | .typeA j hj1 hj_lt hk hL hR =>
      .typeA (L.length + j) (by omega) (by rw [hS]; simp only [List.length_append]; omega)
        (by rw [getElem_append_mid L S R hS (by omega)]; exact hk)
        (by
          have h0 : S'[L.length + j - 1]'(by rw [hS]; simp only [List.length_append]; omega) =
              S[j - 1]'(by omega) := by
            have hidx : L.length + j - 1 = L.length + (j - 1) := by omega
            have h' := getElem_append_mid L S R hS (i := j - 1) (by omega)
            simpa only [hidx] using h'
          rw [h0, getElem_append_mid L S R hS (by omega)]
          exact hL)
        (by
          have h2 : S'[L.length + j + 1]'(by rw [hS]; simp only [List.length_append]; omega) =
              S[j + 1]'hj_lt := by
            have hidx : L.length + j + 1 = L.length + (j + 1) := by omega
            have h' := getElem_append_mid L S R hS (i := j + 1) hj_lt
            simpa only [hidx] using h'
          rw [getElem_append_mid L S R hS (by omega), h2]
          exact hR)
  | .typeBl j hj1 hj_lt r hk =>
      .typeBl (L.length + j) (by omega) (by rw [hS]; simp only [List.length_append]; omega) r
        (by rw [getElem_append_mid L S R hS (by omega)]; exact hk)
  | .typeBr j hj1 hj_lt r hk =>
      .typeBr (L.length + j) (by omega) (by rw [hS]; simp only [List.length_append]; omega) r
        (by rw [getElem_append_mid L S R hS (by omega)]; exact hk)

theorem shiftChoice_nextFun {k : ℕ} {st st' : ConstrState k} (L R : List SquareArea)
    (hg : st'.g = st.g) (hS : st'.S = L ++ st.S ++ R) (c : StepChoice st.S) :
    (shiftChoice L R hS c).nextFun st' = c.nextFun st := by
  cases c with
  | typeA j hj1 hj_lt hk hL hR =>
    simp only [shiftChoice, StepChoice.nextFun_typeA, hg]
    rw [getElem_append_mid L st.S R hS (by omega)]
  | typeBl j hj1 hj_lt r hk =>
    simp only [shiftChoice, StepChoice.nextFun_typeBl, hg]
    rw [getElem_append_mid L st.S R hS (by omega)]
  | typeBr j hj1 hj_lt r hk =>
    simp only [shiftChoice, StepChoice.nextFun_typeBr, hg]
    rw [getElem_append_mid L st.S R hS (by omega)]

theorem shiftChoice_nextList (k : ℕ) {S S' : List SquareArea} (L R : List SquareArea)
    (hS : S' = L ++ S ++ R) (c : StepChoice S) :
    (shiftChoice L R hS c).nextList k = L ++ c.nextList k ++ R := by
  cases c with
  | typeA j hj1 hj_lt hk hL hR =>
    simp only [shiftChoice, StepChoice.nextList_typeA]
    rw [getElem_append_mid L S R hS (by omega), hS, replaceAt3_append_mid L S R (by omega)]
  | typeBl j hj1 hj_lt r hk =>
    simp only [shiftChoice, StepChoice.nextList_typeBl]
    rw [getElem_append_mid L S R hS (by omega), hS, replaceAt3_append_mid L S R (by omega)]
  | typeBr j hj1 hj_lt r hk =>
    simp only [shiftChoice, StepChoice.nextList_typeBr]
    rw [getElem_append_mid L S R hS (by omega), hS, replaceAt3_append_mid L S R (by omega)]

end Papers.arxiv_2610_28376
