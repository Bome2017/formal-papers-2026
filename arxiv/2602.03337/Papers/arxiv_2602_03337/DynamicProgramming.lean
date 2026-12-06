module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.AntemerDP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Bottom-Up Postmer and Combined Vigemin Dynamic Programming (Section 5 & Appendix A.2)

This module formalizes the genuine bottom-up postmer dynamic programming algorithm and combined
vigemin counting algorithm with exact cost instrumentation from Section 5 (`computation.tex`) and
Appendix A.2 (`appendix.tex`) of Florian Ingels, Antoine Limasset, Camille Marchet, and Mikaël
Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based minimizer*
(`arXiv:2602.03337v1`):

1. **Bottom-up postmer dynamic programming (Lemma 11)**:
   `buildPostmerTableWithCost` (`buildPostmerTable`, `postmerDPSteps`, `postmerDPCells`) fills rows
   `0 .. βmax` iteratively from `prep : PreprocessTables α m` and previously computed rows
   `0 .. β' - 1`, detecting any active $\mathbf{R}_{i,j}^< = 1$ ($m - 1 + j \le \beta'$) in the
   $2..i$ pass and allocating working alphabet buffers for $\widetilde{\mathbf{T}}_i(\cdot, \beta')$
   and $\Sigma_P(i, \beta')$ only when $m < \beta_{\max}$, proving unconditional
   `buildPostmerTable_correct` and `postmerDPSteps_le_succ`.
2. **Combined vigemin counting DP (Theorem 5.1)**:
   `dpPiCountWithCost` (`dpPiCount`, `dpPiCountSteps`, `dpPiCountCells`) computes
   `computePreprocessTablesWithCost w γ k` once, passes `prep` to both `buildAntemerTableWithCost`
   and `buildPostmerTableWithCost`, and sums over `0 .. prep.betamax`, proving unconditional
   agreement `dpPiCount_eq_piCount`.

## Main declarations

- `Papers.arxiv_2602_03337.PostmerDPTable`,
  `Papers.arxiv_2602_03337.buildPostmerTableWithCost`,
  `Papers.arxiv_2602_03337.buildPostmerTable`,
  `Papers.arxiv_2602_03337.postmerDPSteps`,
  `Papers.arxiv_2602_03337.postmerDPCells`,
  `Papers.arxiv_2602_03337.buildPostmerTable_correct`,
  `Papers.arxiv_2602_03337.postmerDPSteps_le_succ`: bottom-up postmer DP, correctness, and
  elementary step bound.
- `Papers.arxiv_2602_03337.dpPiCountWithCost`,
  `Papers.arxiv_2602_03337.dpPiCount`,
  `Papers.arxiv_2602_03337.dpPiCountSteps`,
  `Papers.arxiv_2602_03337.dpPiCountCells`,
  `Papers.arxiv_2602_03337.dpPiCountSteps_eq_of_le`,
  `Papers.arxiv_2602_03337.dpPiCountCells_eq_of_le`,
  `Papers.arxiv_2602_03337.dpPiCount_eq_piCount`: full vigemin DP algorithm and unconditional
  agreement with `piCount`.

## Source correspondence

- `computation.tex` (Section 5, lines 1–10) and
  `appendix.tex` (Appendix A.2, lines 19–27 and 36–43):
  - Lemma 11: `PostmerDPTable`, `buildPostmerTableWithCost`,
    `buildPostmerTable`, `postmerDPSteps`, `postmerDPCells`, `buildPostmerTable_correct`,
    `postmerDPSteps_le_succ`.
  - Theorem 5.1: `dpPiCountWithCost`, `dpPiCount`, `dpPiCountSteps`, `dpPiCountCells`,
    `dpPiCount_eq_piCount`.

## Formalization notes

Uses the repaired postmer recurrences from `PostmerEdgeCases.lean` and `Postmers.lean`.
-/

public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

section DynamicProgramming

variable {α : Type*} {m : ℕ}

private theorem array_getD_eq_getElem {β : Type*} (arr : Array β) (i : ℕ) (d : β)
    (hi : i < arr.size) : arr.getD i d = arr[i]'hi := by
  simp [Array.getD, hi]

/-! ### 1. Bottom-Up Postmer Dynamic Programming (Lemma 11) -/

private def intersectPostmerAux (rRow : Array Ordering) (specMasks : Array (Array Bool))
    (wIdx : Array ℕ) (m i β' : ℕ) : ℕ → Array Bool → Bool → ℕ → Array Bool × Bool × ℕ
  | 0, mask, hasLt, steps => (mask, hasLt, steps)
  | len + 1, mask, hasLt, steps =>
    let res := intersectPostmerAux rRow specMasks wIdx m i β' len mask hasLt steps
    let j := len + 2
    if decide (m - 1 + j ≤ β') then
      let entry := rRow.getD j Ordering.gt
      if entry == Ordering.lt then
        (res.1, true, res.2.2 + 1)
      else if entry == Ordering.eq then
        (intersectMaskWithInsert res.1
          (specMasks.getD (i + 2 - j) #[]) (wIdx.getD (i + 1 - j) 0),
         res.2.1, res.2.2 + res.1.size)
      else
        (res.1, res.2.1, res.2.2 + 1)
    else
      (res.1, res.2.1, res.2.2 + 1)

private theorem intersectPostmerAux_size (rRow : Array Ordering)
    (specMasks : Array (Array Bool)) (wIdx : Array ℕ) (m i β' : ℕ) :
    ∀ len (mask : Array Bool) (hasLt : Bool) (steps : ℕ),
      (intersectPostmerAux rRow specMasks wIdx m i β' len mask hasLt steps).1.size = mask.size
  | 0, _, _, _ => rfl
  | len + 1, mask, hasLt, steps => by
    simp only [intersectPostmerAux]
    split_ifs <;> simp [intersectPostmerAux_size rRow specMasks wIdx m i β' len mask hasLt steps]

private theorem intersectPostmerAux_steps_le (rRow : Array Ordering)
    (specMasks : Array (Array Bool)) (wIdx : Array ℕ) (m i β' : ℕ) :
    ∀ len (mask : Array Bool) (hasLt : Bool) (steps : ℕ), 1 ≤ mask.size →
      (intersectPostmerAux rRow specMasks wIdx m i β' len mask hasLt steps).2.2 ≤
        steps + len * mask.size
  | 0, _, _, steps, _ => by simp [intersectPostmerAux]
  | len + 1, mask, hasLt, steps, hsz => by
    have ih := intersectPostmerAux_steps_le rRow specMasks wIdx m i β' len mask hasLt steps hsz
    have hprev_sz := intersectPostmerAux_size rRow specMasks wIdx m i β' len mask hasLt steps
    simp only [intersectPostmerAux, Nat.succ_mul]
    split_ifs
    · dsimp only; omega
    · dsimp only; rw [hprev_sz]; omega
    · dsimp only; omega
    · dsimp only; omega

private theorem intersectPostmerAux_hasLt [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {i β' : ℕ} (_hi1 : 1 ≤ i) (him : i ≤ m) :
    ∀ len (_hlen : len + 1 ≤ i) (mask : Array Bool) (hasLt : Bool) (steps : ℕ),
      (intersectPostmerAux
          ((computePreprocessTables w γ k).autocorrMat[i]'(by simp; omega))
          (computePreprocessTables w γ k).specMasks
          (computePreprocessTables w γ k).wIdx m i β' len mask hasLt steps).2.1 = true ↔
        hasLt = true ∨ ∃ j ∈ Finset.Icc 2 (len + 1), m - 1 + j ≤ β' ∧ autocorrLt w γ i j = 1 := by
  intro len
  induction len with
  | zero =>
    intro _ mask hasLt steps
    simp [intersectPostmerAux]
  | succ len ih =>
    intro hlen mask hasLt steps
    set j := len + 2
    have hj2 : 2 ≤ j := by omega
    have hji : j ≤ i := by omega
    have ih' := ih (by omega) mask hasLt steps
    have hr_sz : ((computePreprocessTables w γ k).autocorrMat[i]'(by simp; omega)).size =
        m + 1 :=
      computePreprocessTables_autocorrMat_row_size w γ k (by omega)
    have hr_get : ((computePreprocessTables w γ k).autocorrMat[i]'(by simp; omega)).getD
        (len + 2) Ordering.gt = autocorr w γ i j := by
      rw [array_getD_eq_getElem _ _ _ (by omega)]
      exact computePreprocessTables_autocorrMat_get w γ k (by omega) hji him
    have hlt_eq : (((computePreprocessTables w γ k).autocorrMat[i]'(by simp; omega)).getD
        (len + 2) Ordering.gt == Ordering.lt) = decide (autocorrLt w γ i j = 1) := by
      rw [hr_get, autocorrLt_def]
      cases autocorr w γ i j <;> simp
    rw [intersectPostmerAux]
    dsimp only
    rw [hlt_eq]
    split_ifs with hmβ hlt
    · exact iff_of_true rfl
        (Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hj2, le_rfl⟩, of_decide_eq_true hmβ,
          of_decide_eq_true hlt⟩)
    · dsimp only; rw [ih']
      constructor
      · rintro (h | ⟨j', hj', h1, h2⟩)
        · exact Or.inl h
        · rw [Finset.mem_Icc] at hj'
          exact Or.inr ⟨j', Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, h1, h2⟩
      · rintro (h | ⟨j', hj', h1, h2⟩)
        · exact Or.inl h
        · rw [Finset.mem_Icc] at hj'
          by_cases hj_eq : j' = j
          · subst hj_eq; exact absurd (decide_eq_true h2) hlt
          · exact Or.inr ⟨j', Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, h1, h2⟩
    · dsimp only; rw [ih']
      constructor
      · rintro (h | ⟨j', hj', h1, h2⟩)
        · exact Or.inl h
        · rw [Finset.mem_Icc] at hj'
          exact Or.inr ⟨j', Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, h1, h2⟩
      · rintro (h | ⟨j', hj', h1, h2⟩)
        · exact Or.inl h
        · rw [Finset.mem_Icc] at hj'
          by_cases hj_eq : j' = j
          · subst hj_eq; exact absurd (decide_eq_true h2) hlt
          · exact Or.inr ⟨j', Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, h1, h2⟩
    · dsimp only; rw [ih']
      constructor
      · rintro (h | ⟨j', hj', h1, h2⟩)
        · exact Or.inl h
        · rw [Finset.mem_Icc] at hj'
          exact Or.inr ⟨j', Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, h1, h2⟩
      · rintro (h | ⟨j', hj', h1, h2⟩)
        · exact Or.inl h
        · rw [Finset.mem_Icc] at hj'
          by_cases hj_eq : j' = j
          · subst hj_eq; exact absurd (decide_eq_true h1) hmβ
          · exact Or.inr ⟨j', Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, h1, h2⟩

private theorem intersectPostmerAux_getElem [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {i β' : ℕ} (_hi1 : 1 ≤ i) (him : i ≤ m)
    (mask₀ : Array Bool) (hmask₀_sz : mask₀.size = Fintype.card α) :
    ∀ len (_hlen : len + 1 ≤ i) (hasLt : Bool) (steps : ℕ) idx (hidx : idx < Fintype.card α),
      (intersectPostmerAux
          ((computePreprocessTables w γ k).autocorrMat[i]'(by simp; omega))
          (computePreprocessTables w γ k).specMasks
          (computePreprocessTables w γ k).wIdx m i β' len mask₀ hasLt steps).1[idx]'(by
        rw [intersectPostmerAux_size, hmask₀_sz]; exact hidx) =
        (mask₀[idx]'(by omega) &&
          decide (∀ j ∈ Finset.Icc 2 (len + 1),
            if _hj : 2 ≤ j ∧ j ≤ i then
              m - 1 + j ≤ β' → autocorrEq w γ i j = 1 →
                (alphArray α)[idx]'(by simp [hidx]) ∈ insert
                  (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))
                  (specAlphabet w γ (i + 2 - j))
            else True)) := by
  set prep := computePreprocessTables w γ k
  intro len
  induction len with
  | zero =>
    intro _ hasLt steps idx hidx
    simp [intersectPostmerAux]
  | succ len ih =>
    intro hlen hasLt steps idx hidx
    set j := len + 2
    have hj2 : 2 ≤ j := by omega
    have hji : j ≤ i := by omega
    have ih' := ih (by omega) hasLt steps idx hidx
    set prev := (intersectPostmerAux (prep.autocorrMat[i]'(by simp [prep]; omega))
      prep.specMasks prep.wIdx m i β' len mask₀ hasLt steps).1
    have hprev_sz : prev.size = Fintype.card α := by rw [intersectPostmerAux_size, hmask₀_sz]
    have hIcc : Finset.Icc 2 (len + 1 + 1) = insert j (Finset.Icc 2 (len + 1)) := by
      ext x; simp [Finset.mem_Icc, j]; omega
    have hr_sz : (prep.autocorrMat[i]'(by simp [prep]; omega)).size = m + 1 :=
      computePreprocessTables_autocorrMat_row_size w γ k (by omega)
    have hr_get : ((prep.autocorrMat[i]'(by simp [prep]; omega)).getD j Ordering.gt ==
        Ordering.eq) = decide (autocorrEq w γ i j = 1) := by
      rw [array_getD_eq_getElem _ _ _ (by omega),
        computePreprocessTables_autocorrMat_get w γ k (by omega) hji him, autocorrEq_def]
      cases autocorr w γ i j <;> rfl
    have hr_lt_eq_false_of_eq : autocorrEq w γ i j = 1 →
        ((prep.autocorrMat[i]'(by simp [prep]; omega)).getD j Ordering.gt ==
          Ordering.lt) = false := by
      intro heq
      rw [array_getD_eq_getElem _ _ _ (by omega),
        computePreprocessTables_autocorrMat_get w γ k (by omega) hji him]
      rw [autocorrEq_def] at heq
      cases h : autocorr w γ i j <;> simp [h] at heq ⊢
    rw [hIcc]
    by_cases hcond : m - 1 + j ≤ β' ∧ autocorrEq w γ i j = 1
    · have hmβ_t : decide (m - 1 + (len + 2) ≤ β') = true := decide_eq_true hcond.1
      have hlt_f : ((prep.autocorrMat[i]'(by simp [prep]; omega)).getD (len + 2) Ordering.gt ==
          Ordering.lt) = false := hr_lt_eq_false_of_eq hcond.2
      have heq_t : ((prep.autocorrMat[i]'(by simp [prep]; omega)).getD (len + 2) Ordering.gt ==
          Ordering.eq) = true := by
        dsimp only [j] at hr_get; rw [hr_get]; exact decide_eq_true hcond.2
      have hs_lt : i + 2 - j < m + 2 := by omega
      have hsm_get : prep.specMasks.getD (i + 2 - j) #[] =
          prep.specMasks[i + 2 - j]'(by simp [prep, hs_lt]) :=
        array_getD_eq_getElem _ _ _ (by simp [prep, hs_lt])
      have hw_get : prep.wIdx.getD (i + 1 - j) 0 =
          alphRank (w.toList[i + 1 - j]'(by rw [vec_len w]; omega)) := by
        rw [array_getD_eq_getElem _ _ _ (by simp [prep]; omega)]
        exact computePreprocessTables_wIdx_get w γ k (by omega)
      have hstep : (intersectPostmerAux (prep.autocorrMat[i]'(by simp [prep]; omega))
          prep.specMasks prep.wIdx m i β' (len + 1) mask₀ hasLt steps).1 =
          intersectMaskWithInsert prev (prep.specMasks[i + 2 - j]'(by simp [prep, hs_lt]))
            (alphRank (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))) := by
        rw [intersectPostmerAux]; dsimp only [prev]
        simp only [hmβ_t, ↓reduceIte, hlt_f, Bool.false_eq_true, heq_t]
        dsimp only [j] at hsm_get hw_get ⊢; rw [hsm_get, hw_get]
      have hlhs : (intersectPostmerAux (prep.autocorrMat[i]'(by simp [prep]; omega))
            prep.specMasks prep.wIdx m i β' (len + 1) mask₀ hasLt steps).1[idx]'(by
              rw [intersectPostmerAux_size, hmask₀_sz]; exact hidx) =
          (intersectMaskWithInsert prev (prep.specMasks[i + 2 - j]'(by simp [prep, hs_lt]))
            (alphRank (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))))[idx]'(by
              simp [hprev_sz, hidx]) := by congr 1
      rw [hlhs, intersectMaskWithInsert_getElem _ _ _ (by omega)
          (by rw [computePreprocessTables_specMasks_row_size w γ k hs_lt]; exact hidx),
        ih', computePreprocessTables_specMasks_get w γ k hs_lt hidx]
      have heq_s : decide (idx = alphRank (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))) =
          decide ((alphArray α)[idx]'(by simp [hidx]) =
            w.toList[i + 1 - j]'(by rw [vec_len w]; omega)) := by
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        exact ⟨fun h ↦ alphRank_inj.mp ((alphRank_alphArray_getElem idx hidx).trans h),
          fun h ↦ by rw [← h, alphRank_alphArray_getElem idx hidx]⟩
      rw [heq_s]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rw [Finset.forall_mem_insert]
      simp only [hj2, hji, and_self, ↓reduceDIte, hcond.1, hcond.2, forall_const, Finset.mem_insert]
      tauto
    · have hstep : (intersectPostmerAux (prep.autocorrMat[i]'(by simp [prep]; omega))
          prep.specMasks prep.wIdx m i β' (len + 1) mask₀ hasLt steps).1 = prev := by
        rw [intersectPostmerAux]; dsimp only [prev]
        dsimp only [j] at hcond hr_get
        split_ifs with hmβ_b _ heq_b
        · rfl
        · rw [hr_get, decide_eq_true_eq] at heq_b
          exact absurd ⟨decide_eq_true_eq.mp hmβ_b, heq_b⟩ hcond
        · rfl
        · rfl
      have hlhs : (intersectPostmerAux (prep.autocorrMat[i]'(by simp [prep]; omega))
            prep.specMasks prep.wIdx m i β' (len + 1) mask₀ hasLt steps).1[idx]'(by
              rw [intersectPostmerAux_size, hmask₀_sz]; exact hidx) =
          prev[idx]'(by omega) := by congr 1
      rw [hlhs, ih']
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [Finset.forall_mem_insert]
      simp only [hj2, hji, and_self, ↓reduceDIte]
      refine ⟨?_, ?_⟩
      · rintro ⟨hm0, hall⟩
        exact ⟨hm0, fun hmβ heq ↦ absurd ⟨hmβ, heq⟩ hcond, hall⟩
      · rintro ⟨hm0, _, hall⟩
        exact ⟨hm0, hall⟩

/-- Explicit bottom-up dynamic programming table of dimensions `(βmax + 1) × (m + 1)` storing
`P_i(β')` and `P(β')` for all `0 ≤ β' ≤ βmax`. -/
@[ext]
structure PostmerDPTable (α : Type*) (m : ℕ) where
  /-- Table rows `prefixRows[β'][i] = P_i(β')` for `0 ≤ β' ≤ βmax` and `0 ≤ i ≤ m`. -/
  prefixRows : Array (Array ℕ)
  /-- Row totals `totals[β'] = P(β')` for `0 ≤ β' ≤ βmax`. -/
  totals : Array ℕ

private def stepPostmerGeneralCell (prep : PreprocessTables α m)
    (prevRows : Array (Array ℕ)) (prevTotals : Array ℕ) (β' i : ℕ) : ℕ × ℕ :=
  let sigma := prep.alph.size
  let tVec := prep.prefixVecs.getD i #[]
  let tildeT := (Array.range sigma).map fun idx ↦
    let t := tVec.getD idx 0
    if m + t ≤ β' + 1 then t else 0
  let maskInit := prep.specMasks.getD (i + 1) #[]
  let mask₀Pair : Array Bool × ℕ :=
    if m + i ≤ β' then
      (intersectMaskWithInsert maskInit (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0),
       2 * sigma)
    else (maskInit, sigma)
  let maskRes := intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
    prep.wIdx m i β' (i - 1) mask₀Pair.1 false mask₀Pair.2
  if maskRes.2.1 then
    (0, sigma + maskRes.2.2 + 1)
  else
    let part := partitionMaskByVec maskRes.1 tildeT
    let zPart := part.1 * prevTotals.getD (β' - (i + 1)) 0
    let tr := sumTransitions part.2 fun t ↦
      sumRowRange (prevRows.getD (β' + 1 - t) #[]) (i + 2 - t) m
    (zPart + tr.1, sigma + maskRes.2.2 + sigma + 2 + tr.2)

private def stepPostmerCell (prep : PreprocessTables α m)
    (prevRows : Array (Array ℕ)) (prevTotals : Array ℕ) (β' i : ℕ) : ℕ × ℕ :=
  if β' < i then (0, 1)
  else if m < i then (0, 1)
  else if i = 0 then
    if β' < m then
      ((prep.alph.size - 1) * prevTotals.getD (β' - 1) 0, 2)
    else
      (prep.specCards.getD 1 0 * prevTotals.getD (β' - 1) 0, 2)
  else if β' < m then
    if i = β' then (1, 1)
    else
      let zPart := prep.postDisjointZeroCards.getD i 0 * prevTotals.getD (β' - (i + 1)) 0
      let tr := sumTransitions (prep.postDisjointNonzeroVecs.getD i #[]) fun t ↦
        sumRowRange (prevRows.getD (β' + 1 - t) #[]) (i + 2 - t) (β' + 1 - t)
      (zPart + tr.1, 2 + tr.2)
  else if β' = m then
    if i = m then (1, 1)
    else (prep.specCards.getD (i + 1) 0 * prep.sigmaPows.getD (m - (i + 1)) 0, 2)
  else
    stepPostmerGeneralCell prep prevRows prevTotals β' i

private def buildPostmerRowsAux (prep : PreprocessTables α m) :
    ℕ → Array (Array ℕ) × Array ℕ × ℕ
  | 0 =>
    let row₀ := (Array.range (m + 1)).map fun i ↦ if i = 0 then 1 else 0
    (#[row₀], #[1], m + 2)
  | β' + 1 =>
    let prev := buildPostmerRowsAux prep β'
    let rowPair := buildRowWithSteps (m + 1)
      (stepPostmerCell prep prev.1 prev.2.1 (β' + 1))
    let totPair := sumRowRange rowPair.1 0 m
    (prev.1.push rowPair.1, prev.2.1.push totPair.1,
     prev.2.2 + rowPair.2 + totPair.2)

/-- Genuine bottom-up iterative builder for `PostmerDPTable` up to length `βmax`, returning
`(table, steps, cells)`. Working alphabet buffers (`3 * prep.alph.size` cells for `tildeT`, `mask`,
and `part.2`, reused across cells) are allocated only when `m < βmax`. -/
def buildPostmerTableWithCost (prep : PreprocessTables α m) (βmax : ℕ) :
    PostmerDPTable α m × ℕ × ℕ :=
  let res := buildPostmerRowsAux prep βmax
  let cells := (m + 2) * (βmax + 1) + (if m < βmax then 3 * prep.alph.size else 0)
  ({ prefixRows := res.1, totals := res.2.1 }, res.2.2, cells)

/-- Bottom-up `PostmerDPTable` up to `βmax` computed from `prep : PreprocessTables α m`. -/
@[expose] def buildPostmerTable (prep : PreprocessTables α m) (βmax : ℕ) : PostmerDPTable α m :=
  (buildPostmerTableWithCost prep βmax).1

/-- Elementary step count executed by `buildPostmerTableWithCost prep βmax`. -/
@[expose] def postmerDPSteps (prep : PreprocessTables α m) (βmax : ℕ) : ℕ :=
  (buildPostmerTableWithCost prep βmax).2.1

/-- Allocated cell count `(m + 2) * (βmax + 1) + (if m < βmax then 3 * prep.alph.size else 0)` of
`buildPostmerTableWithCost prep βmax`. -/
@[expose] def postmerDPCells (prep : PreprocessTables α m) (βmax : ℕ) : ℕ :=
  (buildPostmerTableWithCost prep βmax).2.2

@[simp]
theorem postmerDPCells_eq (prep : PreprocessTables α m) (βmax : ℕ) :
    postmerDPCells prep βmax =
      (m + 2) * (βmax + 1) + (if m < βmax then 3 * prep.alph.size else 0) := by rfl

private theorem buildPostmerRowsAux_fst_size (prep : PreprocessTables α m) :
    ∀ βmax : ℕ, (buildPostmerRowsAux prep βmax).1.size = βmax + 1
  | 0 => rfl
  | n + 1 => by simp [buildPostmerRowsAux, buildPostmerRowsAux_fst_size prep n]

private theorem buildPostmerRowsAux_snd_size (prep : PreprocessTables α m) :
    ∀ βmax : ℕ, (buildPostmerRowsAux prep βmax).2.1.size = βmax + 1
  | 0 => rfl
  | n + 1 => by simp [buildPostmerRowsAux, buildPostmerRowsAux_snd_size prep n]

private theorem buildPostmerRowsAux_row_size (prep : PreprocessTables α m) :
    ∀ βmax β' (hβ : β' < (buildPostmerRowsAux prep βmax).1.size),
      ((buildPostmerRowsAux prep βmax).1[β']'hβ).size = m + 1
  | 0, β', hβ => by
    have : β' = 0 := by simp [buildPostmerRowsAux] at hβ; omega
    subst this; simp [buildPostmerRowsAux]
  | n + 1, β', hβ => by
    have hs1 := buildPostmerRowsAux_fst_size prep n
    simp only [buildPostmerRowsAux] at hβ ⊢
    by_cases hlt : β' < n + 1
    · rw [Array.getElem_push_lt (by rw [hs1]; exact hlt)]
      exact buildPostmerRowsAux_row_size prep n β' (by rw [hs1]; exact hlt)
    · have heq : β' = (buildPostmerRowsAux prep n).1.size := by simp [hs1] at hβ; omega
      subst heq
      rw [Array.getElem_push_eq, buildRowWithSteps_size]

@[simp]
theorem buildPostmerTable_prefixRows_size (prep : PreprocessTables α m) (βmax : ℕ) :
    (buildPostmerTable prep βmax).prefixRows.size = βmax + 1 :=
  buildPostmerRowsAux_fst_size prep βmax

@[simp]
theorem buildPostmerTable_totals_size (prep : PreprocessTables α m) (βmax : ℕ) :
    (buildPostmerTable prep βmax).totals.size = βmax + 1 :=
  buildPostmerRowsAux_snd_size prep βmax

@[simp]
theorem buildPostmerTable_row_size (prep : PreprocessTables α m) (βmax β' : ℕ)
    (hβ : β' < (buildPostmerTable prep βmax).prefixRows.size) :
    ((buildPostmerTable prep βmax).prefixRows[β']'hβ).size = m + 1 :=
  buildPostmerRowsAux_row_size prep βmax β' hβ

private theorem postmer_general_partition_spec [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {i β' : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    let prep := computePreprocessTables w γ k
    let sigma := prep.alph.size
    let tVec := prep.prefixVecs.getD i #[]
    let tildeT := (Array.range sigma).map fun idx ↦
      let t := tVec.getD idx 0
      if m + t ≤ β' + 1 then t else 0
    let maskInit := prep.specMasks.getD (i + 1) #[]
    let mask₀ := if m + i ≤ β' then
        intersectMaskWithInsert maskInit (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0)
      else maskInit
    let steps₀ := if m + i ≤ β' then 2 * sigma else sigma
    let maskRes := intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
      prep.wIdx m i β' (i - 1) mask₀ false steps₀
    let part := partitionMaskByVec maskRes.1 tildeT
    part.1 = (postmerAlphabetZero w γ i β').card ∧
    part.2.size = (postmerAlphabetNonzero w γ i β').card ∧
    (∀ g : ℕ → ℕ, sumArrayMap part.2 g =
      ∑ a ∈ postmerAlphabetNonzero w γ i β', g (postmerNextLetterVec w γ i a β')) ∧
    (maskRes.2.1 = true ↔
      ∃ j ∈ Finset.Icc 2 i, m - 1 + j ≤ β' ∧ autocorrLt w γ i j = 1) := by
  set prep := computePreprocessTables w γ k
  have hsigma : prep.alph.size = Fintype.card α := computePreprocessTables_alph_size w γ k
  have hi1_lt : i + 1 < m + 2 := by omega
  have h1_lt : 1 < m + 2 := by omega
  have htVec_eq : prep.prefixVecs.getD i #[] = prep.prefixVecs[i]'(by simp [prep]; omega) :=
    array_getD_eq_getElem _ _ _ (by simp [prep]; omega)
  have hsm_i1 : prep.specMasks.getD (i + 1) #[] = prep.specMasks[i + 1]'(by simp [prep, hi1_lt]) :=
    array_getD_eq_getElem _ _ _ (by simp [prep, hi1_lt])
  have hsm_i1_sz : (prep.specMasks[i + 1]'(by simp [prep, hi1_lt])).size = Fintype.card α :=
    computePreprocessTables_specMasks_row_size w γ k hi1_lt
  have hsm_1 : prep.specMasks.getD 1 #[] = prep.specMasks[1]'(by simp [prep]) :=
    array_getD_eq_getElem _ _ _ (by simp [prep])
  have hsm_1_sz : (prep.specMasks[1]'(by simp [prep])).size = Fintype.card α :=
    computePreprocessTables_specMasks_row_size w γ k h1_lt
  have hrRow : prep.autocorrMat.getD i #[] = prep.autocorrMat[i]'(by simp [prep]; omega) :=
    array_getD_eq_getElem _ _ _ (by simp [prep]; omega)
  set tildeT := (Array.range prep.alph.size).map fun idx ↦
    let t := (prep.prefixVecs.getD i #[]).getD idx 0
    if m + t ≤ β' + 1 then t else 0
  have htildeT_sz : tildeT.size = Fintype.card α := by simp [tildeT, hsigma]
  have htildeT_get : ∀ idx (hidx : idx < Fintype.card α),
      tildeT[idx]'(by omega) =
        postmerNextLetterVec w γ i ((alphArray α)[idx]'(by simp [hidx])) β' := by
    intro idx hidx
    simp only [tildeT, Array.getElem_map, Array.getElem_range]
    rw [htVec_eq, array_getD_eq_getElem _ _ _ (by simp [prep, him, hidx]),
      computePreprocessTables_prefixVecs_get w γ k (by omega) hidx, postmerNextLetterVec_def]
  set mask₀ := if m + i ≤ β' then
      intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
        (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0)
    else prep.specMasks.getD (i + 1) #[]
  have hmask₀_sz : mask₀.size = Fintype.card α := by
    dsimp only [mask₀]
    split_ifs <;> simp [hsm_i1, hsm_i1_sz]
  have hmask₀_get : ∀ idx (hidx : idx < Fintype.card α),
      mask₀[idx]'(by omega) =
        decide ((alphArray α)[idx]'(by simp [hidx]) ∈ specAlphabet w γ (i + 1) ∧
          (m + i ≤ β' →
            (alphArray α)[idx]'(by simp [hidx]) ∈
              insert (w.toList[0]'(by rw [vec_len w]; omega)) (specAlphabet w γ 1))) := by
    intro idx hidx
    have hw0 : prep.wIdx.getD 0 0 = alphRank (w.toList[0]'(by rw [vec_len w]; omega)) := by
      rw [array_getD_eq_getElem _ _ _ (by simp [prep]; omega)]
      exact computePreprocessTables_wIdx_get w γ k (by omega)
    dsimp only [mask₀]
    by_cases hmiβ : m + i ≤ β'
    · simp only [hmiβ, ↓reduceIte]
      have hlhs : (intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
          (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0))[idx]'(by
            rw [intersectMaskWithInsert_size, hsm_i1, hsm_i1_sz]; exact hidx) =
          (intersectMaskWithInsert (prep.specMasks[i + 1]'(by simp [prep, hi1_lt]))
            (prep.specMasks[1]'(by simp [prep]))
            (alphRank (w.toList[0]'(by rw [vec_len w]; omega))))[idx]'(by
              rw [intersectMaskWithInsert_size, hsm_i1_sz]; exact hidx) := by
        congr 1; rw [hsm_i1, hsm_1, hw0]
      rw [hlhs, intersectMaskWithInsert_getElem _ _ _
          (by rw [hsm_i1_sz]; exact hidx)
          (by rw [hsm_1_sz]; exact hidx),
        computePreprocessTables_specMasks_get w γ k hi1_lt hidx,
        computePreprocessTables_specMasks_get w γ k h1_lt hidx]
      have heq_s : decide (idx = alphRank (w.toList[0]'(by rw [vec_len w]; omega))) =
          decide ((alphArray α)[idx]'(by simp [hidx]) =
            w.toList[0]'(by rw [vec_len w]; omega)) := by
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        exact ⟨fun h ↦ alphRank_inj.mp ((alphRank_alphArray_getElem idx hidx).trans h),
          fun h ↦ by rw [← h, alphRank_alphArray_getElem idx hidx]⟩
      rw [heq_s]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
      tauto
    · simp only [hmiβ, ↓reduceIte]
      have hlhs : (prep.specMasks.getD (i + 1) #[])[idx]'(by rw [hsm_i1, hsm_i1_sz]; exact hidx) =
          (prep.specMasks[i + 1]'(by simp [prep, hi1_lt]))[idx]'(by
            rw [hsm_i1_sz]; exact hidx) := by
        congr 1
      rw [hlhs, computePreprocessTables_specMasks_get w γ k hi1_lt hidx]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      tauto
  set steps₀ := if m + i ≤ β' then 2 * prep.alph.size else prep.alph.size
  set maskF := (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
    prep.wIdx m i β' (i - 1) mask₀ false steps₀).1
  have hmaskF_sz : maskF.size = Fintype.card α := by
    rw [intersectPostmerAux_size, hmask₀_sz]
  have hmaskF_get : ∀ idx (hidx : idx < Fintype.card α),
      maskF[idx]'(by omega) =
        decide ((alphArray α)[idx]'(by simp [hidx]) ∈ postmerAlphabet w γ i β') := by
    intro idx hidx
    have hlhs : maskF[idx]'(by omega) =
        (intersectPostmerAux (prep.autocorrMat[i]'(by simp [prep]; omega)) prep.specMasks
          prep.wIdx m i β' (i - 1) mask₀ false steps₀).1[idx]'(by
            rw [intersectPostmerAux_size, hmask₀_sz]; exact hidx) := by
      congr 1
      exact congrArg (fun r ↦ (intersectPostmerAux r prep.specMasks prep.wIdx m i β' (i - 1)
        mask₀ false steps₀).1) hrRow
    rw [hlhs, intersectPostmerAux_getElem w γ k hi1 him mask₀ hmask₀_sz (i - 1) (by omega)
        false steps₀ idx hidx, hmask₀_get idx hidx]
    have hlen : i - 1 + 1 = i := by omega
    simp_rw [hlen]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, mem_postmerAlphabet_iff w γ hi1 him β',
      Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun j hj2 hji hmβ hreq ↦ ?_⟩
      have h3j := h3 j ⟨hj2, hji⟩
      simp only [hj2, hji, and_self, ↓reduceDIte] at h3j
      exact h3j hmβ hreq
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun j ⟨hj2, hji⟩ ↦ ?_⟩
      simp only [hj2, hji, and_self, ↓reduceDIte]
      exact h3 j hj2 hji
  have hhasLt : (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
      prep.wIdx m i β' (i - 1) mask₀ false steps₀).2.1 = true ↔
      ∃ j ∈ Finset.Icc 2 i, m - 1 + j ≤ β' ∧ autocorrLt w γ i j = 1 := by
    have hlhs : (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
        prep.wIdx m i β' (i - 1) mask₀ false steps₀).2.1 =
        (intersectPostmerAux (prep.autocorrMat[i]'(by simp [prep]; omega)) prep.specMasks
          prep.wIdx m i β' (i - 1) mask₀ false steps₀).2.1 :=
      congrArg (fun r ↦ (intersectPostmerAux r prep.specMasks prep.wIdx m i β' (i - 1)
        mask₀ false steps₀).2.1) hrRow
    rw [hlhs, intersectPostmerAux_hasLt w γ k hi1 him (i - 1) (by omega) mask₀ false steps₀,
      show i - 1 + 1 = i by omega]
    simp
  obtain ⟨hp1, hp2, hp3, _⟩ := partitionMaskByVec_spec maskF tildeT
    (postmerAlphabet w γ i β') (fun a ↦ postmerNextLetterVec w γ i a β')
    hmaskF_sz htildeT_sz hmaskF_get htildeT_get
  exact ⟨hp1, hp2, hp3, hhasLt⟩

/-- Every entry of `buildPostmerTable (computePreprocessTables w γ k) βmax` unconditionally
equals the combinatorial counts `P_i(β')` and `P(β')` for all `βmax : ℕ`. -/
theorem buildPostmerTable_correct [AddCommGroup α] [Module (ZMod 2) α] [LinearOrder α]
    [Fintype α] (w γ : List.Vector α m) (k βmax : ℕ) :
    let prep := computePreprocessTables w γ k
    let tbl := buildPostmerTable prep βmax
    tbl.prefixRows.size = βmax + 1 ∧
    tbl.totals.size = βmax + 1 ∧
    (∀ β' (hβ : β' ≤ βmax),
      (tbl.prefixRows[β']'(by simp [tbl]; omega)).size = m + 1 ∧
      tbl.totals[β']'(by simp [tbl]; omega) = postmerCount w γ β' ∧
      ∀ i (hi : i ≤ m),
        (tbl.prefixRows[β']'(by simp [tbl]; omega))[i]'(by simp [tbl]; omega) =
          postmerCountPrefix w γ i β') := by
  set prep := computePreprocessTables w γ k
  have hsigma : prep.alph.size = Fintype.card α := computePreprocessTables_alph_size w γ k
  suffices hmain : ∀ n : ℕ, ∀ β' (hβ : β' ≤ n),
      (buildPostmerTable prep n).totals[β']'(by simp; omega) = postmerCount w γ β' ∧
      ∀ i (hi : i ≤ m),
        ((buildPostmerTable prep n).prefixRows[β']'(by simp; omega))[i]'(by simp; omega) =
          postmerCountPrefix w γ i β' by
    refine ⟨by simp, by simp, fun β' hβ ↦ ⟨by simp, (hmain βmax β' hβ).1,
      (hmain βmax β' hβ).2⟩⟩
  intro n
  induction n with
  | zero =>
    intro β' hβ
    have hβ0 : β' = 0 := by omega
    subst hβ0
    refine ⟨by simp [buildPostmerTable, buildPostmerTableWithCost, buildPostmerRowsAux],
      fun i _ ↦ ?_⟩
    simp only [buildPostmerTable, buildPostmerTableWithCost, buildPostmerRowsAux,
      Array.getElem_singleton, Array.getElem_map, Array.getElem_range]
    cases i with
    | zero => simp [postmerCountPrefix_zero_zero]
    | succ i' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (postmerCountPrefix_eq_zero_of_lt w γ (Nat.succ_pos i')).symm
  | succ n ih =>
    intro β' hβ
    have hs1 := buildPostmerRowsAux_fst_size prep n
    have hs2 := buildPostmerRowsAux_snd_size prep n
    by_cases hlt : β' ≤ n
    · have hpush_tot : (buildPostmerTable prep (n + 1)).totals[β']'(by simp; omega) =
          (buildPostmerTable prep n).totals[β']'(by simp; omega) := by
        simp only [buildPostmerTable, buildPostmerTableWithCost, buildPostmerRowsAux]
        exact Array.getElem_push_lt (by rw [hs2]; omega)
      have hpush_row : (buildPostmerTable prep (n + 1)).prefixRows[β']'(by simp; omega) =
          (buildPostmerTable prep n).prefixRows[β']'(by simp; omega) := by
        simp only [buildPostmerTable, buildPostmerTableWithCost, buildPostmerRowsAux]
        exact Array.getElem_push_lt (by rw [hs1]; omega)
      refine ⟨hpush_tot.trans (ih β' hlt).1, fun i hi ↦ ?_⟩
      have hcell : ((buildPostmerTable prep (n + 1)).prefixRows[β']'(by simp; omega))[i]'(by
            simp; omega) =
          ((buildPostmerTable prep n).prefixRows[β']'(by simp; omega))[i]'(by simp; omega) := by
        congr 1
      exact hcell.trans ((ih β' hlt).2 i hi)
    · have heq : β' = n + 1 := by omega
      subst heq
      set prev := buildPostmerRowsAux prep n
      set rowPair := buildRowWithSteps (m + 1) (stepPostmerCell prep prev.1 prev.2.1 (n + 1))
      have hcells : ∀ i (hi : i ≤ m),
          rowPair.1[i]'(by rw [buildRowWithSteps_size]; omega) =
            postmerCountPrefix w γ i (n + 1) := by
        intro i hi
        rw [buildRowWithSteps_getElem _ _ i (by omega)]
        have hnot_mi : ¬ (m < i) := by omega
        simp only [stepPostmerCell, hnot_mi, ↓reduceIte]
        split_ifs with hlt_i hi0 hsm1 hsm2 heq1 hm_eq heq2
        · exact (postmerCountPrefix_eq_zero_of_lt w γ hlt_i).symm
        · subst hi0
          have htot : prev.2.1.getD n 0 = postmerCount w γ n := by
            rw [array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs2]; omega)]
            exact (ih n le_rfl).1
          simp only [Nat.add_sub_cancel]
          rw [hsigma, htot]
          exact (postmerCountPrefix_small_zero w γ (Nat.succ_pos n) hsm1).symm
        · subst hi0
          have hsc : prep.specCards.getD 1 0 = (specAlphabet w γ 1).card := by
            rw [array_getD_eq_getElem _ _ _ (by simp [prep])]
            exact computePreprocessTables_specCards_get w γ k (by omega)
          have htot : prev.2.1.getD n 0 = postmerCount w γ n := by
            rw [array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs2]; omega)]
            exact (ih n le_rfl).1
          simp only [Nat.add_sub_cancel]
          rw [hsc, htot]
          rcases eq_or_lt_of_le (by omega : m ≤ n + 1) with hm_eq' | hmβ'
          · by_cases hm0 : m = 0
            · subst hm0
              simp only [specAlphabet_succ_m, Finset.card_univ, postmerCountPrefix_zero_of_m_zero]
              rw [postmerCount_of_lt w γ (by omega), pow_succ']
            · have hm_lt : 0 < m := Nat.pos_of_ne_zero hm0
              have hm_sub : n = m - 1 := by omega
              rw [← hm_eq', postmerCountPrefix_m w γ hm_lt, hm_sub,
                postmerCount_of_lt w γ (by omega)]
          · exact (postmerCountPrefix_zero_of_m_lt w γ hmβ').symm
        · subst heq1
          exact (postmerCountPrefix_small_self w γ hsm2).symm
        · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          have him_lt : i < m := by omega
          have hiβ : i < n + 1 := by omega
          obtain ⟨hz_eq, _, hnz_sum, _⟩ :=
            computePreprocessTables_postDisjoint_spec w γ k hi1 him_lt
          have hzc : prep.postDisjointZeroCards.getD i 0 =
              (postmerDisjointAlphabetZero w γ i).card := by
            rw [array_getD_eq_getElem _ _ _ (by simp [prep, him_lt])]; exact hz_eq
          have hztot : prev.2.1.getD (n + 1 - (i + 1)) 0 = postmerCount w γ (n + 1 - (i + 1)) := by
            rw [array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs2]; omega)]
            exact (ih (n + 1 - (i + 1)) (by omega)).1
          have hnz_get : prep.postDisjointNonzeroVecs.getD i #[] =
              prep.postDisjointNonzeroVecs[i]'(by simp [prep, him_lt]) :=
            array_getD_eq_getElem _ _ _ (by simp [prep, him_lt])
          dsimp only
          rw [hzc, hztot, (sumTransitions_eq _ _).1, hnz_get, hnz_sum,
            postmerCountPrefix_small w γ hi1 hiβ hsm2]
          congr 1
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hTne : prefixLetterVec w γ i a ≠ 0 := (Finset.mem_filter.mp ha).2
          have h2 : 2 ≤ prefixLetterVec w γ i a :=
            two_le_prefixLetterVec_of_ne_zero w γ hi1 (le_of_lt him_lt) a hTne
          have hle_T : prefixLetterVec w γ i a ≤ i + 1 :=
            prefixLetterVec_le w γ hi1 (le_of_lt him_lt) a
          have hrIdx_le : n + 1 + 1 - prefixLetterVec w γ i a ≤ n := by omega
          set rIdx := n + 1 + 1 - prefixLetterVec w γ i a
          have hrow_prev : prev.1.getD rIdx #[] =
              prev.1[rIdx]'(by dsimp only [prev]; rw [hs1]; omega) :=
            array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs1]; omega)
          rw [hrow_prev, sumRowRange_fst]
          refine Finset.sum_congr rfl fun i' hi' ↦ ?_
          rw [Finset.mem_Icc] at hi'
          have hprev_r_sz : (prev.1[rIdx]'(by dsimp only [prev]; rw [hs1]; omega)).size = m + 1 :=
            buildPostmerRowsAux_row_size prep n rIdx _
          rw [array_getD_eq_getElem _ _ _ (by omega)]
          exact (ih rIdx hrIdx_le).2 i' (by omega)
        · subst hm_eq heq2
          exact (postmerCountPrefix_m_self w γ).symm
        · have him_lt : i < m := by omega
          have hsc : prep.specCards.getD (i + 1) 0 = (specAlphabet w γ (i + 1)).card := by
            rw [array_getD_eq_getElem _ _ _ (by simp [prep]; omega)]
            exact computePreprocessTables_specCards_get w γ k (by omega)
          have hsp : prep.sigmaPows.getD (m - (i + 1)) 0 = (Fintype.card α) ^ (m - (i + 1)) := by
            rw [array_getD_eq_getElem _ _ _ (by simp [prep])]
            exact computePreprocessTables_sigmaPows_get w γ k (by omega)
          rw [hsc, hsp, hm_eq]
          exact (postmerCountPrefix_m w γ him_lt).symm
        · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          have hmβ : m < n + 1 := by omega
          obtain ⟨hpz, _, hpnz_sum, hlt_iff⟩ :=
            postmer_general_partition_spec w γ k hi1 hi (β' := n + 1)
          simp only [stepPostmerGeneralCell]
          have hmask₀_fst : (if m + i ≤ n + 1 then
              (intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
                (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0), 2 * prep.alph.size)
            else (prep.specMasks.getD (i + 1) #[], prep.alph.size)).1 =
            if m + i ≤ n + 1 then
              intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
                (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0)
            else prep.specMasks.getD (i + 1) #[] := by split_ifs <;> rfl
          have hmask₀_snd : (if m + i ≤ n + 1 then
              (intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
                (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0), 2 * prep.alph.size)
            else (prep.specMasks.getD (i + 1) #[], prep.alph.size)).2 =
            if m + i ≤ n + 1 then 2 * prep.alph.size else prep.alph.size := by split_ifs <;> rfl
          dsimp only at hpz hpnz_sum hlt_iff ⊢
          rw [hmask₀_fst, hmask₀_snd]
          by_cases hlt_act : (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
              prep.wIdx m i (n + 1) (i - 1)
              (if m + i ≤ n + 1 then
                intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
                  (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0)
               else prep.specMasks.getD (i + 1) #[]) false
              (if m + i ≤ n + 1 then 2 * prep.alph.size else prep.alph.size)).2.1 = true
          · simp only [hlt_act, ↓reduceIte]
            obtain ⟨j, hj_mem, hmβ_j, hlt_j⟩ := hlt_iff.mp hlt_act
            rw [Finset.mem_Icc] at hj_mem
            exact (postmerCountPrefix_eq_zero_of_autocorrLt w γ hj_mem.1 hj_mem.2 hi hlt_j
              (by omega)).symm
          · have hlt_false : (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
                prep.wIdx m i (n + 1) (i - 1)
                (if m + i ≤ n + 1 then
                  intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
                    (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0)
                 else prep.specMasks.getD (i + 1) #[]) false
                (if m + i ≤ n + 1 then 2 * prep.alph.size else prep.alph.size)).2.1 = false :=
              Bool.eq_false_iff.mpr hlt_act
            have hno_lt : ∀ j : ℕ, 2 ≤ j → j ≤ i → m - 1 + j ≤ n + 1 →
                autocorrLt w γ i j ≠ 1 := fun j hj2 hji hmβ_j hlt_j ↦
              hlt_act (hlt_iff.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj2, hji⟩, hmβ_j, hlt_j⟩)
            simp only [hlt_false, Bool.false_eq_true, ↓reduceIte]
            rw [hpz, (sumTransitions_eq _ _).1, hpnz_sum]
            have hztot : prev.2.1.getD (n + 1 - (i + 1)) 0 =
                postmerCount w γ (n + 1 - (i + 1)) := by
              rw [array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs2]; omega)]
              exact (ih (n + 1 - (i + 1)) (by omega)).1
            rw [hztot, postmerCountPrefix_general_of_no_autocorrLt w γ hi1 hi hmβ hno_lt]
            congr 1
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have hTne : postmerNextLetterVec w γ i a (n + 1) ≠ 0 := (Finset.mem_filter.mp ha).2
            have hspec := postmerNextLetterVec_ne_zero_spec w γ hi1 hi a (n + 1) hTne
            have h2 : 2 ≤ postmerNextLetterVec w γ i a (n + 1) := hspec.2.1
            have hle_T : m + postmerNextLetterVec w γ i a (n + 1) ≤ n + 1 + 1 := hspec.2.2.2
            have hrIdx_le : n + 1 + 1 - postmerNextLetterVec w γ i a (n + 1) ≤ n := by omega
            set rIdx := n + 1 + 1 - postmerNextLetterVec w γ i a (n + 1)
            have hrow_prev : prev.1.getD rIdx #[] =
                prev.1[rIdx]'(by dsimp only [prev]; rw [hs1]; omega) :=
              array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs1]; omega)
            rw [hrow_prev, sumRowRange_fst]
            refine Finset.sum_congr rfl fun i' hi' ↦ ?_
            rw [Finset.mem_Icc] at hi'
            have hprev_r_sz : (prev.1[rIdx]'(by dsimp only [prev]; rw [hs1]; omega)).size = m + 1 :=
              buildPostmerRowsAux_row_size prep n rIdx _
            rw [array_getD_eq_getElem _ _ _ (by omega)]
            exact (ih rIdx hrIdx_le).2 i' hi'.2
      have htot_eq : (buildPostmerTable prep (n + 1)).totals[n + 1]'(by simp) =
          postmerCount w γ (n + 1) := by
        have hidx : (prev.2.1.push (sumRowRange rowPair.1 0 m).1)[n + 1]'(by simp [prev, hs2]) =
            (prev.2.1.push (sumRowRange rowPair.1 0 m).1)[prev.2.1.size]'(by simp) := by
          congr 1; exact hs2.symm
        have hpush : (buildPostmerTable prep (n + 1)).totals[n + 1]'(by simp) =
            (sumRowRange rowPair.1 0 m).1 := by
          simpa [buildPostmerTable, buildPostmerTableWithCost, buildPostmerRowsAux, prev, rowPair]
            using hidx.trans Array.getElem_push_eq
        rw [hpush, sumRowRange_fst, postmerCount_eq_sum w γ (n + 1)]
        have hIcc_range : Finset.Icc 0 m = Finset.range (m + 1) := by
          ext x; simp [Finset.mem_Icc, Finset.mem_range]
        rw [hIcc_range]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [array_getD_eq_getElem _ _ _ (by rw [buildRowWithSteps_size]; exact hi)]
        exact hcells i (by omega)
      refine ⟨htot_eq, fun i hi ↦ ?_⟩
      have hrow_eq : (buildPostmerTable prep (n + 1)).prefixRows[n + 1]'(by simp) = rowPair.1 := by
        have hidx : (prev.1.push rowPair.1)[n + 1]'(by simp [prev, hs1]) =
            (prev.1.push rowPair.1)[prev.1.size]'(by simp) := by congr 1; exact hs1.symm
        simpa [buildPostmerTable, buildPostmerTableWithCost, buildPostmerRowsAux, prev, rowPair]
          using hidx.trans Array.getElem_push_eq
      have hcell : ((buildPostmerTable prep (n + 1)).prefixRows[n + 1]'(by simp))[i]'(by
            simp; omega) =
          rowPair.1[i]'(by rw [buildRowWithSteps_size]; omega) := by congr 1
      exact hcell.trans (hcells i hi)

private theorem postmer_row_arith {sigma m : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ sigma) :
    (m + 1) * (9 * (sigma * m)) + ((m + 1) + 1) ≤ 22 * (sigma * m ^ 2) := by
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  have hm_sq : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
  have h1 : 2 ≤ 2 * (sigma * m ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_pos hs hm2)
  have h2 : m ≤ sigma * m ^ 2 := le_trans hm_sq (Nat.le_mul_of_pos_left _ hs)
  have hsm : 9 * (sigma * m) ≤ 9 * (sigma * m ^ 2) :=
    Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left sigma hm_sq)
  calc
    (m + 1) * (9 * (sigma * m)) + ((m + 1) + 1)
        = 9 * (sigma * m ^ 2) + 9 * (sigma * m) + m + 2 := by ring
    _ ≤ 9 * (sigma * m ^ 2) + 9 * (sigma * m ^ 2) + sigma * m ^ 2 + 2 * (sigma * m ^ 2) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hsm) h2) h1
    _ = 21 * (sigma * m ^ 2) := by ring
    _ ≤ 22 * (sigma * m ^ 2) := Nat.mul_le_mul_right _ (by omega)

/-- Universal step bound on `postmerDPSteps` for all `1 ≤ m` and all `βmax : ℕ`. -/
theorem postmerDPSteps_le_succ [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) (βmax : ℕ) :
    postmerDPSteps (computePreprocessTables w γ k) βmax ≤
      22 * (Fintype.card α * m ^ 2 * (βmax + 1)) := by
  set prep := computePreprocessTables w γ k
  have hs : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨0⟩
  have hsigma : prep.alph.size = Fintype.card α := computePreprocessTables_alph_size w γ k
  rw [postmerDPSteps, buildPostmerTableWithCost]
  dsimp only
  induction βmax with
  | zero =>
    simp only [buildPostmerRowsAux, zero_add, mul_one]
    have h1 : 2 ≤ 2 * (Fintype.card α * m ^ 2) :=
      Nat.mul_le_mul_left 2 (Nat.mul_pos hs (Nat.one_le_pow 2 m hm))
    have h2 : m ≤ Fintype.card α * m ^ 2 :=
      le_trans (Nat.le_self_pow (by omega) m) (Nat.le_mul_of_pos_left _ hs)
    omega
  | succ n ih =>
    simp only [buildPostmerRowsAux]
    have hcell_le : ∀ i < m + 1,
        (stepPostmerCell prep (buildPostmerRowsAux prep n).1
          (buildPostmerRowsAux prep n).2.1 (n + 1) i).2 ≤ 9 * (Fintype.card α * m) := by
      intro i hi
      have hbase : 1 ≤ Fintype.card α * m := Nat.mul_pos hs hm
      have hs_le : Fintype.card α ≤ Fintype.card α * m := Nat.le_mul_of_pos_right _ hm
      have hnot_mi : ¬ (m < i) := by omega
      simp only [stepPostmerCell, hnot_mi, ↓reduceIte]
      split_ifs with hlt hi0 hsm1 hsm2 heq1 hm_eq heq2
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only
        have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have him_lt : i < m := by omega
        have hnz_get : prep.postDisjointNonzeroVecs.getD i #[] =
            prep.postDisjointNonzeroVecs[i]'(by simp [prep, him_lt]) :=
          array_getD_eq_getElem _ _ _ (by simp [prep, him_lt])
        obtain ⟨_, hnz_sz, _, _⟩ := computePreprocessTables_postDisjoint_spec w γ k hi1 him_lt
        rw [(sumTransitions_eq _ _).2, hnz_get]
        have htr : sumArrayMap (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him_lt]))
            (fun t ↦ (sumRowRange
              ((buildPostmerRowsAux prep n).1.getD (n + 1 + 1 - t) #[]) (i + 2 - t)
              (n + 1 + 1 - t)).2) ≤ 2 * (Fintype.card α * m) := by
          have htr0 : sumArrayMap (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him_lt]))
              (fun t ↦ (sumRowRange
                ((buildPostmerRowsAux prep n).1.getD (n + 1 + 1 - t) #[]) (i + 2 - t)
                (n + 1 + 1 - t)).2) ≤ Fintype.card α * (2 * m) := by
            refine le_trans (sumArrayMap_le_mul _ _ (2 * m) fun pos _ ↦ ?_) ?_
            · have hsnd := sumRowRange_snd_le
                ((buildPostmerRowsAux prep n).1.getD (n + 1 + 1 -
                  (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him_lt]))[pos]) #[])
                (i + 2 - (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him_lt]))[pos])
                (n + 1 + 1 - (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him_lt]))[pos])
              omega
            · rw [hnz_sz]
              exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
          have hmul_eq : Fintype.card α * (2 * m) = 2 * (Fintype.card α * m) := by ring
          omega
        omega
      · dsimp only; omega
      · dsimp only; omega
      · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have him : i ≤ m := by omega
        simp only [stepPostmerGeneralCell, hsigma]
        set mask₀ := if m + i ≤ n + 1 then
            intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
              (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0)
          else prep.specMasks.getD (i + 1) #[]
        set steps₀ := if m + i ≤ n + 1 then 2 * Fintype.card α else Fintype.card α
        have hmask₀_fst : (if m + i ≤ n + 1 then
            (intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
              (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0), 2 * Fintype.card α)
          else (prep.specMasks.getD (i + 1) #[], Fintype.card α)).1 = mask₀ := by
          dsimp only [mask₀]; split_ifs <;> rfl
        have hmask₀_snd : (if m + i ≤ n + 1 then
            (intersectMaskWithInsert (prep.specMasks.getD (i + 1) #[])
              (prep.specMasks.getD 1 #[]) (prep.wIdx.getD 0 0), 2 * Fintype.card α)
          else (prep.specMasks.getD (i + 1) #[], Fintype.card α)).2 = steps₀ := by
          dsimp only [steps₀]; split_ifs <;> rfl
        rw [hmask₀_fst, hmask₀_snd]
        have hi1_lt : i + 1 < m + 2 := by omega
        have hsm_i1_sz : (prep.specMasks[i + 1]'(by simp [prep, hi1_lt])).size =
            Fintype.card α := computePreprocessTables_specMasks_row_size w γ k hi1_lt
        have hm₀_sz : mask₀.size = Fintype.card α := by
          dsimp only [mask₀]; split_ifs <;>
            simp [array_getD_eq_getElem prep.specMasks (i + 1) #[] (by simp [prep, hi1_lt]),
              hsm_i1_sz]
        have hst0 : steps₀ ≤ 2 * Fintype.card α := by dsimp only [steps₀]; split_ifs <;> omega
        have hmask_st := intersectPostmerAux_steps_le
          (prep.autocorrMat.getD i #[]) prep.specMasks prep.wIdx m i (n + 1) (i - 1)
          mask₀ false steps₀ (by rw [hm₀_sz]; exact hs)
        rw [hm₀_sz] at hmask_st
        have hmask_le : (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
            prep.wIdx m i (n + 1) (i - 1) mask₀ false steps₀).2.2 ≤
            2 * (Fintype.card α * m) := by
          have hi_mul : (i - 1) * Fintype.card α ≤ (m - 1) * Fintype.card α :=
            Nat.mul_le_mul_right _ (by omega)
          have h1 : 2 + (m - 1) = m + 1 := by omega
          calc
            _ ≤ steps₀ + (i - 1) * Fintype.card α := hmask_st
            _ ≤ 2 * Fintype.card α + (m - 1) * Fintype.card α := Nat.add_le_add hst0 hi_mul
            _ = (2 + (m - 1)) * Fintype.card α := by ring
            _ = (m + 1) * Fintype.card α := by rw [h1]
            _ = Fintype.card α * m + Fintype.card α := by ring
            _ ≤ 2 * (Fintype.card α * m) := by omega
        by_cases hlt_act : (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
            prep.wIdx m i (n + 1) (i - 1) mask₀ false steps₀).2.1 = true
        · simp only [hlt_act, ↓reduceIte]; omega
        · have hlt_false : (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks
              prep.wIdx m i (n + 1) (i - 1) mask₀ false steps₀).2.1 = false :=
            Bool.eq_false_iff.mpr hlt_act
          simp only [hlt_false, Bool.false_eq_true, ↓reduceIte]
          rw [(sumTransitions_eq _ _).2]
          obtain ⟨_, hp_sz, _, _⟩ := postmer_general_partition_spec w γ k hi1 him (β' := n + 1)
          dsimp only at hp_sz ⊢
          rw [hsigma] at hp_sz
          set nzArr := (partitionMaskByVec
            (intersectPostmerAux (prep.autocorrMat.getD i #[]) prep.specMasks prep.wIdx m i
              (n + 1) (i - 1) mask₀ false steps₀).1
            ((Array.range (Fintype.card α)).map fun idx ↦
              if m + (prep.prefixVecs.getD i #[]).getD idx 0 ≤ n + 1 + 1 then
                (prep.prefixVecs.getD i #[]).getD idx 0
              else 0)).2
          have hnz_le : nzArr.size ≤ Fintype.card α := by
            rw [show nzArr.size = (postmerAlphabetNonzero w γ i (n + 1)).card from hp_sz]
            exact Finset.card_le_univ _
          have htr : sumArrayMap nzArr
              (fun t ↦ (sumRowRange
                ((buildPostmerRowsAux prep n).1.getD (n + 1 + 1 - t) #[]) (i + 2 - t) m).2) ≤
              3 * (Fintype.card α * m) := by
            have htr0 : sumArrayMap nzArr
                (fun t ↦ (sumRowRange
                  ((buildPostmerRowsAux prep n).1.getD (n + 1 + 1 - t) #[]) (i + 2 - t) m).2) ≤
                Fintype.card α * (3 * m) := by
              refine le_trans (sumArrayMap_le_mul nzArr _ (3 * m) fun pos _ ↦ ?_)
                (Nat.mul_le_mul_right _ hnz_le)
              have hsnd := sumRowRange_snd_le
                ((buildPostmerRowsAux prep n).1.getD (n + 1 + 1 - nzArr[pos]) #[])
                (i + 2 - nzArr[pos]) m
              omega
            have hmul_eq : Fintype.card α * (3 * m) = 3 * (Fintype.card α * m) := by ring
            omega
          omega
    have hrow_st := buildRowWithSteps_steps_le (m + 1) (9 * (Fintype.card α * m))
      (stepPostmerCell prep (buildPostmerRowsAux prep n).1
        (buildPostmerRowsAux prep n).2.1 (n + 1)) hcell_le
    have htot_st := sumRowRange_snd_le
      (buildRowWithSteps (m + 1)
        (stepPostmerCell prep (buildPostmerRowsAux prep n).1
          (buildPostmerRowsAux prep n).2.1 (n + 1))).1 0 m
    have harith := postmer_row_arith hm hs
    have hmul : 22 * (Fintype.card α * m ^ 2 * (n + 1 + 1)) =
        22 * (Fintype.card α * m ^ 2 * (n + 1)) + 22 * (Fintype.card α * m ^ 2) := by ring
    rw [hmul]
    omega

/-! ### 2. Combined Vigemin Counting DP (Theorem 5.1) -/

/-- Complete bottom-up dynamic programming computation of $\pi_k^\gamma(w)$, returning
`(count, totalSteps, totalCells)`. Computes `computePreprocessTablesWithCost w γ k` once and passes
the concrete `PreprocessTables` to both `buildAntemerTableWithCost` and
`buildPostmerTableWithCost`. -/
def dpPiCountWithCost [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) : ℕ × ℕ × ℕ :=
  if m ≤ k then
    let prepRes := computePreprocessTablesWithCost w γ k
    let prep := prepRes.1
    let antRes := buildAntemerTableWithCost prep (k - m)
    let postRes := buildPostmerTableWithCost prep (m + prep.betamax)
    let ans := sumArrayMap (Array.range (prep.betamax + 1)) fun β ↦
      antRes.1.totals.getD (k - m - β) 0 *
        (postRes.1.prefixRows.getD (β + m) #[]).getD m 0
    let totalSteps := prepRes.2.1 + antRes.2.1 + postRes.2.1 + (prep.betamax + 1)
    let totalCells := prepRes.2.2 + antRes.2.2 + postRes.2.2
    (ans, totalSteps, totalCells)
  else (0, 1, 1)

/-- Bottom-up dynamic programming count `dpPiCount k γ w` extracted from `dpPiCountWithCost`. -/
def dpPiCount [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) : ℕ :=
  (dpPiCountWithCost k γ w).1

/-- Total elementary steps executed by `dpPiCountWithCost k γ w`. -/
def dpPiCountSteps [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) : ℕ :=
  (dpPiCountWithCost k γ w).2.1

/-- Total memory cells allocated by `dpPiCountWithCost k γ w`. -/
def dpPiCountCells [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) : ℕ :=
  (dpPiCountWithCost k γ w).2.2

/-- Exact decomposition of `dpPiCountSteps k γ w` into preprocessing, antemer DP, postmer DP, and
summation steps when `m ≤ k`. -/
theorem dpPiCountSteps_eq_of_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) (hmk : m ≤ k) :
    dpPiCountSteps k γ w =
      preprocessSteps w γ k +
      antemerDPSteps (computePreprocessTables w γ k) (k - m) +
      postmerDPSteps (computePreprocessTables w γ k) (m + betaMax w γ k) +
      (betaMax w γ k + 1) := by
  rw [dpPiCountSteps, dpPiCountWithCost]
  simp only [hmk, ↓reduceIte]
  rw [← computePreprocessTables_betamax w γ k]
  rfl

/-- Exact decomposition of `dpPiCountCells k γ w` into preprocessing, antemer DP, and postmer DP
cells when `m ≤ k`. -/
theorem dpPiCountCells_eq_of_le [AddCommGroup α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) (hmk : m ≤ k) :
    dpPiCountCells k γ w =
      preprocessCells w γ k +
      antemerDPCells (computePreprocessTables w γ k) (k - m) +
      postmerDPCells (computePreprocessTables w γ k) (m + betaMax w γ k) := by
  rw [dpPiCountCells, dpPiCountWithCost]
  simp only [hmk, ↓reduceIte]
  rw [← computePreprocessTables_betamax w γ k]
  rfl

/-- Unconditional agreement `dpPiCount k γ w = piCount k γ w` for all `k, m : ℕ` and all
`γ, w : List.Vector α m`. -/
theorem dpPiCount_eq_piCount [AddCommGroup α] [Module (ZMod 2) α] [LinearOrder α]
    [Fintype α] (k : ℕ) (γ w : List.Vector α m) :
    dpPiCount k γ w = piCount k γ w := by
  rw [dpPiCount, dpPiCountWithCost]
  by_cases hmk : m ≤ k
  · simp only [hmk, ↓reduceIte]
    set prep := computePreprocessTables w γ k
    have hbmax_eq : prep.betamax = betaMax w γ k := computePreprocessTables_betamax w γ k
    have hmap : Array.range (prep.betamax + 1) = (Array.range (prep.betamax + 1)).map id := by simp
    change sumArrayMap (Array.range (prep.betamax + 1)) (fun β ↦
      (buildAntemerTable prep (k - m)).totals.getD (k - m - β) 0 *
        ((buildPostmerTable prep (m + prep.betamax)).prefixRows.getD (β + m) #[]).getD m 0) =
      piCount k γ w
    rw [hmap, sumArrayMap_range_map, hbmax_eq]
    have hsum_eq :
        (∑ β ∈ Finset.range (betaMax w γ k + 1),
          (buildAntemerTable prep (k - m)).totals.getD (k - m - (id β)) 0 *
            ((buildPostmerTable prep (m + betaMax w γ k)).prefixRows.getD (id β + m) #[]).getD
              m 0) =
        ∑ β ∈ Finset.range (betaMax w γ k + 1),
          antemerCount w γ (k - m - β) * postmerCountPrefix w γ m (β + m) := by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [Finset.mem_range] at hβ
      dsimp only [id]
      have htot_get : (buildAntemerTable prep (k - m)).totals.getD (k - m - β) 0 =
          antemerCount w γ (k - m - β) := by
        rw [array_getD_eq_getElem _ _ _ (by simp)]
        exact buildAntemerTable_totals_eq w γ k (k - m) (k - m - β) (by omega)
      have hpost_corr := buildPostmerTable_correct w γ k (m + betaMax w γ k)
      have hpr1 : (buildPostmerTable prep (m + betaMax w γ k)).prefixRows.getD (β + m) #[] =
          (buildPostmerTable prep (m + betaMax w γ k)).prefixRows[β + m]'(by simp; omega) :=
        array_getD_eq_getElem _ _ _ (by simp; omega)
      have hpr2 : ((buildPostmerTable prep (m + betaMax w γ k)).prefixRows[β + m]'(by
          simp; omega)).getD m 0 = postmerCountPrefix w γ m (β + m) := by
        rw [array_getD_eq_getElem _ _ _ (by simp)]
        exact (hpost_corr.2.2 (β + m) (by omega)).2.2 m le_rfl
      rw [htot_get, hpr1, hpr2]
    rw [hsum_eq]
    by_cases hm : 1 ≤ m
    · exact (piCount_eq_sum_betaMax k hmk γ w).symm
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [piCount_of_m_zero k γ w]
      have hbmax0 : betaMax w γ k = k := by rw [betaMax_def]; simp
      rw [hbmax0, Finset.sum_range_succ]
      have hzero : ∑ x ∈ Finset.range k,
          antemerCount w γ (k - 0 - x) * postmerCountPrefix w γ 0 (x + 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [antemerCount_eq_zero_of_m_zero w γ (by omega), zero_mul]
      rw [hzero, zero_add, Nat.sub_zero, Nat.sub_self, antemerCount_zero, one_mul, Nat.add_zero]
      exact postmerCountPrefix_zero_of_m_zero w γ k
  · simp only [hmk, ↓reduceIte]
    exact (piCount_eq_zero_of_lt k (by omega) γ w).symm

end DynamicProgramming

end Papers.arxiv_2602_03337
