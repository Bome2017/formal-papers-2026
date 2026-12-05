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

public import Papers.arxiv_2610_28376.StepChoice

/-!
# Queue-Driven Covering Construction State Machine

This module defines the queue-driven step selector (`PlannedStep`, `chooseStep`), transition
`stepConstrState`, and iterated state sequence `stepConstrSeq`, together with single-step
$d_{\mathbb{R}}$, endpoint, outside-congruence, `interiorMaxLen` monotonicity, abelian-square
containment propagation, and queue-transition `countBig` lemmas under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».PlannedStep`, `Papers.«arxiv-2610.28376».chooseStep`:
  planned next step preserving `ConstrPlanInv`.
- `Papers.«arxiv-2610.28376».stepConstrState`, `Papers.«arxiv-2610.28376».stepConstrSeq`:
  single-step and iterated covering state transitions.
- `Papers.«arxiv-2610.28376».stepConstrState_distReal`,
  `Papers.«arxiv-2610.28376».stepConstrState_endpoints`,
  `Papers.«arxiv-2610.28376».stepConstrState_congr_outside`,
  `Papers.«arxiv-2610.28376».stepConstrState_congr_outside_margin`,
  `Papers.«arxiv-2610.28376».stepConstrState_interiorMaxLen_mono`,
  `Papers.«arxiv-2610.28376».stepConstrState_step_abelianSquare`: single-step properties.
- `Papers.«arxiv-2610.28376».stepConstrState_readyTypeA`,
  `Papers.«arxiv-2610.28376».stepConstrState_afterLeft`,
  `Papers.«arxiv-2610.28376».stepConstrState_chooseLongest`: queue-transition and `countBig`
  decrement specifications.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsections 4.6–4.8
  (`def:constr-0-1`, `lem:well-def`, `lem:sas-get-small`, `thm:constr-0-1-works`, `sec:extend`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### Queue-driven step selection (`PlannedStep`, `chooseStep`) -/

/-- Planned step pairing a `StepChoice` with the updated queue plan and its invariant. -/
structure PlannedStep (k : ℕ) (st : ConstrState k) : Type where
  /-- Single-step modification choice for `st`. -/
  choice : StepChoice st.S
  /-- Updated queue plan for the next construction state. -/
  plan' : ConstrPlan
  /-- Validity invariant of `plan'` relative to the updated covering. -/
  hplan' : ConstrPlanInv (choice.nextList k) plan'

theorem admissiblePair_overlapFree_of_not_overlaps {I₁ I₂ : SquareArea}
    (hp : AdmissiblePair I₁ I₂) (hn : ¬ Overlaps I₁ I₂) : OverlapFree I₁ I₂ := by
  rcases (admissiblePair_def _ _).mp hp with hf | ha
  · exact hf
  · exact absurd ha.overlaps hn

private noncomputable def chooseReadyTypeA (k : ℕ) (st : ConstrState k) (j : ℕ)
    (hinv : ConstrPlanInv st.S (.readyTypeA j)) : PlannedStep k st :=
  have hinv' := (constrPlanInv_readyTypeA_iff st.S j).mp hinv
  have hj1 : 1 ≤ j := hinv'.1
  have hj_lt : j + 1 < st.S.length := hinv'.2.1
  have hrest := hinv'.2.2 hj1 hj_lt
  ⟨.typeA j hj1 hj_lt hrest.1 hrest.2.1 hrest.2.2, .chooseLongest,
    constrPlanInv_chooseLongest _⟩

private noncomputable def chooseAfterLeft (k : ℕ) (st : ConstrState k) (j : ℕ)
    (hinv : ConstrPlanInv st.S (.afterLeft j)) : PlannedStep k st :=
  have hdb := step_delta_bounds k st
  have hδ_pos := hdb.1
  have hδ_lmin := hdb.2.2.2
  have hinv' := (constrPlanInv_afterLeft_iff st.S j).mp hinv
  have hj1 : 1 ≤ j := hinv'.1
  have hj_lt : j + 1 < st.S.length := hinv'.2.1
  have hrest := hinv'.2.2 hj1 hj_lt
  have hk : (st.S[j]'(by omega)).kind = .typeA := hrest.1
  have hL : OverlapFree (st.S[j - 1]'(by omega)) (st.S[j]'(by omega)) := hrest.2
  @dite _ (Overlaps (st.S[j]'(by omega)) (st.S[j + 1]'hj_lt)) (Classical.propDecidable _)
    (fun hoR ↦
      have hex := st.hS.exists_typeBr_of_overlaps_typeA_right hj_lt hk hoR
      have hj2 : j + 2 < st.S.length := hex.1
      let r := hex.2.choose
      have hkR : (st.S[j + 1]'hj_lt).kind = .typeBr r := hex.2.choose_spec
      have hrem := rem_uncover_right st.hS hj1 hj2 hk hkR hδ_pos hδ_lmin
      have hs_j := hrem.2.1
      have hfreeR := hrem.2.2.1
      have hfreeL := hrem.2.2.2
      { choice := .typeBr (j + 1) (by omega) hj2 r hkR
        plan' := .readyTypeA j
        hplan' := by
          rw [constrPlanInv_readyTypeA_iff]
          refine ⟨hj1, by rw [StepChoice.nextList_typeBr, replaceAt3_length (by omega)]; omega,
            fun _ _ ↦ ⟨?_, ?_, ?_⟩⟩
          · simpa [StepChoice.nextList_typeBr, hs_j] using hk
          · simpa [StepChoice.nextList_typeBr] using hfreeL hL
          · simpa [StepChoice.nextList_typeBr] using hfreeR })
    (fun hoR ↦
      have hR := admissiblePair_overlapFree_of_not_overlaps (st.hS.pair j hj_lt) hoR
      ⟨.typeA j hj1 hj_lt hk hL hR, .chooseLongest, constrPlanInv_chooseLongest _⟩)

private noncomputable def chooseLongestTypeA (k : ℕ) (st : ConstrState k)
    (j : ℕ) (hj1 : 1 ≤ j) (hj_lt : j + 1 < st.S.length)
    (hk : (st.S[j]'(by omega)).kind = .typeA) : PlannedStep k st :=
  have hdb := step_delta_bounds k st
  have hδ_pos := hdb.1
  have hδ_lmin := hdb.2.2.2
  @dite _ (Overlaps (st.S[j - 1]'(by omega)) (st.S[j]'(by omega))) (Classical.propDecidable _)
    (fun hoL ↦
      have hex := st.hS.exists_typeBl_of_overlaps_typeA_left hj1 (by omega) hk hoL
      have hj2 : 2 ≤ j := hex.1
      let r := hex.2.choose
      have hkL : (st.S[j - 1]'(by omega)).kind = .typeBl r := hex.2.choose_spec
      have hrem := rem_uncover_left st.hS hj2 hj_lt hk hkL hδ_pos hδ_lmin
      have hs_j2 := hrem.2.1
      have hfreeL := hrem.2.2.1
      { choice := .typeBl (j - 1) (by omega) (by omega) r hkL
        plan' := .afterLeft (j + 2)
        hplan' := by
          rw [constrPlanInv_afterLeft_iff]
          refine ⟨by omega, by rw [StepChoice.nextList_typeBl, replaceAt3_length (by omega)]; omega,
            fun _ _ ↦ ⟨?_, ?_⟩⟩
          · simpa [StepChoice.nextList_typeBl, hs_j2] using hk
          · simpa [StepChoice.nextList_typeBl, show j + 2 - 1 = j + 1 by omega] using hfreeL })
    (fun hoL ↦
      have hL : OverlapFree (st.S[j - 1]'(by omega)) (st.S[j]'(by omega)) :=
        admissiblePair_overlapFree_of_not_overlaps
          (by simpa [show j - 1 + 1 = j by omega] using st.hS.pair (j - 1) (by omega)) hoL
      @dite _ (Overlaps (st.S[j]'(by omega)) (st.S[j + 1]'hj_lt)) (Classical.propDecidable _)
        (fun hoR ↦
          have hex := st.hS.exists_typeBr_of_overlaps_typeA_right hj_lt hk hoR
          have hj2 : j + 2 < st.S.length := hex.1
          let r := hex.2.choose
          have hkR : (st.S[j + 1]'hj_lt).kind = .typeBr r := hex.2.choose_spec
          have hrem := rem_uncover_right st.hS hj1 hj2 hk hkR hδ_pos hδ_lmin
          have hs_j := hrem.2.1
          have hfreeR := hrem.2.2.1
          have hfreeL := hrem.2.2.2
          { choice := .typeBr (j + 1) (by omega) hj2 r hkR
            plan' := .readyTypeA j
            hplan' := by
              rw [constrPlanInv_readyTypeA_iff]
              refine ⟨hj1,
                by rw [StepChoice.nextList_typeBr, replaceAt3_length (by omega)]; omega,
                fun _ _ ↦ ⟨?_, ?_, ?_⟩⟩
              · simpa [StepChoice.nextList_typeBr, hs_j] using hk
              · simpa [StepChoice.nextList_typeBr] using hfreeL hL
              · simpa [StepChoice.nextList_typeBr] using hfreeR })
        (fun hoR ↦
          have hR := admissiblePair_overlapFree_of_not_overlaps (st.hS.pair j hj_lt) hoR
          ⟨.typeA j hj1 hj_lt hk hL hR, .chooseLongest, constrPlanInv_chooseLongest _⟩))

private noncomputable def chooseLongestKind (k : ℕ) (st : ConstrState k)
    (j : ℕ) (hj1 : 1 ≤ j) (hj_lt : j + 1 < st.S.length) :
    (t : SquareAreaKind) → (st.S[j]'(by omega)).kind = t → PlannedStep k st
  | .typeBl r, hk => ⟨.typeBl j hj1 hj_lt r hk, .chooseLongest, constrPlanInv_chooseLongest _⟩
  | .typeBr r, hk => ⟨.typeBr j hj1 hj_lt r hk, .chooseLongest, constrPlanInv_chooseLongest _⟩
  | .typeA, hk => chooseLongestTypeA k st j hj1 hj_lt hk

private noncomputable def chooseLongestStep (k : ℕ) (st : ConstrState k) : PlannedStep k st :=
  let j := longestInteriorIdx st.S st.hlen
  chooseLongestKind k st j (longestInteriorIdx_ge st.S st.hlen)
    (longestInteriorIdx_lt st.S st.hlen)
    (st.S[j]'(by have := longestInteriorIdx_lt st.S st.hlen; omega)).kind rfl

private noncomputable def chooseStepAux (k : ℕ) (st : ConstrState k) :
    (p : ConstrPlan) → ConstrPlanInv st.S p → PlannedStep k st
  | .readyTypeA j, hinv => chooseReadyTypeA k st j hinv
  | .afterLeft j, hinv => chooseAfterLeft k st j hinv
  | .chooseLongest, _ => chooseLongestStep k st

/-- Queue-driven step selection for `stepConstrState`. -/
noncomputable def chooseStep (k : ℕ) (st : ConstrState k) : PlannedStep k st :=
  chooseStepAux k st st.plan st.hplan

/-! ### Covering state transitions (`stepConstrState`, `stepConstrSeq`) -/

/-- Package a `PlannedStep` into the successor `ConstrState (k + 1)`. -/
noncomputable def stepOfPlanned (k : ℕ) (st : ConstrState k) (ps : PlannedStep k st) :
    ConstrState (k + 1) where
  g := ps.choice.nextFun st
  S := ps.choice.nextList k
  plan := ps.plan'
  hg := ps.choice.nextFun_measurable st
  hlen := by rw [ps.choice.nextList_length]; have := st.hlen; omega
  hS := ps.choice.nextList_admissible st
  hwit := (ps.choice.nextList_validWit_and_lmin st).1
  hlmin := (ps.choice.nextList_validWit_and_lmin st).2
  hplan := ps.hplan'

/-- Single step of the queue-driven covering construction. -/
noncomputable def stepConstrState (k : ℕ) (st : ConstrState k) : ConstrState (k + 1) :=
  stepOfPlanned k st (chooseStep k st)

/-- Iterated sequence of covering states starting at `(k0, st0)`. -/
noncomputable def stepConstrSeq (k0 : ℕ) (st0 : ConstrState k0) :
    ∀ n : ℕ, ConstrState (k0 + n)
  | 0 => st0
  | n + 1 => stepConstrState (k0 + n) (stepConstrSeq k0 st0 n)

@[simp]
theorem stepConstrSeq_zero (k0 : ℕ) (st0 : ConstrState k0) :
    stepConstrSeq k0 st0 0 = st0 := by
  rfl

@[simp]
theorem stepConstrSeq_succ (k0 : ℕ) (st0 : ConstrState k0) (n : ℕ) :
    stepConstrSeq k0 st0 (n + 1) = stepConstrState (k0 + n) (stepConstrSeq k0 st0 n) := by
  rfl

theorem stepConstrState_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂) (st : ConstrState k₁) :
    stepConstrState k₂ (hk ▸ st) = (congrArg (· + 1) hk) ▸ stepConstrState k₁ st := by
  subst hk; rfl

theorem stepConstrState_g (k : ℕ) (st : ConstrState k) :
    (stepConstrState k st).g = (chooseStep k st).choice.nextFun st := by
  rfl

theorem stepConstrState_S (k : ℕ) (st : ConstrState k) :
    (stepConstrState k st).S = (chooseStep k st).choice.nextList k := by
  rfl

/-! ### Single-step properties and queue transitions -/

/-- Disagreement distance $d_{\mathbb{R}}(f_{k+1}, f_k) \le \delta_{k+1}$ for one step. -/
theorem stepConstrState_distReal (k : ℕ) (st : ConstrState k) :
    distReal (stepConstrState k st).g st.g ≤ ENNReal.ofReal (deltaSeq (k + 1)) :=
  (chooseStep k st).choice.nextFun_distReal st

/-- First and last dummy square areas are preserved by `stepConstrState`. -/
theorem stepConstrState_endpoints (k : ℕ) (st : ConstrState k) :
    (stepConstrState k st).S[0]'(by have := (stepConstrState k st).hlen; omega) =
        st.S[0]'(by have := st.hlen; omega) ∧
      (stepConstrState k st).S[(stepConstrState k st).S.length - 1]'(by
          have := (stepConstrState k st).hlen; omega) =
        st.S[st.S.length - 1]'(by have := st.hlen; omega) :=
  (chooseStep k st).choice.nextList_endpoints st

/-- `stepConstrState` leaves the colouring unchanged up to margin $\Delta_{k+1}$ past the outer
boundaries $S_0.y$ and $S_{\mathrm{last}}.x$. -/
theorem stepConstrState_congr_outside_margin (k : ℕ) (st : ConstrState k) {t : ℝ}
    (ht : t < (st.S[0]'(by have := st.hlen; omega)).y + deltaTail (k + 1) ∨
      (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x - deltaTail (k + 1) ≤ t) :
    (stepConstrState k st).g t = st.g t :=
  (chooseStep k st).choice.nextFun_congr_outside_margin st ht

/-- `stepConstrState` leaves the colouring unchanged outside $(S_0.y, S_{\mathrm{last}}.x)$. -/
theorem stepConstrState_congr_outside (k : ℕ) (st : ConstrState k) {t : ℝ}
    (ht : t ≤ (st.S[0]'(by have := st.hlen; omega)).y ∨
      (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x ≤ t) :
    (stepConstrState k st).g t = st.g t := by
  have hpos := deltaTail_pos (k + 1)
  refine stepConstrState_congr_outside_margin k st ?_
  rcases ht with ht | ht
  · exact Or.inl (lt_of_le_of_lt ht (by linarith))
  · exact Or.inr (by linarith)

/-- Maximum interior interval length never increases under `stepConstrState`. -/
theorem stepConstrState_interiorMaxLen_mono (k : ℕ) (st : ConstrState k) :
    interiorMaxLen (stepConstrState k st).S ≤ interiorMaxLen st.S :=
  (chooseStep k st).choice.nextList_interiorMaxLen_mono st

/-- Unclamped single-step abelian-square containment propagation for `stepConstrState`. -/
theorem stepConstrState_step_abelianSquare_mem (k : ℕ) (st : ConstrState k)
    {h : ℝ → Colour} (hh : NullMeasurable h volume) {U : Set ℝ} (hU_sq : IsAbelianSquare h U)
    (hdist : distReal h (stepConstrState k st).g ≤ ENNReal.ofReal (deltaTail (k + 2)))
    (hU_sub : ∃ (m : ℕ), 1 ≤ m ∧ ∃ hm_lt : m + 1 < st.S.length,
      U ⊆ expandIcc (st.S[m]'(by omega)).set (deltaTail (k + 1))) :
    ∃ (k' : ℕ) (hk' : k' < (stepConstrState k st).S.length),
      U ⊆ expandIcc ((stepConstrState k st).S[k']'hk').set (deltaTail (k + 2)) := by
  obtain ⟨m, hm1, hm_lt, hUm⟩ := hU_sub
  exact (chooseStep k st).choice.nextList_step_abelianSquare_mem st hh hU_sq hdist hm1 hm_lt hUm

/-- Single-step abelian-square containment propagation for `stepConstrState`. -/
theorem stepConstrState_step_abelianSquare (k : ℕ) (st : ConstrState k)
    {h : ℝ → Colour} (hh : NullMeasurable h volume) {U : Set ℝ} (hU_sq : IsAbelianSquare h U)
    (hdist : distReal h (stepConstrState k st).g ≤ ENNReal.ofReal (deltaTail (k + 2)))
    (hU_bd : U ⊆ Icc (st.S[0]'(by have := st.hlen; omega)).y
      (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x)
    (hU_sub : ∃ (m : ℕ), 1 ≤ m ∧ ∃ hm_lt : m + 1 < st.S.length,
      U ⊆ expandIcc (st.S[m]'(by omega)).set (deltaTail (k + 1))) :
    ∃ m' : ℕ, 1 ≤ m' ∧ ∃ hm'_lt : m' + 1 < (stepConstrState k st).S.length,
      U ⊆ expandIcc ((stepConstrState k st).S[m']'(by omega)).set (deltaTail (k + 2)) := by
  obtain ⟨m, hm1, hm_lt, hUm⟩ := hU_sub
  exact (chooseStep k st).choice.nextList_step_abelianSquare st hh hU_sq hdist hU_bd hm1 hm_lt hUm

theorem stepConstrState_countBig_le_of_le (k : ℕ) (st : ConstrState k) {τ : ℝ}
    (hle : interiorMaxLen st.S ≤ τ) :
    countBig (stepConstrState k st).S τ ≤ countBig st.S τ := by
  let c := (chooseStep k st).choice
  exact c.nextList_countBig_le st ((le_interiorMaxLen c.idx_ge c.idx_lt).trans hle)

private lemma stepConstrState_countBig_add_one_of_idx {k : ℕ} (st : ConstrState k)
    {τ : ℝ} {j : ℕ} (_hj1 : 1 ≤ j) (_hj_lt : j + 1 < st.S.length)
    (hidx : (chooseStep k st).choice.idx = j)
    (hbig : 2 / 3 * τ < (st.S[j]'(by omega)).length)
    (hτ : interiorMaxLen st.S ≤ τ) :
    countBig (stepConstrState k st).S τ + 1 = countBig st.S τ := by
  let c := (chooseStep k st).choice
  have hlt_c : c.idx < st.S.length := by have := c.idx_lt; omega
  have hS_eq : st.S[c.idx]'hlt_c = st.S[j]'(by omega) := by congr 1
  have hbig' : 2 / 3 * τ < (st.S[c.idx]'hlt_c).length := by rw [hS_eq]; exact hbig
  exact c.nextList_countBig_add_one st hbig' ((le_interiorMaxLen c.idx_ge c.idx_lt).trans hτ)

private lemma chooseAfterLeft_spec {k : ℕ} (st : ConstrState k) (j : ℕ)
    (hinv : ConstrPlanInv st.S (.afterLeft j)) :
    let ps := chooseAfterLeft k st j hinv
    (ps.plan' = .chooseLongest ∧ ps.choice.idx = j) ∨
      (ps.plan' = .readyTypeA j ∧
        ∃ hlt : j < (ps.choice.nextList k).length,
          (ps.choice.nextList k)[j]'hlt = st.S[j]'(by have := hinv.afterLeft_lt; omega)) := by
  have hj_lt : j + 1 < st.S.length := hinv.afterLeft_lt
  unfold chooseAfterLeft
  dsimp only
  split_ifs with hoR
  · right
    refine ⟨rfl, (by rw [StepChoice.nextList_length]; omega), ?_⟩
    simp only [StepChoice.nextList_typeBr]
    exact replaceAt3_getElem_lt (Nat.lt_succ_self j) (by omega) _ _ _
  · left
    exact ⟨rfl, StepChoice.idx_typeA _ _ _ _ _ _⟩

private lemma chooseLongestKind_spec {k : ℕ} (st : ConstrState k)
    {j : ℕ} (hj1 : 1 ≤ j) (hj_lt : j + 1 < st.S.length)
    (t : SquareAreaKind) (ht : (st.S[j]'(by omega)).kind = t) :
    let ps := chooseLongestKind k st j hj1 hj_lt t ht
    (ps.plan' = .chooseLongest ∧ ps.choice.idx = j) ∨
      (ps.plan' = .readyTypeA j ∧
        ∃ hlt : j < (ps.choice.nextList k).length,
          (ps.choice.nextList k)[j]'hlt = st.S[j]'(by omega)) ∨
      (ps.plan' = .afterLeft (j + 2) ∧
        ∃ hlt : j + 2 < (ps.choice.nextList k).length,
          (ps.choice.nextList k)[j + 2]'hlt = st.S[j]'(by omega)) := by
  cases t with
  | typeBl r => left; exact ⟨rfl, StepChoice.idx_typeBl _ _ _ _ _⟩
  | typeBr r => left; exact ⟨rfl, StepChoice.idx_typeBr _ _ _ _ _⟩
  | typeA =>
    unfold chooseLongestKind chooseLongestTypeA
    dsimp only
    split_ifs with hoL hoR
    · right; right
      refine ⟨rfl, (by rw [StepChoice.nextList_length]; omega), ?_⟩
      simp only [StepChoice.nextList_typeBl]
      exact (replaceAt3_getElem_ge (S := st.S) (by omega) (by omega) (by omega) _ _ _).trans
        (by congr 1)
    · right; left
      refine ⟨rfl, (by rw [StepChoice.nextList_length]; omega), ?_⟩
      simp only [StepChoice.nextList_typeBr]
      exact replaceAt3_getElem_lt (Nat.lt_succ_self j) (by omega) _ _ _
    · left; exact ⟨rfl, StepChoice.idx_typeA _ _ _ _ _ _⟩

private lemma chooseStep_readyTypeA {k : ℕ} (st : ConstrState k) {j : ℕ}
    (hp : st.plan = .readyTypeA j) :
    (chooseStep k st).plan' = .chooseLongest ∧ (chooseStep k st).choice.idx = j := by
  have aux : ∀ (p : ConstrPlan) (hinv : ConstrPlanInv st.S p), p = .readyTypeA j →
      (chooseStepAux k st p hinv).plan' = .chooseLongest ∧
        (chooseStepAux k st p hinv).choice.idx = j := by
    intro p hinv hp'; subst hp'
    dsimp [chooseStepAux, chooseReadyTypeA]
    exact ⟨rfl, StepChoice.idx_typeA _ _ _ _ _ _⟩
  exact aux st.plan st.hplan hp

private lemma chooseStep_afterLeft {k : ℕ} (st : ConstrState k) {j : ℕ}
    (hp : st.plan = .afterLeft j) :
    ((chooseStep k st).plan' = .chooseLongest ∧ (chooseStep k st).choice.idx = j) ∨
      ((chooseStep k st).plan' = .readyTypeA j ∧
        ∃ hlt : j < (stepConstrState k st).S.length,
          (stepConstrState k st).S[j]'hlt = st.S[j]'(by
            have hinv := st.hplan; rw [hp] at hinv; have := hinv.afterLeft_lt; omega)) := by
  have aux : ∀ (p : ConstrPlan) (hinv : ConstrPlanInv st.S p) (hp' : p = .afterLeft j),
      ((chooseStepAux k st p hinv).plan' = .chooseLongest ∧
          (chooseStepAux k st p hinv).choice.idx = j) ∨
        ((chooseStepAux k st p hinv).plan' = .readyTypeA j ∧
          ∃ hlt : j < ((chooseStepAux k st p hinv).choice.nextList k).length,
            ((chooseStepAux k st p hinv).choice.nextList k)[j]'hlt =
              st.S[j]'(by
                have hinv' : ConstrPlanInv st.S (.afterLeft j) := hp' ▸ hinv
                have := hinv'.afterLeft_lt; omega)) := by
    intro p hinv hp'; subst hp'; exact chooseAfterLeft_spec st j hinv
  exact aux st.plan st.hplan hp

private lemma chooseStep_chooseLongest {k : ℕ} (st : ConstrState k)
    (hp : st.plan = .chooseLongest) :
    let j := longestInteriorIdx st.S st.hlen
    ((chooseStep k st).plan' = .chooseLongest ∧ (chooseStep k st).choice.idx = j) ∨
      ((chooseStep k st).plan' = .readyTypeA j ∧
        ∃ hlt : j < (stepConstrState k st).S.length,
          (stepConstrState k st).S[j]'hlt =
            st.S[j]'(by have := longestInteriorIdx_lt st.S st.hlen; omega)) ∨
      ((chooseStep k st).plan' = .afterLeft (j + 2) ∧
        ∃ hlt : j + 2 < (stepConstrState k st).S.length,
          (stepConstrState k st).S[j + 2]'hlt =
            st.S[j]'(by have := longestInteriorIdx_lt st.S st.hlen; omega)) := by
  intro j
  have aux : ∀ (p : ConstrPlan) (hinv : ConstrPlanInv st.S p), p = .chooseLongest →
      ((chooseStepAux k st p hinv).plan' = .chooseLongest ∧
          (chooseStepAux k st p hinv).choice.idx = j) ∨
        ((chooseStepAux k st p hinv).plan' = .readyTypeA j ∧
          ∃ hlt : j < ((chooseStepAux k st p hinv).choice.nextList k).length,
            ((chooseStepAux k st p hinv).choice.nextList k)[j]'hlt =
              st.S[j]'(by have := longestInteriorIdx_lt st.S st.hlen; omega)) ∨
        ((chooseStepAux k st p hinv).plan' = .afterLeft (j + 2) ∧
          ∃ hlt : j + 2 < ((chooseStepAux k st p hinv).choice.nextList k).length,
            ((chooseStepAux k st p hinv).choice.nextList k)[j + 2]'hlt =
              st.S[j]'(by have := longestInteriorIdx_lt st.S st.hlen; omega)) := by
    intro p hinv hp'; subst hp'
    exact chooseLongestKind_spec st (longestInteriorIdx_ge st.S st.hlen)
      (longestInteriorIdx_lt st.S st.hlen) _ rfl
  exact aux st.plan st.hplan hp

theorem stepConstrState_readyTypeA {k : ℕ} (st : ConstrState k) {j : ℕ}
    (hp : st.plan = .readyTypeA j) :
    (stepConstrState k st).plan = .chooseLongest ∧
      ∀ {τ : ℝ}, interiorMaxLen st.S ≤ τ →
        ∀ (_hj1 : 1 ≤ j) (hj_lt : j + 1 < st.S.length),
        2 / 3 * τ < (st.S[j]'(by omega)).length →
        countBig (stepConstrState k st).S τ + 1 = countBig st.S τ := by
  obtain ⟨hp', hidx⟩ := chooseStep_readyTypeA st hp
  exact ⟨hp', fun hτ hj1 hj_lt hbig ↦
    stepConstrState_countBig_add_one_of_idx st hj1 hj_lt hidx hbig hτ⟩

theorem stepConstrState_afterLeft {k : ℕ} (st : ConstrState k) {j : ℕ}
    (hp : st.plan = .afterLeft j) :
    ((stepConstrState k st).plan = .chooseLongest ∧
      ∀ {τ : ℝ}, interiorMaxLen st.S ≤ τ →
        ∀ (_hj1 : 1 ≤ j) (hj_lt : j + 1 < st.S.length),
        2 / 3 * τ < (st.S[j]'(by omega)).length →
        countBig (stepConstrState k st).S τ + 1 = countBig st.S τ) ∨
      ((stepConstrState k st).plan = .readyTypeA j ∧
        ∃ hlt : j < (stepConstrState k st).S.length,
          (stepConstrState k st).S[j]'hlt = st.S[j]'(by
            have hinv := st.hplan; rw [hp] at hinv; have := hinv.afterLeft_lt; omega)) := by
  rcases chooseStep_afterLeft st hp with ⟨hp', hidx⟩ | ⟨hp', hlt, hS⟩
  · exact Or.inl ⟨hp', fun hτ hj1 hj_lt hbig ↦
      stepConstrState_countBig_add_one_of_idx st hj1 hj_lt hidx hbig hτ⟩
  · exact Or.inr ⟨hp', hlt, hS⟩

theorem stepConstrState_chooseLongest {k : ℕ} (st : ConstrState k)
    (hp : st.plan = .chooseLongest) :
    let j := longestInteriorIdx st.S st.hlen
    ((stepConstrState k st).plan = .chooseLongest ∧
      ∀ {τ : ℝ}, interiorMaxLen st.S ≤ τ →
        2 / 3 * τ < (st.S[j]'(by have := longestInteriorIdx_lt st.S st.hlen; omega)).length →
        countBig (stepConstrState k st).S τ + 1 = countBig st.S τ) ∨
      ((stepConstrState k st).plan = .readyTypeA j ∧
        ∃ hlt : j < (stepConstrState k st).S.length,
          (stepConstrState k st).S[j]'hlt =
            st.S[j]'(by have := longestInteriorIdx_lt st.S st.hlen; omega)) ∨
      ((stepConstrState k st).plan = .afterLeft (j + 2) ∧
        ∃ hlt : j + 2 < (stepConstrState k st).S.length,
          (stepConstrState k st).S[j + 2]'hlt =
            st.S[j]'(by have := longestInteriorIdx_lt st.S st.hlen; omega)) := by
  intro j
  rcases chooseStep_chooseLongest st hp with ⟨hp', hidx⟩ | ⟨hp', hlt, hS⟩ | ⟨hp', hlt, hS⟩
  · exact Or.inl ⟨hp', fun hτ hbig ↦
      stepConstrState_countBig_add_one_of_idx st
        (longestInteriorIdx_ge st.S st.hlen) (longestInteriorIdx_lt st.S st.hlen)
        hidx hbig hτ⟩
  · exact Or.inr (Or.inl ⟨hp', hlt, hS⟩)
  · exact Or.inr (Or.inr ⟨hp', hlt, hS⟩)

end Papers.arxiv_2610_28376
