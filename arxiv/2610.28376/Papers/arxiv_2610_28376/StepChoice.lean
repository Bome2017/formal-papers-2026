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

public import Papers.arxiv_2610_28376.CoveringListBounds
public import Papers.arxiv_2610_28376.CoveringPropagation

/-!
# Covering Construction States and Single-Step Choices

This module defines the covering construction state (`ConstrPlan`, `ConstrPlanInv`, `ConstrState`)
and the single-step modification choice (`StepChoice`, `StepChoice.nextFun`, `StepChoice.nextList`)
shared by the $[0, 1]$ construction (`def:constr-0-1`) and its extension to $\mathbb{R}$
(`sec:extend`), together with single-step admissibility, witness, $d_{\mathbb{R}}$, outside
congruence, shrinkage, and abelian-square propagation lemmas under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».ConstrPlan`, `Papers.«arxiv-2610.28376».ConstrPlanInv`,
  `Papers.«arxiv-2610.28376».ConstrState`: queue action, covering invariant, and inductive state.
- `Papers.«arxiv-2610.28376».StepChoice`, `Papers.«arxiv-2610.28376».StepChoice.nextFun`,
  `Papers.«arxiv-2610.28376».StepChoice.nextList`: selected modification and updated covering.
- `Papers.«arxiv-2610.28376».StepChoice.nextList_admissible`,
  `Papers.«arxiv-2610.28376».StepChoice.nextList_validWit_and_lmin`,
  `Papers.«arxiv-2610.28376».StepChoice.nextFun_distReal`,
  `Papers.«arxiv-2610.28376».StepChoice.nextFun_congr_outside_margin`,
  `Papers.«arxiv-2610.28376».StepChoice.nextList_interiorMaxLen_mono`,
  `Papers.«arxiv-2610.28376».StepChoice.nextList_countBig_add_one`,
  `Papers.«arxiv-2610.28376».StepChoice.nextList_step_abelianSquare`: single-step properties.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsections 4.6–4.8
  (`def:constr-0-1`, `lem:well-def`, `lem:sas-get-small`, `thm:constr-0-1-works`, `sec:extend`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### Queue plan, inductive state, and step choice (`ConstrPlan`, `ConstrState`, `StepChoice`) -/

/-- Queue state for a single modification step in the iterative covering construction. -/
inductive ConstrPlan : Type
  | /-- Select a longest interior square area and inspect its type and neighbours. -/
    chooseLongest : ConstrPlan
  | /-- Type-$\mathrm{a}$ interval at index `j` has been uncovered from its left neighbour. -/
    afterLeft (j : ℕ) : ConstrPlan
  | /-- Type-$\mathrm{a}$ interval at index `j` is overlap-free on both sides and ready. -/
    readyTypeA (j : ℕ) : ConstrPlan

/-- Structural invariant on `ConstrPlan` relative to a covering `S`. -/
def ConstrPlanInv (S : List SquareArea) : ConstrPlan → Prop
  | .chooseLongest => True
  | .afterLeft j =>
      1 ≤ j ∧ j + 1 < S.length ∧
        ∀ (_h1 : 1 ≤ j) (_hlt : j + 1 < S.length),
          (S[j]'(by omega)).kind = .typeA ∧
          OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega))
  | .readyTypeA j =>
      1 ≤ j ∧ j + 1 < S.length ∧
        ∀ (_h1 : 1 ≤ j) (hlt : j + 1 < S.length),
          (S[j]'(by omega)).kind = .typeA ∧
          OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)) ∧
          OverlapFree (S[j]'(by omega)) (S[j + 1]'hlt)

@[simp]
theorem constrPlanInv_chooseLongest (S : List SquareArea) :
    ConstrPlanInv S .chooseLongest := by
  trivial

theorem constrPlanInv_afterLeft_iff (S : List SquareArea) (j : ℕ) :
    ConstrPlanInv S (.afterLeft j) ↔
      1 ≤ j ∧ j + 1 < S.length ∧
        ∀ (_h1 : 1 ≤ j) (_hlt : j + 1 < S.length),
          (S[j]'(by omega)).kind = .typeA ∧
          OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)) := by
  rfl

theorem constrPlanInv_readyTypeA_iff (S : List SquareArea) (j : ℕ) :
    ConstrPlanInv S (.readyTypeA j) ↔
      1 ≤ j ∧ j + 1 < S.length ∧
        ∀ (_h1 : 1 ≤ j) (hlt : j + 1 < S.length),
          (S[j]'(by omega)).kind = .typeA ∧
          OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)) ∧
          OverlapFree (S[j]'(by omega)) (S[j + 1]'hlt) := by
  rfl

theorem ConstrPlanInv.afterLeft_lt {S : List SquareArea} {j : ℕ}
    (h : ConstrPlanInv S (.afterLeft j)) : j + 1 < S.length :=
  ((constrPlanInv_afterLeft_iff S j).mp h).2.1

theorem ConstrPlanInv.readyTypeA_lt {S : List SquareArea} {j : ℕ}
    (h : ConstrPlanInv S (.readyTypeA j)) : j + 1 < S.length :=
  ((constrPlanInv_readyTypeA_iff S j).mp h).2.1

/-- Inductive state of the covering construction at step `k`. -/
structure ConstrState (k : ℕ) : Type where
  /-- Current measurable colouring $f_k : \mathbb{R} \to \{R, G, B\}$. -/
  g : ℝ → Colour
  /-- Current admissible square covering $\mathcal{S}_k$. -/
  S : List SquareArea
  /-- Next queue action for uncovering / overlap-free modification. -/
  plan : ConstrPlan
  /-- Measurability of `g`. -/
  hg : Measurable g
  /-- `S` has at least two dummy endpoints and one interior square area. -/
  hlen : 3 ≤ S.length
  /-- `S` is an admissible square covering for `g`. -/
  hS : IsAdmissibleCovering g S
  /-- Every square area in `S` has uniform witness margin $\delta_k / 4$. -/
  hwit : ∀ K ∈ S, K.ValidWit g (deltaSeq k / 4)
  /-- Shortest monochromatic interval length satisfies
  $\ell_{\min}(g) \in \{\delta_k, \delta_k / 4\}$. -/
  hlmin : lmin g = ENNReal.ofReal (deltaSeq k) ∨ lmin g = ENNReal.ofReal (deltaSeq k / 4)
  /-- Validity invariant for the queue state `plan`. -/
  hplan : ConstrPlanInv S plan

/-- Internal step selection capturing the square area index and kind to modify at step `k`. -/
inductive StepChoice (S : List SquareArea) : Type
  | typeA (j : ℕ) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length)
      (hk : (S[j]'(by omega)).kind = .typeA)
      (hL : OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)))
      (hR : OverlapFree (S[j]'(by omega)) (S[j + 1]'hj_lt))
  | typeBl (j : ℕ) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length) (r : ℝ)
      (hk : (S[j]'(by omega)).kind = .typeBl r)
  | typeBr (j : ℕ) (hj1 : 1 ≤ j) (hj_lt : j + 1 < S.length) (r : ℝ)
      (hk : (S[j]'(by omega)).kind = .typeBr r)

/-- Target index in `S` selected by a `StepChoice`. -/
def StepChoice.idx {S : List SquareArea} : StepChoice S → ℕ
  | .typeA j _ _ _ _ _ => j
  | .typeBl j _ _ _ _ => j
  | .typeBr j _ _ _ _ => j

@[simp]
theorem StepChoice.idx_typeA {S : List SquareArea} (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) (hk : (S[j]'(by omega)).kind = .typeA)
    (hL : OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)))
    (hR : OverlapFree (S[j]'(by omega)) (S[j + 1]'hj_lt)) :
    (StepChoice.typeA j hj1 hj_lt hk hL hR).idx = j := by
  rfl

@[simp]
theorem StepChoice.idx_typeBl {S : List SquareArea} (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) (r : ℝ) (hk : (S[j]'(by omega)).kind = .typeBl r) :
    (StepChoice.typeBl j hj1 hj_lt r hk).idx = j := by
  rfl

@[simp]
theorem StepChoice.idx_typeBr {S : List SquareArea} (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) (r : ℝ) (hk : (S[j]'(by omega)).kind = .typeBr r) :
    (StepChoice.typeBr j hj1 hj_lt r hk).idx = j := by
  rfl

theorem StepChoice.idx_ge {S : List SquareArea} (c : StepChoice S) : 1 ≤ c.idx := by
  cases c <;> assumption

theorem StepChoice.idx_lt {S : List SquareArea} (c : StepChoice S) :
    c.idx + 1 < S.length := by
  cases c <;> assumption

/-- Next colouring induced by a `StepChoice` on `st`. -/
noncomputable def StepChoice.nextFun {k : ℕ} (st : ConstrState k) :
    StepChoice st.S → (ℝ → Colour)
  | .typeA j _ _ _ _ _ =>
      let I := st.S[j]'(by omega)
      typeAMod st.g I.x I.y I.cX I.cZ (deltaSeq (k + 1))
  | .typeBl j _ _ r _ =>
      let I := st.S[j]'(by omega)
      typeBlMod st.g I.x I.y r I.cX (deltaSeq (k + 1))
  | .typeBr j _ _ r _ =>
      let I := st.S[j]'(by omega)
      typeBrMod st.g I.x I.y r I.cX (deltaSeq (k + 1))

@[simp]
theorem StepChoice.nextFun_typeA {k : ℕ} (st : ConstrState k) (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < st.S.length) (hk : (st.S[j]'(by omega)).kind = .typeA)
    (hL : OverlapFree (st.S[j - 1]'(by omega)) (st.S[j]'(by omega)))
    (hR : OverlapFree (st.S[j]'(by omega)) (st.S[j + 1]'hj_lt)) :
    (StepChoice.typeA j hj1 hj_lt hk hL hR).nextFun st =
      let I := st.S[j]'(by omega)
      typeAMod st.g I.x I.y I.cX I.cZ (deltaSeq (k + 1)) := by
  rfl

@[simp]
theorem StepChoice.nextFun_typeBl {k : ℕ} (st : ConstrState k) (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < st.S.length) (r : ℝ) (hk : (st.S[j]'(by omega)).kind = .typeBl r) :
    (StepChoice.typeBl j hj1 hj_lt r hk).nextFun st =
      let I := st.S[j]'(by omega)
      typeBlMod st.g I.x I.y r I.cX (deltaSeq (k + 1)) := by
  rfl

@[simp]
theorem StepChoice.nextFun_typeBr {k : ℕ} (st : ConstrState k) (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < st.S.length) (r : ℝ) (hk : (st.S[j]'(by omega)).kind = .typeBr r) :
    (StepChoice.typeBr j hj1 hj_lt r hk).nextFun st =
      let I := st.S[j]'(by omega)
      typeBrMod st.g I.x I.y r I.cX (deltaSeq (k + 1)) := by
  rfl

/-- Next covering list induced by a `StepChoice` at step `k`. -/
noncomputable def StepChoice.nextList (k : ℕ) {S : List SquareArea} :
    StepChoice S → List SquareArea
  | .typeA j _ _ _ _ _ =>
      let I := S[j]'(by omega)
      replaceAt3 S j
        (typeANewJb1 I.x I.y I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeANewJb2 I.x I.y I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeANewJa I.x I.y I.cX I.cY I.cZ (deltaSeq (k + 1)))
  | .typeBl j _ _ r _ =>
      let I := S[j]'(by omega)
      replaceAt3 S j
        (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ)
        (typeBlNewJb I.x I.y r I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ (deltaSeq (k + 1)))
  | .typeBr j _ _ r _ =>
      let I := S[j]'(by omega)
      replaceAt3 S j
        (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeBrNewJb I.x I.y r I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ)

@[simp]
theorem StepChoice.nextList_typeA (k : ℕ) {S : List SquareArea} (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) (hk : (S[j]'(by omega)).kind = .typeA)
    (hL : OverlapFree (S[j - 1]'(by omega)) (S[j]'(by omega)))
    (hR : OverlapFree (S[j]'(by omega)) (S[j + 1]'hj_lt)) :
    (StepChoice.typeA j hj1 hj_lt hk hL hR).nextList k =
      let I := S[j]'(by omega)
      replaceAt3 S j
        (typeANewJb1 I.x I.y I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeANewJb2 I.x I.y I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeANewJa I.x I.y I.cX I.cY I.cZ (deltaSeq (k + 1))) := by
  rfl

@[simp]
theorem StepChoice.nextList_typeBl (k : ℕ) {S : List SquareArea} (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) (r : ℝ) (hk : (S[j]'(by omega)).kind = .typeBl r) :
    (StepChoice.typeBl j hj1 hj_lt r hk).nextList k =
      let I := S[j]'(by omega)
      replaceAt3 S j
        (typeBlNewJa1 I.x I.y r I.cX I.cY I.cZ)
        (typeBlNewJb I.x I.y r I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeBlNewJa2 I.x I.y r I.cX I.cY I.cZ (deltaSeq (k + 1))) := by
  rfl

@[simp]
theorem StepChoice.nextList_typeBr (k : ℕ) {S : List SquareArea} (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < S.length) (r : ℝ) (hk : (S[j]'(by omega)).kind = .typeBr r) :
    (StepChoice.typeBr j hj1 hj_lt r hk).nextList k =
      let I := S[j]'(by omega)
      replaceAt3 S j
        (typeBrNewJa2 I.x I.y r I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeBrNewJb I.x I.y r I.cX I.cY I.cZ (deltaSeq (k + 1)))
        (typeBrNewJa1 I.x I.y r I.cX I.cY I.cZ) := by
  rfl

theorem step_delta_bounds (k : ℕ) (st : ConstrState k) :
    0 < deltaSeq (k + 1) ∧
      9 * deltaSeq (k + 1) / 2 ≤ deltaSeq k / 4 ∧
      ENNReal.ofReal (deltaSeq k / 4) ≤ lmin st.g ∧
      ENNReal.ofReal (3 * deltaSeq (k + 1) / 2) < lmin st.g := by
  have hk_pos : 0 < deltaSeq k := deltaSeq_pos k
  have hδ_pos : 0 < deltaSeq (k + 1) := deltaSeq_pos (k + 1)
  have hδ_lt : deltaSeq (k + 1) < deltaSeq k / 400 := deltaSeq_succ_le_div_400 k
  have hlmin_le : ENNReal.ofReal (deltaSeq k / 4) ≤ lmin st.g := by
    rcases st.hlmin with h | h
    · rw [h]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [h]
  refine ⟨hδ_pos, by linarith, hlmin_le, ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith) |>.trans_le hlmin_le

/-! ### Single-step invariants for `StepChoice` -/

theorem StepChoice.nextFun_measurable {k : ℕ} (st : ConstrState k) (c : StepChoice st.S) :
    Measurable (c.nextFun st) := by
  cases c with
  | typeA => exact typeAMod_measurable st.hg _ _ _ _ _
  | typeBl => exact typeBlMod_measurable st.hg _ _ _ _ _
  | typeBr => exact typeBrMod_measurable st.hg _ _ _ _ _

theorem StepChoice.nextList_length {k : ℕ} {S : List SquareArea} (c : StepChoice S) :
    (c.nextList k).length = S.length + 2 := by
  cases c with
  | typeA _ hj1 hj_lt => exact replaceAt3_length (by omega) _ _ _
  | typeBl _ hj1 hj_lt => exact replaceAt3_length (by omega) _ _ _
  | typeBr _ hj1 hj_lt => exact replaceAt3_length (by omega) _ _ _

theorem StepChoice.nextList_admissible {k : ℕ} (st : ConstrState k) (c : StepChoice st.S) :
    IsAdmissibleCovering (c.nextFun st) (c.nextList k) := by
  obtain ⟨hδ_pos, -, -, hδ_lmin⟩ := step_delta_bounds k st
  cases c with
  | typeA j hj1 hj_lt hk hL hR =>
    exact lem_A_step_admissible st.hS hj1 hj_lt hk hL hR hδ_pos hδ_lmin
  | typeBl j hj1 hj_lt r hk =>
    exact lem_B_step_admissible_left st.hS hj1 hj_lt hk hδ_pos hδ_lmin
  | typeBr j hj1 hj_lt r hk =>
    exact lem_B_step_admissible_right st.hS hj1 hj_lt hk hδ_pos hδ_lmin

theorem StepChoice.nextList_validWit_and_lmin {k : ℕ} (st : ConstrState k)
    (c : StepChoice st.S) :
    (∀ K ∈ c.nextList k, K.ValidWit (c.nextFun st) (deltaSeq (k + 1) / 4)) ∧
      (lmin (c.nextFun st) = ENNReal.ofReal (deltaSeq (k + 1)) ∨
        lmin (c.nextFun st) = ENNReal.ofReal (deltaSeq (k + 1) / 4)) := by
  obtain ⟨hδ_pos, hδ_bound, hlmin_le, -⟩ := step_delta_bounds k st
  cases c with
  | typeA j hj1 hj_lt hk hL hR =>
    obtain ⟨hw, hl⟩ :=
      validWit_step_typeA st.hS hj1 hj_lt hk hL hR st.hwit hlmin_le hδ_pos hδ_bound
    exact ⟨hw, Or.inr hl⟩
  | typeBl j hj1 hj_lt r hk =>
    obtain ⟨hw, hl⟩ := validWit_step_typeBl st.hS hj1 hj_lt hk st.hwit hlmin_le hδ_pos hδ_bound
    exact ⟨hw, Or.inl hl⟩
  | typeBr j hj1 hj_lt r hk =>
    obtain ⟨hw, hl⟩ := validWit_step_typeBr st.hS hj1 hj_lt hk st.hwit hlmin_le hδ_pos hδ_bound
    exact ⟨hw, Or.inl hl⟩

theorem StepChoice.nextFun_distReal {k : ℕ} (st : ConstrState k) (c : StepChoice st.S) :
    distReal (c.nextFun st) st.g ≤ ENNReal.ofReal (deltaSeq (k + 1)) := by
  cases c with
  | typeA => exact distReal_typeAMod_le _ _ _ _ _ _
  | typeBl => exact distReal_typeBlMod_le _ _ _ _ _ _
  | typeBr => exact distReal_typeBrMod_le _ _ _ _ _ _

theorem StepChoice.nextList_endpoints {k : ℕ} (st : ConstrState k) (c : StepChoice st.S) :
    (c.nextList k)[0]'(by rw [c.nextList_length]; have := st.hlen; omega) =
        st.S[0]'(by have := st.hlen; omega) ∧
      (c.nextList k)[(c.nextList k).length - 1]'(by
        rw [c.nextList_length]; have := st.hlen; omega) =
        st.S[st.S.length - 1]'(by have := st.hlen; omega) := by
  cases c with
  | typeA j hj1 hj_lt =>
    exact ⟨replaceAt3_getElem_zero hj1 (by omega) _ _ _,
      replaceAt3_getElem_last (by omega) hj_lt _ _ _⟩
  | typeBl j hj1 hj_lt =>
    exact ⟨replaceAt3_getElem_zero hj1 (by omega) _ _ _,
      replaceAt3_getElem_last (by omega) hj_lt _ _ _⟩
  | typeBr j hj1 hj_lt =>
    exact ⟨replaceAt3_getElem_zero hj1 (by omega) _ _ _,
      replaceAt3_getElem_last (by omega) hj_lt _ _ _⟩

private lemma validWit_add_le_y_local {g : ℝ → Colour} {I : SquareArea} {ε₁ μ : ℝ}
    (hv : I.ValidWit g ε₁) (hlmin : ENNReal.ofReal μ ≤ lmin g) :
    I.x + μ ≤ I.y := by
  cases hk : I.kind with
  | typeA =>
    rw [SquareArea.validWit_def, hk] at hv
    have hlen := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hv.lt.le)).mp
      (hlmin.trans hv.lmin_le_length)
    linarith
  | typeBl r =>
    rw [SquareArea.validWit_def, hk] at hv
    have hr := (ENNReal.ofReal_le_ofReal_iff hv.r_pos.le).mp (hlmin.trans hv.lmin_le_r)
    linarith [hv.u_lt_v, hv.r_pos]
  | typeBr r =>
    rw [SquareArea.validWit_def, hk] at hv
    have hr := (ENNReal.ofReal_le_ofReal_iff hv.r_pos.le).mp (hlmin.trans hv.lmin_le_r)
    linarith [hv.u_lt_v, hv.r_pos]

theorem StepChoice.nextFun_congr_outside_margin {k : ℕ} (st : ConstrState k)
    (c : StepChoice st.S) {t : ℝ}
    (ht : t < (st.S[0]'(by have := st.hlen; omega)).y + deltaTail (k + 1) ∨
      (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x - deltaTail (k + 1) ≤ t) :
    c.nextFun st t = st.g t := by
  obtain ⟨hδ_pos, -, hlmin_le, -⟩ := step_delta_bounds k st
  have hδ_lt : deltaSeq (k + 1) < deltaSeq k / 400 := deltaSeq_succ_le_div_400 k
  have hΔ_lt : deltaTail (k + 1) < deltaSeq k / 400 := deltaTail_succ_lt_div_400 k
  have hk_pos : 0 < deltaSeq k := deltaSeq_pos k
  have hS01 : (st.S[0]'(by have := st.hlen; omega)).y + deltaSeq k / 4 ≤
      (st.S[1]'(by have := st.hlen; omega)).y := by
    have hv1 := st.hwit (st.S[1]'(by have := st.hlen; omega))
      (List.getElem_mem (by have := st.hlen; omega))
    have hxy1 := validWit_add_le_y_local hv1 hlmin_le
    have hp := st.hS.pair 0 (by have := st.hlen; omega)
    rcases (admissiblePair_def _ _).mp hp with hf | ha
    · rw [overlapFree_def] at hf; linarith
    · rcases (admissibleOverlap_def _ _).mp ha with h1 | h2 | h3 | h4
      · rcases (isBlAOverlap_def _ _).mp h1 with ⟨_, hk1, -⟩
        exact absurd (hk1.symm.trans st.hS.head_kind) (by intro h; cases h)
      · rcases (isABrOverlap_def _ _).mp h2 with ⟨r₂, _, hk2, _, _, _, _, _, hmid, -⟩
        have hv1' := hv1; rw [SquareArea.validWit_def, hk2] at hv1'
        have hr := (ENNReal.ofReal_le_ofReal_iff hv1'.r_pos.le).mp (hlmin_le.trans hv1'.lmin_le_r)
        linarith [hv1'.u_lt_v]
      · rcases (isBlBlOverlap_def _ _).mp h3 with ⟨_, _, hk1, -⟩
        exact absurd (hk1.symm.trans st.hS.head_kind) (by intro h; cases h)
      · rcases (isBrBrOverlap_def _ _).mp h4 with ⟨_, _, hk1, -⟩
        exact absurd (hk1.symm.trans st.hS.head_kind) (by intro h; cases h)
  have hSn12 : (st.S[st.S.length - 2]'(by have := st.hlen; omega)).x + deltaSeq k / 4 ≤
      (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x := by
    have hlen := st.hlen
    have hvm := st.hwit (st.S[st.S.length - 2]'(by omega)) (List.getElem_mem (by omega))
    have hxy := validWit_add_le_y_local hvm hlmin_le
    have hp : AdmissiblePair (st.S[st.S.length - 2]'(by omega))
        (st.S[st.S.length - 1]'(by omega)) := by
      simpa [show st.S.length - 2 + 1 = st.S.length - 1 by omega] using
        st.hS.pair (st.S.length - 2) (by omega)
    rcases (admissiblePair_def _ _).mp hp with hf | ha
    · rw [overlapFree_def] at hf; linarith
    · rcases (admissibleOverlap_def _ _).mp ha with h1 | h2 | h3 | h4
      · rcases (isBlAOverlap_def _ _).mp h1 with ⟨r₁, hk1, -, -, -, -, -, hmid, -⟩
        have hvm' := hvm; rw [SquareArea.validWit_def, hk1] at hvm'
        have hr := (ENNReal.ofReal_le_ofReal_iff hvm'.r_pos.le).mp (hlmin_le.trans hvm'.lmin_le_r)
        linarith [hvm'.u_lt_v]
      · rcases (isABrOverlap_def _ _).mp h2 with ⟨_, _, hk2, -⟩
        exact absurd (hk2.symm.trans st.hS.last_kind) (by intro h; cases h)
      · rcases (isBlBlOverlap_def _ _).mp h3 with ⟨_, _, _, hk2, -⟩
        exact absurd (hk2.symm.trans st.hS.last_kind) (by intro h; cases h)
      · rcases (isBrBrOverlap_def _ _).mp h4 with ⟨_, _, _, hk2, -⟩
        exact absurd (hk2.symm.trans st.hS.last_kind) (by intro h; cases h)
  cases c with
  | typeA j hj1 hj_lt hk hL hR =>
    let I := st.S[j]'(by omega)
    have hI := st.hwit I (List.getElem_mem (by omega))
    rw [SquareArea.validWit_def, hk] at hI
    have hlen : deltaSeq k / 4 ≤ I.y - I.x :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.lt.le)).mp (hlmin_le.trans hI.lmin_le_length)
    have hPy := (overlapFree_def _ _).mp hL |>.2.1.symm
    have hNx := (overlapFree_def _ _).mp hR |>.2.1
    rcases ht with ht | ht
    · refine typeAMod_eq_self_of_lt ?_
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
      · have hS0I : (st.S[0]'(by have := st.hlen; omega)).y = I.x := hPy
        linarith
      · have hy : (st.S[1]'(by have := st.hlen; omega)).y ≤ (st.S[j - 1]'(by omega)).y :=
          st.hS.y_mono (by omega) (by omega)
        linarith
    · refine typeAMod_eq_self_of_le ?_
      rcases Nat.eq_or_lt_of_le (show j + 1 ≤ st.S.length - 1 by omega) with hj_last | hj_mid
      · have hISn : I.y = (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x := by
          have : st.S[j + 1]'hj_lt = st.S[st.S.length - 1]'(by have := st.hlen; omega) := by
            congr 1
          rw [← this, hNx]
        linarith
      · have hx : (st.S[j + 1]'hj_lt).x ≤
            (st.S[st.S.length - 2]'(by have := st.hlen; omega)).x :=
          st.hS.x_mono (by omega) (by omega)
        linarith
  | typeBl j hj1 hj_lt r hk =>
    let I := st.S[j]'(by omega)
    have hI_val := st.hwit I (List.getElem_mem (by omega))
    have hI := hI_val
    rw [SquareArea.validWit_def, hk] at hI
    have hinner : deltaSeq k / 4 ≤ (I.y - r) - (I.x + r) :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.u_lt_v.le)).mp
        (hlmin_le.trans hI.lmin_le_inner)
    have hprev_le : (st.S[j - 1]'(by omega)).y ≤ I.x + r := by
      have hp : AdmissiblePair (st.S[j - 1]'(by omega)) I := by
        simpa [show j - 1 + 1 = j by omega] using st.hS.pair (j - 1) (by omega)
      rcases (admissiblePair_def _ _).mp hp with hf | ha
      · rw [overlapFree_def] at hf; linarith [hf.2.1, hI.r_pos]
      · rcases (admissibleOverlap_def _ _).mp ha with h1 | h2 | h3 | h4
        · rcases (isBlAOverlap_def _ _).mp h1 with ⟨_, _, hk2, -⟩
          exact absurd (hk2.symm.trans hk) (by intro h; cases h)
        · rcases (isABrOverlap_def _ _).mp h2 with ⟨_, _, hk2, -⟩
          exact absurd (hk2.symm.trans hk) (by intro h; cases h)
        · have h3' := h3
          rcases (isBlBlOverlap_def _ _).mp h3 with ⟨r₁, r₂, hk1, hk2, -⟩
          have hr2 : r₂ = r := SquareAreaKind.typeBl.inj (hk2.symm.trans hk)
          subst r₂
          have hle := h3'.end_add_eps_le hk1 hk (st.hwit _ (List.getElem_mem (by omega))) hI_val
          linarith
        · rcases (isBrBrOverlap_def _ _).mp h4 with ⟨_, _, _, hk2, -⟩
          exact absurd (hk2.symm.trans hk) (by intro h; cases h)
    have hnext_eq : I.y - r = (st.S[j + 1]'hj_lt).x := by
      obtain ⟨_, ho⟩ := st.hS.bl_overlaps (i := j) (by omega)
        (by rw [hk]; exact SquareAreaKind.isTypeBl_typeBl r)
      have ha := (st.hS.pair j hj_lt).admissibleOverlap_of_overlaps ho
      rcases (admissibleOverlap_def _ _).mp ha with h1 | h2 | h3 | h4
      · rcases (isBlAOverlap_def _ _).mp h1 with ⟨r₁, hk1, -, -, -, -, -, hmid, -⟩
        have hr1 : r₁ = r := SquareAreaKind.typeBl.inj (hk1.symm.trans hk)
        subst r₁; exact hmid
      · rcases (isABrOverlap_def _ _).mp h2 with ⟨_, hk1, -⟩
        exact absurd (hk1.symm.trans hk) (by intro h; cases h)
      · rcases (isBlBlOverlap_def _ _).mp h3 with ⟨r₁, _, hk1, -, -, -, -, -, hmid, -⟩
        have hr1 : r₁ = r := SquareAreaKind.typeBl.inj (hk1.symm.trans hk)
        subst r₁; exact hmid
      · rcases (isBrBrOverlap_def _ _).mp h4 with ⟨_, _, hk1, -⟩
        exact absurd (hk1.symm.trans hk) (by intro h; cases h)
    rcases ht with ht | ht
    · refine typeBlMod_eq_self_of_lt ?_
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
      · have hS0_le : (st.S[0]'(by have := st.hlen; omega)).y ≤ I.x + r := hprev_le
        linarith
      · have hy : (st.S[1]'(by have := st.hlen; omega)).y ≤ (st.S[j - 1]'(by omega)).y :=
          st.hS.y_mono (by omega) (by omega)
        linarith
    · refine typeBlMod_eq_self_of_le ?_
      rcases Nat.eq_or_lt_of_le (show j + 1 ≤ st.S.length - 1 by omega) with hj_last | hj_mid
      · have hISn : I.y - r = (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x := by
          have : st.S[j + 1]'hj_lt = st.S[st.S.length - 1]'(by have := st.hlen; omega) := by
            congr 1
          rw [← this, hnext_eq]
        linarith
      · have hx : (st.S[j + 1]'hj_lt).x ≤
            (st.S[st.S.length - 2]'(by have := st.hlen; omega)).x :=
          st.hS.x_mono (by omega) (by omega)
        linarith
  | typeBr j hj1 hj_lt r hk =>
    let I := st.S[j]'(by omega)
    have hI_val := st.hwit I (List.getElem_mem (by omega))
    have hI := hI_val
    rw [SquareArea.validWit_def, hk] at hI
    have hinner : deltaSeq k / 4 ≤ (I.y - r) - (I.x + r) :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.u_lt_v.le)).mp
        (hlmin_le.trans hI.lmin_le_inner)
    have hprev_eq : (st.S[j - 1]'(by omega)).y = I.x + r := by
      obtain ⟨_, ho⟩ := st.hS.br_overlaps (i := j) (by omega)
        (by rw [hk]; exact SquareAreaKind.isTypeBr_typeBr r)
      have ho' : Overlaps (st.S[j - 1]'(by omega)) I := by
        simpa [show j - 1 + 1 = j by omega] using ho
      have ha := (show AdmissiblePair (st.S[j - 1]'(by omega)) I by
        simpa [show j - 1 + 1 = j by omega] using
          st.hS.pair (j - 1) (by omega)).admissibleOverlap_of_overlaps ho'
      rcases (admissibleOverlap_def _ _).mp ha with h1 | h2 | h3 | h4
      · rcases (isBlAOverlap_def _ _).mp h1 with ⟨_, _, hk2, -⟩
        exact absurd (hk2.symm.trans hk) (by intro h; cases h)
      · rcases (isABrOverlap_def _ _).mp h2 with ⟨r₂, _, hk2, -, -, -, -, -, hmid, -⟩
        have hr2 : r₂ = r := SquareAreaKind.typeBr.inj (hk2.symm.trans hk)
        subst r₂; exact hmid
      · rcases (isBlBlOverlap_def _ _).mp h3 with ⟨_, _, _, hk2, -⟩
        exact absurd (hk2.symm.trans hk) (by intro h; cases h)
      · rcases (isBrBrOverlap_def _ _).mp h4 with ⟨_, r₂, _, hk2, -, -, -, -, -, hmid, -⟩
        have hr2 : r₂ = r := SquareAreaKind.typeBr.inj (hk2.symm.trans hk)
        subst r₂; exact hmid
    have hnext_ge : I.y - r ≤ (st.S[j + 1]'hj_lt).x := by
      rcases (admissiblePair_def _ _).mp (st.hS.pair j hj_lt) with hf | ha
      · rw [overlapFree_def] at hf; linarith [hf.2.1, hI.r_pos]
      · rcases (admissibleOverlap_def _ _).mp ha with h1 | h2 | h3 | h4
        · rcases (isBlAOverlap_def _ _).mp h1 with ⟨_, hk1, -⟩
          exact absurd (hk1.symm.trans hk) (by intro h; cases h)
        · rcases (isABrOverlap_def _ _).mp h2 with ⟨_, hk1, -⟩
          exact absurd (hk1.symm.trans hk) (by intro h; cases h)
        · rcases (isBlBlOverlap_def _ _).mp h3 with ⟨_, _, hk1, -⟩
          exact absurd (hk1.symm.trans hk) (by intro h; cases h)
        · have h4' := h4
          rcases (isBrBrOverlap_def _ _).mp h4 with ⟨r₁, r₂, hk1, hk2, -⟩
          have hr1 : r₁ = r := SquareAreaKind.typeBr.inj (hk1.symm.trans hk)
          subst r₁
          have hle := h4'.sub_r_le_sub_eps hk1 hk2 hI_val (st.hwit _ (List.getElem_mem hj_lt))
          linarith
    rcases ht with ht | ht
    · refine typeBrMod_eq_self_of_lt ?_
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
      · have hS0_eq : (st.S[0]'(by have := st.hlen; omega)).y = I.x + r := hprev_eq
        linarith
      · have hy : (st.S[1]'(by have := st.hlen; omega)).y ≤ (st.S[j - 1]'(by omega)).y :=
          st.hS.y_mono (by omega) (by omega)
        linarith
    · refine typeBrMod_eq_self_of_le ?_
      rcases Nat.eq_or_lt_of_le (show j + 1 ≤ st.S.length - 1 by omega) with hj_last | hj_mid
      · have hISn : I.y - r ≤ (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x := by
          have : st.S[j + 1]'hj_lt = st.S[st.S.length - 1]'(by have := st.hlen; omega) := by
            congr 1
          rw [← this]; exact hnext_ge
        linarith
      · have hx : (st.S[j + 1]'hj_lt).x ≤
            (st.S[st.S.length - 2]'(by have := st.hlen; omega)).x :=
          st.hS.x_mono (by omega) (by omega)
        linarith

private lemma StepChoice.nextList_shrink_bounds {k : ℕ} (st : ConstrState k)
    (c : StepChoice st.S) :
    ∃ J1 J2 J3 : SquareArea,
      c.nextList k = replaceAt3 st.S c.idx J1 J2 J3 ∧
        J1.length < 2 / 3 * (st.S[c.idx]'(by have := c.idx_lt; omega)).length ∧
        J2.length < 2 / 3 * (st.S[c.idx]'(by have := c.idx_lt; omega)).length ∧
        J3.length < 2 / 3 * (st.S[c.idx]'(by have := c.idx_lt; omega)).length := by
  obtain ⟨hδ_pos, -, hlmin_le, -⟩ := step_delta_bounds k st
  cases c with
  | typeA j hj1 hj_lt hk hL hR =>
    let I := st.S[j]'(by omega)
    have hI := st.hwit I (List.getElem_mem (by omega))
    rw [SquareArea.validWit_def, hk] at hI
    have hlen : deltaSeq k / 4 ≤ I.y - I.x :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hI.lt.le)).mp (hlmin_le.trans hI.lmin_le_length)
    have hδ_lt : deltaSeq (k + 1) < (I.y - I.x) / 100 :=
      (deltaSeq_succ_le_div_400 k).trans_le (by linarith)
    obtain ⟨hs1, hs2, hs3⟩ := rem_A_new_small I.cX I.cY I.cZ hδ_pos hδ_lt
    have hS_eq :
        st.S[(StepChoice.typeA j hj1 hj_lt hk hL hR).idx]'(by
          have := (StepChoice.typeA j hj1 hj_lt hk hL hR).idx_lt; omega) = I := by
      congr 1
    rw [hS_eq]
    exact ⟨_, _, _, rfl, by simpa [SquareArea.length_eq] using hs1,
      by simpa [SquareArea.length_eq] using hs2, by simpa [SquareArea.length_eq] using hs3⟩
  | typeBl j hj1 hj_lt r hk =>
    let I := st.S[j]'(by omega)
    have hI := st.hwit I (List.getElem_mem (by omega))
    rw [SquareArea.validWit_def, hk] at hI
    obtain ⟨hs1, hs2, hs3⟩ :=
      rem_Bl_new_small_two_thirds I.cX I.cY I.cZ hI.r_pos hI.r_lt hδ_pos
    have hS_eq :
        st.S[(StepChoice.typeBl j hj1 hj_lt r hk).idx]'(by
          have := (StepChoice.typeBl j hj1 hj_lt r hk).idx_lt; omega) = I := by
      congr 1
    rw [hS_eq]
    exact ⟨_, _, _, rfl, by simpa [SquareArea.length_eq] using hs1,
      by simpa [SquareArea.length_eq] using hs2, by simpa [SquareArea.length_eq] using hs3⟩
  | typeBr j hj1 hj_lt r hk =>
    let I := st.S[j]'(by omega)
    have hI := st.hwit I (List.getElem_mem (by omega))
    rw [SquareArea.validWit_def, hk] at hI
    obtain ⟨hs1, hs2, hs3⟩ :=
      rem_Br_new_small_two_thirds I.cX I.cY I.cZ hI.r_pos hI.r_lt hδ_pos
    have hS_eq :
        st.S[(StepChoice.typeBr j hj1 hj_lt r hk).idx]'(by
          have := (StepChoice.typeBr j hj1 hj_lt r hk).idx_lt; omega) = I := by
      congr 1
    rw [hS_eq]
    exact ⟨_, _, _, rfl, by simpa [SquareArea.length_eq] using hs3,
      by simpa [SquareArea.length_eq] using hs2, by simpa [SquareArea.length_eq] using hs1⟩

theorem StepChoice.nextList_interiorMaxLen_mono {k : ℕ} (st : ConstrState k)
    (c : StepChoice st.S) :
    interiorMaxLen (c.nextList k) ≤ interiorMaxLen st.S := by
  obtain ⟨J1, J2, J3, heq, h1, h2, h3⟩ := c.nextList_shrink_bounds st
  rw [heq]
  have hj_nn : 0 ≤ (st.S[c.idx]'(by have := c.idx_lt; omega)).length :=
    (st.hS.valid_getElem _ (by have := c.idx_lt; omega)).length_pos.le
  exact interiorMaxLen_replaceAt3_le c.idx_ge c.idx_lt h1 h2 h3 hj_nn

theorem StepChoice.nextList_countBig_le {k : ℕ} (st : ConstrState k) (c : StepChoice st.S)
    {τ : ℝ} (hτ : (st.S[c.idx]'(by have := c.idx_lt; omega)).length ≤ τ) :
    countBig (c.nextList k) τ ≤ countBig st.S τ := by
  obtain ⟨J1, J2, J3, heq, h1, h2, h3⟩ := c.nextList_shrink_bounds st
  rw [heq]
  exact countBig_replaceAt3_le c.idx_ge c.idx_lt h1 h2 h3 hτ

theorem StepChoice.nextList_countBig_add_one {k : ℕ} (st : ConstrState k)
    (c : StepChoice st.S) {τ : ℝ}
    (hbig : 2 / 3 * τ < (st.S[c.idx]'(by have := c.idx_lt; omega)).length)
    (hτ : (st.S[c.idx]'(by have := c.idx_lt; omega)).length ≤ τ) :
    countBig (c.nextList k) τ + 1 = countBig st.S τ := by
  obtain ⟨J1, J2, J3, heq, h1, h2, h3⟩ := c.nextList_shrink_bounds st
  rw [heq]
  exact countBig_replaceAt3_add_one c.idx_ge c.idx_lt h1 h2 h3 hbig hτ

theorem StepChoice.nextList_step_abelianSquare_mem {k : ℕ} (st : ConstrState k)
    (c : StepChoice st.S) {h : ℝ → Colour} (hh : NullMeasurable h volume) {U : Set ℝ}
    (hU_sq : IsAbelianSquare h U)
    (hdist : distReal h (c.nextFun st) ≤ ENNReal.ofReal (deltaTail (k + 2)))
    {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m + 1 < st.S.length)
    (hU_sub : U ⊆ expandIcc (st.S[m]'(by omega)).set (deltaTail (k + 1))) :
    ∃ (k' : ℕ) (hk' : k' < (c.nextList k).length),
      U ⊆ expandIcc ((c.nextList k)[k']'hk').set (deltaTail (k + 2)) := by
  obtain ⟨hδ_pos, -, hlmin_le, -⟩ := step_delta_bounds k st
  have hδ_lt : deltaSeq (k + 1) < deltaTail (k + 1) := deltaSeq_lt_deltaTail (k + 1)
  have hε_le : deltaTail (k + 1) ≤ (deltaSeq k / 4) / 100 := by
    have := deltaTail_succ_lt_div_400 k; linarith
  have hε'_nn : 0 ≤ deltaTail (k + 2) := deltaTail_nonneg (k + 2)
  have hε'_le : deltaTail (k + 2) ≤ deltaSeq (k + 1) / 100 :=
    deltaTail_succ_le_deltaSeq_div_100 (k + 1)
  cases c with
  | typeA j hj1 hj_lt hk hL hR =>
    exact step_contains_abelianSquare_typeA st.hS hj1 hj_lt hk hL hR hm1 hm_lt
      st.hg.nullMeasurable hh st.hwit hlmin_le hδ_pos hδ_lt hε_le hε'_nn hε'_le hdist hU_sub hU_sq
  | typeBl j hj1 hj_lt r hk =>
    exact step_contains_abelianSquare_typeBl st.hS hj1 hj_lt hk hm1 hm_lt
      st.hg.nullMeasurable hh st.hwit hlmin_le hδ_pos hδ_lt hε_le hε'_nn hε'_le hdist hU_sub hU_sq
  | typeBr j hj1 hj_lt r hk =>
    exact step_contains_abelianSquare_typeBr st.hS hj1 hj_lt hk hm1 hm_lt
      st.hg.nullMeasurable hh st.hwit hlmin_le hδ_pos hδ_lt hε_le hε'_nn hε'_le hdist hU_sub hU_sq

theorem StepChoice.nextList_step_abelianSquare {k : ℕ} (st : ConstrState k)
    (c : StepChoice st.S) {h : ℝ → Colour} (hh : NullMeasurable h volume) {U : Set ℝ}
    (hU_sq : IsAbelianSquare h U)
    (hdist : distReal h (c.nextFun st) ≤ ENNReal.ofReal (deltaTail (k + 2)))
    (hU_bd : U ⊆ Icc (st.S[0]'(by have := st.hlen; omega)).y
      (st.S[st.S.length - 1]'(by have := st.hlen; omega)).x)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m + 1 < st.S.length)
    (hU_sub : U ⊆ expandIcc (st.S[m]'(by omega)).set (deltaTail (k + 1))) :
    ∃ m' : ℕ, 1 ≤ m' ∧ ∃ hm'_lt : m' + 1 < (c.nextList k).length,
      U ⊆ expandIcc ((c.nextList k)[m']'(by omega)).set (deltaTail (k + 2)) := by
  obtain ⟨k', hk', hUk'⟩ := c.nextList_step_abelianSquare_mem st hh hU_sq hdist hm1 hm_lt hU_sub
  have hlen' : 3 ≤ (c.nextList k).length := by rw [c.nextList_length]; have := st.hlen; omega
  have hμ_lmin : ENNReal.ofReal (deltaSeq (k + 1) / 4) ≤ lmin (c.nextFun st) := by
    rcases (c.nextList_validWit_and_lmin st).2 with h | h
    · rw [h]; exact ENNReal.ofReal_le_ofReal (by linarith [deltaSeq_pos (k + 1)])
    · rw [h]
  have hε'_nn : 0 ≤ deltaTail (k + 2) := deltaTail_nonneg (k + 2)
  have hε'_le_μ : deltaTail (k + 2) ≤ deltaSeq (k + 1) / 4 := by
    have := deltaTail_succ_lt_div_400 (k + 1); linarith
  obtain ⟨h0, hlast⟩ := c.nextList_endpoints st
  have hU_bd' : U ⊆ Icc ((c.nextList k)[0]'(by omega)).y
      ((c.nextList k)[(c.nextList k).length - 1]'(by omega)).x := by
    simpa only [h0, hlast] using hU_bd
  exact (c.nextList_admissible st).exists_interior_of_subset_Icc hlen' hμ_lmin hε'_nn hε'_le_μ
    hU_bd' ⟨k', hk', hUk'⟩

end Papers.arxiv_2610_28376
