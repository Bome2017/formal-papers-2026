module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09998.SlidingWindow
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Data.Fin.VecNotation

/-!
# Deterministic Sliding-Window Reduction, Benchmark Non-Vacuity, and State-Transition Example

This module formalizes Appendix B Corollary 19 (the 3-bin deterministic sliding-window state-space
reduction), non-vacuity and capacity coincidence for the benchmark parameters of Theorem 15,
Remark 16, and Corollary 19 ($k = 4, w = 5, \alpha = 0.4, \beta = 0.6$), and Appendix C Example 20
(Figure `fig:fsm_transition`, including both the abstract 3-bin transition characterization and a
concrete probabilistic transition-matrix witness) of H. Bodur, F. Walter, and A. Wachter-Zeh,
*"Probabilistic GC-Constraints for Composite DNA"* (`arXiv:2610.09998v1`).

## Source correspondence

* Appendix B, Corollary 19 (Deterministic Worst-Case Baseline):
  `DetWindowState`, `card_detWindowState`, `toDetBin`, `toDetBin_eq_pureAT_iff`,
  `toDetBin_eq_pureGC_iff`, `detBinCard`, `sum_card_probabilityBin_toDetBin`,
  `CompliesDetBinWindow`, `binGCViolationProb_le_zero_iff_compliesDetBinWindow`,
  `toDetWindowState`, `IsDetWindowOverlap`, `extendDetWindowState`,
  `toDetBin_comp_extendWindowState`, `IsValidDetWindowEdge`, `detWindowTransitionMatrix`,
  `detWindowInitWeights`, `detWindowValidVec`, `sum_windowTransitionMatrix_zero_toDetWindowState`,
  `card_validWindowGCSeqs_zero_eq_detVecMul`,
  `perronRoot_windowTransitionMatrix_zero_eq_detWindowTransitionMatrix`,
  `tendsto_det_window_capacity`, `hasConstrainedCapacity_validWindowGCSeqs_zero`,
  `windowGCCapacity_zero_eq_logb_perronRoot`.
* Benchmark Non-Vacuity for Theorem 15, Remark 16, & Corollary 19
  ($k = 4, w = 5, \alpha = 0.4, \beta = 0.6$):
  `five_le_perronRoot_detWindowTransitionMatrix_four_five`,
  `perronRoot_detWindowTransitionMatrix_four_five_pos`,
  `five_le_perronRoot_windowTransitionMatrix_four_five`,
  `perronRoot_windowTransitionMatrix_four_five_pos`,
  `windowGCCapacity_remark16_eq_zero`, `windowGCCapacity_remark16_eq_logb_det_perronRoot`.
* Appendix C, Example 20 & Figure `fig:fsm_transition`:
  `example20CurrState`, `example20NextState`, `isDetWindowOverlap_example20CurrState_iff`,
  `isValidDetWindowEdge_example20_iff`, `example20ProbCurrState`, `example20ProbNextState`,
  `binGCViolationProb_example20Prob_zero`, `binGCViolationProb_example20Prob_one`,
  `binGCViolationProb_example20Prob_two`, `windowTransitionMatrix_example20Prob`,
  `windowTransitionMatrix_example20Prob_next`.

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_09998

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Deterministic 3-Bin State-Space Reduction -/

/-- A reduced deterministic sliding-window state for window length $w$ is a $(w-1)$-tuple in
`DetBin`. -/
abbrev DetWindowState (w : ℕ) : Type :=
  Fin (w - 1) → DetBin

/-- The reduced deterministic sliding-window state space has cardinality $3^{w - 1}$. -/
theorem card_detWindowState (w : ℕ) :
    Fintype.card (DetWindowState w) = 3 ^ (w - 1) := by
  simp [DetWindowState]

/-- Projection from a probability-bin index $i \in \{0, \dots, k\}$ to the 3-bin deterministic
partition `DetBin`. -/
def toDetBin {k : ℕ} (i : Fin (k + 1)) : DetBin :=
  if i.1 = 0 then .pureAT else if i.1 = k then .pureGC else .mixed

/-- Definitional expansion of `toDetBin`. -/
theorem toDetBin_def {k : ℕ} (i : Fin (k + 1)) :
    toDetBin i = if i.1 = 0 then .pureAT else if i.1 = k then .pureGC else .mixed := by rfl

@[simp]
theorem toDetBin_eq_pureAT_iff {k : ℕ} (i : Fin (k + 1)) :
    toDetBin i = .pureAT ↔ i = 0 := by
  rw [toDetBin_def, Fin.ext_iff]
  split_ifs with h0 hk <;> simp [h0]

@[simp]
theorem toDetBin_eq_pureGC_iff {k : ℕ} (hk : 0 < k) (i : Fin (k + 1)) :
    toDetBin i = .pureGC ↔ i = Fin.last k := by
  rw [toDetBin_def, Fin.ext_iff, Fin.val_last]
  split_ifs with h0 hik
  · have hne : i.1 ≠ k := by omega
    simp [hne]
  · simp [hik]
  · simp [hik]

/-- The cardinality of each deterministic 3-bin class at resolution $k$:
$|\mathcal{B}_{\mathrm{AT}}| = |\mathcal{B}_{\mathrm{GC}}| = k + 1$ and
$|\mathcal{B}_{\mathrm{mix}}| = m_k = |\mathcal{A}_k| - 2(k + 1)$. -/
def detBinCard (k : ℕ) : DetBin → ℕ
  | .pureAT => k + 1
  | .mixed => (compositeAlphabet k).card - 2 * (k + 1)
  | .pureGC => k + 1

/-- Definitional expansion of `detBinCard`. -/
theorem detBinCard_def (k : ℕ) (d : DetBin) :
    detBinCard k d =
      match d with
      | .pureAT => k + 1
      | .mixed => (compositeAlphabet k).card - 2 * (k + 1)
      | .pureGC => k + 1 := by rfl

@[simp]
theorem detBinCard_pureAT (k : ℕ) : detBinCard k .pureAT = k + 1 := by rfl

@[simp]
theorem detBinCard_mixed (k : ℕ) :
    detBinCard k .mixed = (compositeAlphabet k).card - 2 * (k + 1) := by rfl

@[simp]
theorem detBinCard_pureGC (k : ℕ) : detBinCard k .pureGC = k + 1 := by rfl

/-- For positive resolution $k > 0$, the sum of $|\mathcal{B}_i|$ over all probability bins $i$
mapping to $d \in \mathrm{DetBin}$ equals `detBinCard k d`. -/
theorem sum_card_probabilityBin_toDetBin {k : ℕ} (hk : 0 < k) (d : DetBin) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ toDetBin i = d),
        (probabilityBin k i).card =
      detBinCard k d := by
  have hpureAT :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ toDetBin i = .pureAT),
          (probabilityBin k i).card = k + 1 := by
    have hset : Finset.univ.filter (fun i : Fin (k + 1) ↦ toDetBin i = .pureAT) = {0} := by
      ext i; simp
    rw [hset, Finset.sum_singleton, card_probabilityBin_zero]
  have hpureGC :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ toDetBin i = .pureGC),
          (probabilityBin k i).card = k + 1 := by
    have hset :
        Finset.univ.filter (fun i : Fin (k + 1) ↦ toDetBin i = .pureGC) = {Fin.last k} := by
      ext i; simp [toDetBin_eq_pureGC_iff hk]
    rw [hset, Finset.sum_singleton, card_probabilityBin_last]
  cases d with
  | pureAT => exact hpureAT
  | pureGC => exact hpureGC
  | mixed =>
    have htot :
        ∑ d : DetBin,
            ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ toDetBin i = d),
              (probabilityBin k i).card =
          (compositeAlphabet k).card := by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _),
        sum_card_probabilityBin, card_compositeAlphabet]
    rw [sum_detBin, hpureAT, hpureGC] at htot
    rw [detBinCard_mixed]; omega

/-- Deterministic 3-bin window compliance: a length-$w$ 3-bin tuple
$d \in \{\mathrm{pureAT}, \mathrm{mixed}, \mathrm{pureGC}\}^w$ is admissible at $\epsilon = 0$
if and only if it contains at least $w\alpha$ pure G/C symbols and at most $w\beta$ symbols
that are not pure A/T. -/
def CompliesDetBinWindow (w : ℕ) (α β : ℝ) (d : Fin w → DetBin) : Prop :=
  (w : ℝ) * α ≤ ((Finset.univ.filter fun j : Fin w ↦ d j = .pureGC).card : ℝ) ∧
    ((Finset.univ.filter fun j : Fin w ↦ d j ≠ .pureAT).card : ℝ) ≤ (w : ℝ) * β

/-- Definitional expansion of `CompliesDetBinWindow`. -/
theorem compliesDetBinWindow_def (w : ℕ) (α β : ℝ) (d : Fin w → DetBin) :
    CompliesDetBinWindow w α β d =
      ((w : ℝ) * α ≤ ((Finset.univ.filter fun j : Fin w ↦ d j = .pureGC).card : ℝ) ∧
        ((Finset.univ.filter fun j : Fin w ↦ d j ≠ .pureAT).card : ℝ) ≤ (w : ℝ) * β) := by rfl

@[simp, grind =]
theorem compliesDetBinWindow_iff (w : ℕ) (α β : ℝ) (d : Fin w → DetBin) :
    CompliesDetBinWindow w α β d ↔
      (w : ℝ) * α ≤ ((Finset.univ.filter fun j : Fin w ↦ d j = .pureGC).card : ℝ) ∧
        ((Finset.univ.filter fun j : Fin w ↦ d j ≠ .pureAT).card : ℝ) ≤ (w : ℝ) * β := by rfl

private def repCompositeSymbol (k : ℕ) (i : Fin (k + 1)) : CompositeSymbol k :=
  ((probabilityBinEquiv k i).symm (0, 0)).1

@[simp]
private lemma binIndex_repCompositeSymbol (k : ℕ) (i : Fin (k + 1)) :
    (repCompositeSymbol k i).binIndex = i :=
  mem_probabilityBin.mp ((probabilityBinEquiv k i).symm (0, 0)).2

@[simp]
private lemma gcCount_repCompositeSymbol (k : ℕ) (i : Fin (k + 1)) :
    (repCompositeSymbol k i).gcCount = i.1 :=
  mem_probabilityBin_iff_gcCount.mp ((probabilityBinEquiv k i).symm (0, 0)).2

/-- For positive resolution $k > 0$, a length-$w$ bin sequence $b : \mathrm{Fin}\ w \to
\mathrm{Fin}\ (k + 1)$ has zero GC violation probability ($\le 0$) if and only if its 3-bin
projection `toDetBin ∘ b` satisfies `CompliesDetBinWindow w α β`. -/
theorem binGCViolationProb_le_zero_iff_compliesDetBinWindow {k w : ℕ} (hk : 0 < k)
    (α β : ℝ) (b : Fin w → Fin (k + 1)) :
    binGCViolationProb α β b ≤ 0 ↔ CompliesDetBinWindow w α β (toDetBin ∘ b) := by
  let S : Fin w → CompositeSymbol k := fun j ↦ repCompositeSymbol k (b j)
  have hprob : binGCViolationProb α β b = gcViolationProb α β S := by
    rw [gcViolationProb_eq_binGCViolationProb]; simp [S]
  rw [hprob, ← compliesProbGC_iff, compliesProbGC_zero_iff_compliesDetGC hk,
    compliesDetGC_iff, compliesDetBinWindow_iff]
  have hmin : ∑ j : Fin w, ((S j).indMin : ℝ) =
      ((Finset.univ.filter fun j : Fin w ↦ (toDetBin ∘ b) j = .pureGC).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [S, Function.comp_apply, CompositeSymbol.indMin_def,
      gcCount_repCompositeSymbol, toDetBin_eq_pureGC_iff hk, Fin.ext_iff, Fin.val_last]
  have hmax : ∑ j : Fin w, ((S j).indMax : ℝ) =
      ((Finset.univ.filter fun j : Fin w ↦ (toDetBin ∘ b) j ≠ .pureAT).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [S, Function.comp_apply, CompositeSymbol.indMax_def,
      gcCount_repCompositeSymbol, ne_eq, toDetBin_eq_pureAT_iff, Fin.ext_iff, Fin.val_zero,
      Nat.pos_iff_ne_zero]
  rw [hmin, hmax]

/-- State projection $\pi : \mathrm{WindowState}\ k\ w \to \mathrm{DetWindowState}\ w$ mapping
each $(w-1)$-tuple of probability bins to its 3-bin deterministic class tuple. -/
def toDetWindowState {k w : ℕ} (s : WindowState k w) : DetWindowState w := toDetBin ∘ s

/-- Definitional expansion of `toDetWindowState`. -/
theorem toDetWindowState_def {k w : ℕ} (s : WindowState k w) :
    toDetWindowState s = toDetBin ∘ s := by rfl

@[simp]
theorem toDetWindowState_apply {k w : ℕ} (s : WindowState k w) (j : Fin (w - 1)) :
    toDetWindowState s j = toDetBin (s j) := by rfl

/-- Shift-overlap condition on deterministic 3-bin window states. -/
def IsDetWindowOverlap {w : ℕ} (d d' : DetWindowState w) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < w - 1), d ⟨j + 1, hj⟩ = d' ⟨j, by omega⟩

/-- Definitional expansion of `IsDetWindowOverlap`. -/
theorem isDetWindowOverlap_def {w : ℕ} (d d' : DetWindowState w) :
    IsDetWindowOverlap d d' =
      (∀ (j : ℕ) (hj : j + 1 < w - 1), d ⟨j + 1, hj⟩ = d' ⟨j, by omega⟩) := by rfl

@[simp, grind =]
theorem isDetWindowOverlap_iff {w : ℕ} (d d' : DetWindowState w) :
    IsDetWindowOverlap d d' ↔
      ∀ (j : ℕ) (hj : j + 1 < w - 1), d ⟨j + 1, hj⟩ = d' ⟨j, by omega⟩ := by rfl

/-- Decidability of the deterministic shift-overlap relation `IsDetWindowOverlap`. -/
instance instDecidableIsDetWindowOverlap {w : ℕ} (d d' : DetWindowState w) :
    Decidable (IsDetWindowOverlap d d') :=
  decidable_of_iff (∀ j : Fin (w - 2), d ⟨j.1 + 1, by omega⟩ = d' ⟨j.1, by omega⟩)
    ⟨fun h ↦ (isDetWindowOverlap_iff d d').mpr fun j hj ↦ h ⟨j, by omega⟩,
     fun h j ↦ (isDetWindowOverlap_iff d d').mp h j.1 (by omega)⟩

/-- Extending a length-$(w-1)$ deterministic 3-bin state $d$ by appending a new bin $x$ at the end
to form a length-$w$ 3-bin window. -/
def extendDetWindowState {w : ℕ} (d : DetWindowState w) (x : DetBin) (j : Fin w) : DetBin :=
  if h : j.1 < w - 1 then d ⟨j.1, h⟩ else x

/-- Definitional expansion of `extendDetWindowState`. -/
theorem extendDetWindowState_def {w : ℕ} (d : DetWindowState w) (x : DetBin) (j : Fin w) :
    extendDetWindowState d x j = if h : j.1 < w - 1 then d ⟨j.1, h⟩ else x := by rfl

@[simp]
theorem toDetBin_comp_extendWindowState {k w : ℕ} (s : WindowState k w) (b : Fin (k + 1)) :
    toDetBin ∘ extendWindowState s b =
      extendDetWindowState (toDetWindowState s) (toDetBin b) := by
  funext j
  simp only [Function.comp_apply, extendWindowState_def, extendDetWindowState_def]
  split_ifs <;> rfl

/-- Valid directed edge predicate in the reduced 3-bin deterministic sliding-window graph. -/
def IsValidDetWindowEdge {w : ℕ} (hw : 2 ≤ w) (α β : ℝ) (d d' : DetWindowState w) : Prop :=
  IsDetWindowOverlap d d' ∧
    CompliesDetBinWindow w α β (extendDetWindowState d (d' ⟨w - 2, by omega⟩))

/-- Definitional expansion of `IsValidDetWindowEdge`. -/
theorem isValidDetWindowEdge_def {w : ℕ} (hw : 2 ≤ w) (α β : ℝ) (d d' : DetWindowState w) :
    IsValidDetWindowEdge hw α β d d' =
      (IsDetWindowOverlap d d' ∧
        CompliesDetBinWindow w α β (extendDetWindowState d (d' ⟨w - 2, by omega⟩))) := by rfl

@[simp, grind =]
theorem isValidDetWindowEdge_iff {w : ℕ} (hw : 2 ≤ w) (α β : ℝ) (d d' : DetWindowState w) :
    IsValidDetWindowEdge hw α β d d' ↔
      IsDetWindowOverlap d d' ∧
        CompliesDetBinWindow w α β (extendDetWindowState d (d' ⟨w - 2, by omega⟩)) := by rfl

/-- The reduced $3^{w-1} \times 3^{w-1}$ weighted transition matrix $T_0^{\mathrm{red}}$ over the
3-bin deterministic partition. -/
noncomputable def detWindowTransitionMatrix (k w : ℕ) (hw : 2 ≤ w) (α β : ℝ) :
    Matrix (DetWindowState w) (DetWindowState w) ℝ := by
  classical exact fun d d' ↦
    if IsDetWindowOverlap d d' ∧
        CompliesDetBinWindow w α β (extendDetWindowState d (d' ⟨w - 2, by omega⟩)) then
      (detBinCard k (d' ⟨w - 2, by omega⟩) : ℝ)
    else 0

/-- Definitional formula for `detWindowTransitionMatrix`. -/
theorem detWindowTransitionMatrix_def (k w : ℕ) (hw : 2 ≤ w) (α β : ℝ) :
    detWindowTransitionMatrix k w hw α β = by
      classical exact fun d d' ↦
        if IsDetWindowOverlap d d' ∧
            CompliesDetBinWindow w α β (extendDetWindowState d (d' ⟨w - 2, by omega⟩)) then
          (detBinCard k (d' ⟨w - 2, by omega⟩) : ℝ)
        else 0 := by rfl

@[simp]
theorem detWindowTransitionMatrix_apply (k w : ℕ) (hw : 2 ≤ w) (α β : ℝ)
    (d d' : DetWindowState w) [Decidable (IsDetWindowOverlap d d' ∧
      CompliesDetBinWindow w α β (extendDetWindowState d (d' ⟨w - 2, by omega⟩)))] :
    detWindowTransitionMatrix k w hw α β d d' =
      if IsDetWindowOverlap d d' ∧
          CompliesDetBinWindow w α β (extendDetWindowState d (d' ⟨w - 2, by omega⟩)) then
        (detBinCard k (d' ⟨w - 2, by omega⟩) : ℝ)
      else 0 := by
  rw [detWindowTransitionMatrix_def]; dsimp; split_ifs <;> rfl

/-- Every entry of the reduced deterministic transition matrix is nonnegative. -/
theorem detWindowTransitionMatrix_nonneg (k w : ℕ) (hw : 2 ≤ w) (α β : ℝ)
    (d d' : DetWindowState w) :
    0 ≤ detWindowTransitionMatrix k w hw α β d d' := by
  classical rw [detWindowTransitionMatrix_apply]; split_ifs <;> positivity

/-- The reduced initial length-$(w-1)$ prefix weight vector over the 3-bin partition. -/
def detWindowInitWeights (k w : ℕ) (d : DetWindowState w) : ℝ :=
  ∏ j : Fin (w - 1), (detBinCard k (d j) : ℝ)

/-- Definitional formula for `detWindowInitWeights`. -/
theorem detWindowInitWeights_def (k w : ℕ) (d : DetWindowState w) :
    detWindowInitWeights k w d = ∏ j : Fin (w - 1), (detBinCard k (d j) : ℝ) := by rfl

/-- The reduced valid length-$w$ sequence count vector
$v^{(w),\mathrm{red}}_0 = u^{\mathrm{red}} T_0^{\mathrm{red}}$. -/
noncomputable def detWindowValidVec (k w : ℕ) (hw : 2 ≤ w) (α β : ℝ) : DetWindowState w → ℝ :=
  Matrix.vecMul (detWindowInitWeights k w) (detWindowTransitionMatrix k w hw α β)

/-- Definitional formula for `detWindowValidVec`. -/
theorem detWindowValidVec_def (k w : ℕ) (hw : 2 ≤ w) (α β : ℝ) :
    detWindowValidVec k w hw α β =
      Matrix.vecMul (detWindowInitWeights k w) (detWindowTransitionMatrix k w hw α β) := by rfl

private def shiftWindowState {k w : ℕ} (s : WindowState k w) (b : Fin (k + 1)) :
    WindowState k w :=
  fun j ↦ if h : j.1 + 1 < w - 1 then s ⟨j.1 + 1, h⟩ else b

private lemma isWindowOverlap_shiftWindowState {k w : ℕ} (s : WindowState k w)
    (b : Fin (k + 1)) : IsWindowOverlap s (shiftWindowState s b) :=
  (isWindowOverlap_iff _ _).mpr fun j hj ↦ by simp [shiftWindowState, hj]

@[simp]
private lemma shiftWindowState_last {k w : ℕ} (hw : 2 ≤ w) (s : WindowState k w)
    (b : Fin (k + 1)) : shiftWindowState s b ⟨w - 2, by omega⟩ = b := by
  have hnot : ¬ (w - 2) + 1 < w - 1 := by omega
  simp [shiftWindowState, hnot]

private lemma eq_shiftWindowState_of_isWindowOverlap {k w : ℕ} (hw : 2 ≤ w)
    {s s' : WindowState k w} (hov : IsWindowOverlap s s') :
    s' = shiftWindowState s (s' ⟨w - 2, by omega⟩) := by
  have hov' := (isWindowOverlap_iff s s').mp hov
  funext ⟨j, hj⟩
  by_cases hlt : j + 1 < w - 1
  · simp [shiftWindowState, hlt, hov' j hlt]
  · have h_eq : (⟨j, hj⟩ : Fin (w - 1)) = ⟨w - 2, by omega⟩ := by ext; dsimp; omega
    simp [shiftWindowState, hlt, h_eq]

private def shiftWindowStateEmbedding {k w : ℕ} (hw : 2 ≤ w) (s : WindowState k w) :
    Fin (k + 1) ↪ WindowState k w where
  toFun b := shiftWindowState s b
  inj' b₁ b₂ h := by simpa [shiftWindowState_last hw] using congrFun h ⟨w - 2, by omega⟩

private lemma toDetWindowState_shiftWindowState_eq_iff {k w : ℕ} (hw : 2 ≤ w)
    (s : WindowState k w) (b : Fin (k + 1)) (d' : DetWindowState w) :
    toDetWindowState (shiftWindowState s b) = d' ↔
      IsDetWindowOverlap (toDetWindowState s) d' ∧ toDetBin b = d' ⟨w - 2, by omega⟩ := by
  rw [funext_iff, isDetWindowOverlap_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ by simpa [shiftWindowState, hj] using h ⟨j, by omega⟩,
    by simpa [shiftWindowState_last hw] using h ⟨w - 2, by omega⟩⟩, ?_⟩
  rintro ⟨hov, hlast⟩ ⟨j, hj⟩
  by_cases hlt : j + 1 < w - 1
  · simpa [shiftWindowState, hlt] using hov j hlt
  · obtain rfl : j = w - 2 := by omega
    simpa [shiftWindowState_last hw] using hlast

/-- Exact Markov state lumping between the full $(k+1)^{w-1}$-state transition matrix $T_0$ at
$\epsilon = 0$ and the reduced $3^{w-1}$-state deterministic transition matrix
$T_0^{\mathrm{red}}$. -/
theorem sum_windowTransitionMatrix_zero_toDetWindowState {k w : ℕ} (hk : 0 < k) (hw : 2 ≤ w)
    (α β : ℝ) (s : WindowState k w) (d' : DetWindowState w) :
    ∑ s' ∈ Finset.univ.filter (fun s' : WindowState k w ↦ toDetWindowState s' = d'),
        windowTransitionMatrix k w hw α β 0 s s' =
      detWindowTransitionMatrix k w hw α β (toDetWindowState s) d' := by
  classical
  rw [Finset.sum_filter]
  have hsub :
      ∑ s' : WindowState k w,
          (if toDetWindowState s' = d' then
            windowTransitionMatrix k w hw α β 0 s s'
          else 0) =
        ∑ s' ∈ (Finset.univ : Finset (Fin (k + 1))).map (shiftWindowStateEmbedding hw s),
          (if toDetWindowState s' = d' then
            windowTransitionMatrix k w hw α β 0 s s'
          else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun s' _ hs' ↦ ?_).symm
    split_ifs with hmem
    · rw [windowTransitionMatrix_apply]
      have hnot_ov : ¬ IsWindowOverlap s s' := fun hov ↦
        hs' (Finset.mem_map.mpr ⟨s' ⟨w - 2, by omega⟩, Finset.mem_univ _,
          (eq_shiftWindowState_of_isWindowOverlap hw hov).symm⟩)
      simp only [hnot_ov, false_and, ↓reduceIte]
    · rfl
  rw [hsub, Finset.sum_map, detWindowTransitionMatrix_apply]
  have hcongr (b : Fin (k + 1)) :
      (if toDetWindowState (shiftWindowStateEmbedding hw s b) = d' then
        windowTransitionMatrix k w hw α β 0 s (shiftWindowStateEmbedding hw s b)
      else 0) =
        if (IsDetWindowOverlap (toDetWindowState s) d' ∧
            CompliesDetBinWindow w α β
              (extendDetWindowState (toDetWindowState s) (d' ⟨w - 2, by omega⟩))) ∧
            toDetBin b = d' ⟨w - 2, by omega⟩ then
          ((probabilityBin k b).card : ℝ)
        else 0 := by
    change (if toDetWindowState (shiftWindowState s b) = d' then
      windowTransitionMatrix k w hw α β 0 s (shiftWindowState s b) else 0) = _
    simp only [toDetWindowState_shiftWindowState_eq_iff hw, windowTransitionMatrix_apply,
      isWindowOverlap_shiftWindowState, shiftWindowState_last hw, true_and,
      binGCViolationProb_le_zero_iff_compliesDetBinWindow hk,
      toDetBin_comp_extendWindowState]
    by_cases h1 : IsDetWindowOverlap (toDetWindowState s) d'
    · by_cases h2 : toDetBin b = d' ⟨w - 2, by omega⟩ <;>
        simp only [h1, h2, and_true, and_false, true_and, ↓reduceIte]
    · simp only [h1, false_and, ↓reduceIte]
  simp_rw [hcongr]
  by_cases hedge :
      IsDetWindowOverlap (toDetWindowState s) d' ∧
        CompliesDetBinWindow w α β
          (extendDetWindowState (toDetWindowState s) (d' ⟨w - 2, by omega⟩))
  · simp only [hedge, true_and, ↓reduceIte]
    rw [← sum_card_probabilityBin_toDetBin hk (d' ⟨w - 2, by omega⟩),
      Nat.cast_sum, Finset.sum_filter]
  · simp only [hedge, false_and, ↓reduceIte, Finset.sum_const_zero]

private lemma sum_pow_windowTransitionMatrix_zero_toDetWindowState {k w : ℕ} (hk : 0 < k)
    (hw : 2 ≤ w) (α β : ℝ) (m : ℕ) (s : WindowState k w) (d' : DetWindowState w) :
    ∑ s' ∈ Finset.univ.filter (fun s' : WindowState k w ↦ toDetWindowState s' = d'),
        ((windowTransitionMatrix k w hw α β 0) ^ m) s s' =
      ((detWindowTransitionMatrix k w hw α β) ^ m) (toDetWindowState s) d' := by
  induction m generalizing d' with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : toDetWindowState s = d'
    · subst h; simp only [↓reduceIte]
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'; simp [Ne.symm hs']
      · intro hs; exact (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩)).elim
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun s' hs' ↦ ?_
      have hne : s ≠ s' := fun heq ↦ h (heq ▸ (Finset.mem_filter.mp hs').2)
      simp [hne]
  | succ m ih =>
    simp_rw [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
    have hstep :
        ∑ s₁ : WindowState k w,
            ∑ x ∈ Finset.univ.filter (fun s' : WindowState k w ↦ toDetWindowState s' = d'),
              ((windowTransitionMatrix k w hw α β 0) ^ m) s s₁ *
                windowTransitionMatrix k w hw α β 0 s₁ x =
          ∑ s₁ : WindowState k w,
            ((windowTransitionMatrix k w hw α β 0) ^ m) s s₁ *
              detWindowTransitionMatrix k w hw α β (toDetWindowState s₁) d' := by
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [← Finset.mul_sum, sum_windowTransitionMatrix_zero_toDetWindowState hk hw α β s₁ d']
    rw [hstep,
      ← Finset.sum_fiberwise_of_maps_to (g := toDetWindowState) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    have hfactor :
        ∑ s₁ ∈ Finset.univ.filter (fun s₁ : WindowState k w ↦ toDetWindowState s₁ = d₁),
            ((windowTransitionMatrix k w hw α β 0) ^ m) s s₁ *
              detWindowTransitionMatrix k w hw α β (toDetWindowState s₁) d' =
          (∑ s₁ ∈ Finset.univ.filter (fun s₁ : WindowState k w ↦ toDetWindowState s₁ = d₁),
            ((windowTransitionMatrix k w hw α β 0) ^ m) s s₁) *
              detWindowTransitionMatrix k w hw α β d₁ d' := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s₁ hs₁ ↦ by rw [(Finset.mem_filter.mp hs₁).2]
    rw [hfactor, ih d₁]

private lemma rowSum_pow_windowTransitionMatrix_zero_eq {k w : ℕ} (hk : 0 < k) (hw : 2 ≤ w)
    (α β : ℝ) (m : ℕ) (s : WindowState k w) :
    ∑ s' : WindowState k w, ((windowTransitionMatrix k w hw α β 0) ^ m) s s' =
      ∑ d' : DetWindowState w,
        ((detWindowTransitionMatrix k w hw α β) ^ m) (toDetWindowState s) d' := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := toDetWindowState) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun d' _ ↦
    sum_pow_windowTransitionMatrix_zero_toDetWindowState hk hw α β m s d'

private lemma sum_windowInitWeights_toDetWindowState {k w : ℕ} (hk : 0 < k)
    (d : DetWindowState w) :
    ∑ s ∈ Finset.univ.filter (fun s : WindowState k w ↦ toDetWindowState s = d),
        windowInitWeights k w s =
      detWindowInitWeights k w d := by
  classical
  have hpi :
      Finset.univ.filter (fun s : WindowState k w ↦ toDetWindowState s = d) =
        Fintype.piFinset (fun j : Fin (w - 1) ↦
          Finset.univ.filter (fun i : Fin (k + 1) ↦ toDetBin i = d j)) := by
    ext s; simp [Fintype.mem_piFinset, funext_iff]
  rw [hpi, detWindowInitWeights_def]
  simp only [windowInitWeights_def]
  rw [← (Finset.prod_univ_sum
    (t := fun j : Fin (w - 1) ↦ Finset.univ.filter (fun i : Fin (k + 1) ↦ toDetBin i = d j))
    (f := fun _ i ↦ ((probabilityBin k i).card : ℝ)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact_mod_cast sum_card_probabilityBin_toDetBin hk (d j)

/-- For $k \ge 1$, $w \ge 2$, and $n \ge w$, the number of valid length-$n$ composite sequences at
$\epsilon = 0$ equals the reduced $3^{w-1}$-state transfer-matrix product
$|\mathcal{V}_{\mathrm{w-GC}}(0)| =
v^{(w),\mathrm{red}}_0 (T_0^{\mathrm{red}})^{n - w} \mathbf{1}^T$. -/
theorem card_validWindowGCSeqs_zero_eq_detVecMul (k n w : ℕ) (hk : 0 < k) (hw : 2 ≤ w)
    (hn : w ≤ n) (α β : ℝ) :
    ((validWindowGCSeqs k n w α β 0).card : ℝ) =
      dotProduct
        (Matrix.vecMul (detWindowValidVec k w hw α β)
          ((detWindowTransitionMatrix k w hw α β) ^ (n - w)))
        (fun _ ↦ 1) := by
  rw [card_validWindowGCSeqs_eq_initWeights_vecMul k n w hw hn α β 0,
    detWindowValidVec_def, Matrix.vecMul_vecMul, ← pow_succ',
    dotProduct_vecMul_one, dotProduct_vecMul_one]
  simp_rw [rowSum_pow_windowTransitionMatrix_zero_eq hk hw α β (n - w + 1)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := toDetWindowState) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hfactor :
      ∑ s ∈ Finset.univ.filter (fun s : WindowState k w ↦ toDetWindowState s = d),
          windowInitWeights k w s *
            ∑ d' : DetWindowState w,
              ((detWindowTransitionMatrix k w hw α β) ^ (n - w + 1)) (toDetWindowState s) d' =
        (∑ s ∈ Finset.univ.filter (fun s : WindowState k w ↦ toDetWindowState s = d),
          windowInitWeights k w s) *
            ∑ d' : DetWindowState w,
              ((detWindowTransitionMatrix k w hw α β) ^ (n - w + 1)) d d' := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hfactor, sum_windowInitWeights_toDetWindowState hk d]

private lemma toDetBin_surjective {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (toDetBin (k := k)) := by
  intro d
  cases d with
  | pureAT => exact ⟨0, by simp [toDetBin_def]⟩
  | mixed =>
    have hne : (1 : ℕ) ≠ k := by omega
    exact ⟨⟨1, by omega⟩, by simp [toDetBin_def, hne]⟩
  | pureGC => exact ⟨Fin.last k, (toDetBin_eq_pureGC_iff (by omega) (Fin.last k)).mpr rfl⟩

private lemma toDetWindowState_surjective {k w : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (toDetWindowState (k := k) (w := w)) := by
  intro d
  choose f hf using toDetBin_surjective hk
  exact ⟨fun j ↦ f (d j), funext fun j ↦ hf (d j)⟩

section DetPerronRoot

attribute [local instance] Matrix.linftyOpNormedRing

private lemma linfty_opNorm_windowTransitionMatrix_zero_pow_eq {k w : ℕ} (hk : 2 ≤ k)
    (hw : 2 ≤ w) (α β : ℝ) (m : ℕ) :
    ‖((windowTransitionMatrix k w hw α β 0).map Complex.ofReal) ^ m‖ =
      ‖((detWindowTransitionMatrix k w hw α β).map Complex.ofReal) ^ m‖ := by
  have hk0 : 0 < k := by omega
  have hA := windowTransitionMatrix_nonneg k w hw α β 0
  have hB := detWindowTransitionMatrix_nonneg k w hw α β
  apply le_antisymm
  · obtain ⟨s₀, hs₀⟩ := exists_rowSum_pow_eq_linfty_opNorm hA m
    rw [hs₀, rowSum_pow_windowTransitionMatrix_zero_eq hk0 hw α β m s₀]
    exact rowSum_pow_le_linfty_opNorm hB m (toDetWindowState s₀)
  · obtain ⟨d₀, hd₀⟩ := exists_rowSum_pow_eq_linfty_opNorm hB m
    obtain ⟨s₀, rfl⟩ := toDetWindowState_surjective hk d₀
    rw [hd₀, ← rowSum_pow_windowTransitionMatrix_zero_eq hk0 hw α β m s₀]
    exact rowSum_pow_le_linfty_opNorm hA m s₀

/-- For resolution $k \ge 2$ and window length $w \ge 2$, the Perron root of the full
$(k+1)^{w-1} \times (k+1)^{w-1}$ transition matrix $T_0$ at $\epsilon = 0$ equals the Perron root
of the reduced $3^{w-1} \times 3^{w-1}$ transition matrix $T_0^{\mathrm{red}}$. -/
theorem perronRoot_windowTransitionMatrix_zero_eq_detWindowTransitionMatrix
    (k w : ℕ) (hk : 2 ≤ k) (hw : 2 ≤ w) (α β : ℝ) :
    Matrix.perronRoot (windowTransitionMatrix k w hw α β 0) =
      Matrix.perronRoot (detWindowTransitionMatrix k w hw α β) := by
  have h1 : Tendsto
      (fun m : ℕ ↦ ‖((windowTransitionMatrix k w hw α β 0).map Complex.ofReal) ^ m‖ ^ (m : ℝ)⁻¹)
      atTop (nhds (Matrix.perronRoot (windowTransitionMatrix k w hw α β 0))) := by
    rw [Matrix.perronRoot_eq_gelfandRadius]; exact tendsto_gelfandRadius _
  have h2 : Tendsto
      (fun m : ℕ ↦ ‖((detWindowTransitionMatrix k w hw α β).map Complex.ofReal) ^ m‖ ^ (m : ℝ)⁻¹)
      atTop (nhds (Matrix.perronRoot (detWindowTransitionMatrix k w hw α β))) := by
    rw [Matrix.perronRoot_eq_gelfandRadius]; exact tendsto_gelfandRadius _
  simp_rw [linfty_opNorm_windowTransitionMatrix_zero_pow_eq hk hw α β] at h1
  exact tendsto_nhds_unique h1 h2

end DetPerronRoot

/-- For $k \ge 2$ and $w \ge 2$, if the Perron root $\lambda(T_0^{\mathrm{red}})$ of the reduced
$3^{w-1} \times 3^{w-1}$ deterministic transition matrix is strictly positive, then the
deterministic sliding-window GC capacity satisfies
$\lim_{n \to \infty} \frac{1}{n} \log_2 |\mathcal{V}_{\mathrm{w-GC}}(0)| =
\log_2 \lambda(T_0^{\mathrm{red}})$. -/
theorem tendsto_det_window_capacity (k w : ℕ) (hk : 2 ≤ k) (hw : 2 ≤ w) (α β : ℝ)
    (hpos : 0 < Matrix.perronRoot (detWindowTransitionMatrix k w hw α β)) :
    Tendsto
      (fun n : ℕ ↦ Real.logb 2 ((validWindowGCSeqs k n w α β 0).card : ℝ) / (n : ℝ))
      atTop
      (nhds (Real.logb 2 (Matrix.perronRoot (detWindowTransitionMatrix k w hw α β)))) := by
  have heq := perronRoot_windowTransitionMatrix_zero_eq_detWindowTransitionMatrix k w hk hw α β
  rw [← heq] at hpos ⊢
  exact tendsto_window_prob_capacity k w hw α β 0 hpos

/-- Deterministic sliding-window capacity in `HasConstrainedCapacity` form: for $k \ge 2$ and
$w \ge 2$, when $\lambda(T_0^{\mathrm{red}}) > 0$, the valid deterministic $w$-windowed codebooks
have constrained capacity $\log_2 \lambda(T_0^{\mathrm{red}})$. -/
theorem hasConstrainedCapacity_validWindowGCSeqs_zero (k w : ℕ) (hk : 2 ≤ k) (hw : 2 ≤ w)
    (α β : ℝ) (hpos : 0 < Matrix.perronRoot (detWindowTransitionMatrix k w hw α β)) :
    HasConstrainedCapacity (fun n ↦ validWindowGCSeqs k n w α β 0)
      (Real.logb 2 (Matrix.perronRoot (detWindowTransitionMatrix k w hw α β))) :=
  tendsto_det_window_capacity k w hk hw α β hpos

/-- For $k \ge 2$, $w \ge 2$, and $\lambda(T_0^{\mathrm{red}}) > 0$, the deterministic
sliding-window capacity equals $C_{\mathrm{w-GC}}(0) = \log_2 \lambda(T_0^{\mathrm{red}})$. -/
theorem windowGCCapacity_zero_eq_logb_perronRoot (k w : ℕ) (hk : 2 ≤ k) (hw : 2 ≤ w) (α β : ℝ)
    (hpos : 0 < Matrix.perronRoot (detWindowTransitionMatrix k w hw α β)) :
    windowGCCapacity k w α β 0 =
      Real.logb 2 (Matrix.perronRoot (detWindowTransitionMatrix k w hw α β)) := by
  rw [windowGCCapacity_def]
  exact (hasConstrainedCapacity_validWindowGCSeqs_zero k w hk hw α β hpos).constrainedCapacity_eq

/-! ### 2. Benchmark Non-Vacuity ($k = 4, w = 5, \alpha = 0.4, \beta = 0.6$) -/

private lemma le_perronRoot_of_two_cycle {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c)
    (x₀ x₁ : ι) (h01 : c ≤ A x₀ x₁) (h10 : c ≤ A x₁ x₀) :
    c ≤ Matrix.perronRoot A := by
  classical
  let J : Set ι := {x₀, x₁}
  have hsub_nn : ∀ x y : J, 0 ≤ Matrix.submatrixClass A J x y := fun x y ↦ by
    rw [Matrix.submatrixClass_apply]; exact hA x.1 y.1
  have hne : Nonempty J := ⟨⟨x₀, Or.inl rfl⟩⟩
  have hrow : ∀ x : J, c ≤ ∑ y : J, Matrix.submatrixClass A J x y := by
    rintro ⟨x, hx | hx⟩
    · subst hx
      calc c ≤ Matrix.submatrixClass A J ⟨x, Or.inl rfl⟩ ⟨x₁, Or.inr rfl⟩ := by
              rw [Matrix.submatrixClass_apply]; exact h01
        _ ≤ ∑ y : J, Matrix.submatrixClass A J ⟨x, Or.inl rfl⟩ y :=
          Finset.single_le_sum (fun y _ ↦ hsub_nn _ y) (Finset.mem_univ _)
    · subst hx
      calc c ≤ Matrix.submatrixClass A J ⟨x, Or.inr rfl⟩ ⟨x₀, Or.inl rfl⟩ := by
              rw [Matrix.submatrixClass_apply]; exact h10
        _ ≤ ∑ y : J, Matrix.submatrixClass A J ⟨x, Or.inr rfl⟩ y :=
          Finset.single_le_sum (fun y _ ↦ hsub_nn _ y) (Finset.mem_univ _)
  exact (Matrix.le_perronRoot_of_le_rowSum hsub_nn hc hrow).trans
    (Matrix.perronRoot_submatrixClass_le hA J)

private def detCycleState0 : DetWindowState 5 := ![.pureAT, .pureGC, .pureAT, .pureGC]

private def detCycleState1 : DetWindowState 5 := ![.pureGC, .pureAT, .pureGC, .pureAT]

private lemma compliesDetBinWindow_detCycle01 :
    CompliesDetBinWindow 5 (0.4 : ℝ) (0.6 : ℝ)
      (extendDetWindowState detCycleState0 (detCycleState1 ⟨3, by decide⟩)) := by
  have h1 :
      (Finset.univ.filter fun j : Fin 5 ↦
        extendDetWindowState detCycleState0 (detCycleState1 ⟨3, by decide⟩) j =
          .pureGC).card = 2 := by
    decide
  have h2 :
      (Finset.univ.filter fun j : Fin 5 ↦
        extendDetWindowState detCycleState0 (detCycleState1 ⟨3, by decide⟩) j ≠
          .pureAT).card = 2 := by
    decide
  rw [compliesDetBinWindow_iff, h1, h2]
  norm_num

private lemma compliesDetBinWindow_detCycle10 :
    CompliesDetBinWindow 5 (0.4 : ℝ) (0.6 : ℝ)
      (extendDetWindowState detCycleState1 (detCycleState0 ⟨3, by decide⟩)) := by
  have h1 :
      (Finset.univ.filter fun j : Fin 5 ↦
        extendDetWindowState detCycleState1 (detCycleState0 ⟨3, by decide⟩) j =
          .pureGC).card = 3 := by
    decide
  have h2 :
      (Finset.univ.filter fun j : Fin 5 ↦
        extendDetWindowState detCycleState1 (detCycleState0 ⟨3, by decide⟩) j ≠
          .pureAT).card = 3 := by
    decide
  rw [compliesDetBinWindow_iff, h1, h2]
  norm_num

/-- Non-vacuity lower bound on the reduced deterministic Perron root at the benchmark parameters
$k = 4, w = 5, \alpha = 0.4, \beta = 0.6$: the alternating 2-cycle between
$(\mathrm{pureAT}, \mathrm{pureGC}, \mathrm{pureAT}, \mathrm{pureGC})$ and
$(\mathrm{pureGC}, \mathrm{pureAT}, \mathrm{pureGC}, \mathrm{pureAT})$ gives
$5 \le \lambda(T_0^{\mathrm{red}})$. -/
theorem five_le_perronRoot_detWindowTransitionMatrix_four_five :
    (5 : ℝ) ≤
      Matrix.perronRoot (detWindowTransitionMatrix 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ)) := by
  classical
  refine le_perronRoot_of_two_cycle
    (detWindowTransitionMatrix_nonneg 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ)) (by norm_num)
    detCycleState0 detCycleState1 ?_ ?_
  · rw [detWindowTransitionMatrix_apply]
    have hov : IsDetWindowOverlap detCycleState0 detCycleState1 := by decide
    have hc : CompliesDetBinWindow 5 (0.4 : ℝ) (0.6 : ℝ)
        (extendDetWindowState detCycleState0 (detCycleState1 ⟨5 - 2, by omega⟩)) :=
      compliesDetBinWindow_detCycle01
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hov, hc⟩).elim]
    norm_num [detCycleState1, detBinCard_pureAT]
  · rw [detWindowTransitionMatrix_apply]
    have hov : IsDetWindowOverlap detCycleState1 detCycleState0 := by decide
    have hc : CompliesDetBinWindow 5 (0.4 : ℝ) (0.6 : ℝ)
        (extendDetWindowState detCycleState1 (detCycleState0 ⟨5 - 2, by omega⟩)) :=
      compliesDetBinWindow_detCycle10
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hov, hc⟩).elim]
    norm_num [detCycleState0, detBinCard_pureGC]

/-- Positivity of the reduced deterministic Perron root $\lambda(T_0^{\mathrm{red}}) > 0$ at the
benchmark parameters $k = 4, w = 5, \alpha = 0.4, \beta = 0.6$. -/
theorem perronRoot_detWindowTransitionMatrix_four_five_pos :
    0 < Matrix.perronRoot (detWindowTransitionMatrix 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ)) :=
  lt_of_lt_of_le (by norm_num) five_le_perronRoot_detWindowTransitionMatrix_four_five

private def probCycleState0 : WindowState 4 5 := ![0, 4, 0, 4]

private def probCycleState1 : WindowState 4 5 := ![4, 0, 4, 0]

private lemma binGCViolationProb_probCycle01 :
    binGCViolationProb (0.4 : ℝ) (0.6 : ℝ)
      (extendWindowState probCycleState0 (probCycleState1 ⟨3, by decide⟩)) = 0 := by
  refine le_antisymm ?_ (binGCViolationProb_nonneg _ _ _)
  rw [binGCViolationProb_le_zero_iff_compliesDetBinWindow (by decide),
    toDetBin_comp_extendWindowState]
  have hs0 : toDetWindowState probCycleState0 = detCycleState0 := by
    funext j; fin_cases j <;> rfl
  have hb1 : toDetBin (probCycleState1 ⟨3, by decide⟩) = detCycleState1 ⟨3, by decide⟩ := rfl
  rw [hs0, hb1]
  exact compliesDetBinWindow_detCycle01

private lemma binGCViolationProb_probCycle10 :
    binGCViolationProb (0.4 : ℝ) (0.6 : ℝ)
      (extendWindowState probCycleState1 (probCycleState0 ⟨3, by decide⟩)) = 0 := by
  refine le_antisymm ?_ (binGCViolationProb_nonneg _ _ _)
  rw [binGCViolationProb_le_zero_iff_compliesDetBinWindow (by decide),
    toDetBin_comp_extendWindowState]
  have hs1 : toDetWindowState probCycleState1 = detCycleState1 := by
    funext j; fin_cases j <;> rfl
  have hb0 : toDetBin (probCycleState0 ⟨3, by decide⟩) = detCycleState0 ⟨3, by decide⟩ := rfl
  rw [hs1, hb0]
  exact compliesDetBinWindow_detCycle10

/-- Non-vacuity lower bound on the probabilistic sliding-window Perron root at the benchmark
parameters $k = 4, w = 5, \alpha = 0.4, \beta = 0.6$ and any $\epsilon \ge 0$: the alternating
2-cycle between $(0, 4, 0, 4)$ and $(4, 0, 4, 0)$ yields $5 \le \lambda(T_\epsilon)$. -/
theorem five_le_perronRoot_windowTransitionMatrix_four_five {ε : ℝ} (hε : 0 ≤ ε) :
    (5 : ℝ) ≤
      Matrix.perronRoot (windowTransitionMatrix 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ) ε) := by
  classical
  refine le_perronRoot_of_two_cycle
    (windowTransitionMatrix_nonneg 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ) ε) (by norm_num)
    probCycleState0 probCycleState1 ?_ ?_
  · rw [windowTransitionMatrix_apply]
    have hov : IsWindowOverlap probCycleState0 probCycleState1 := by decide
    have hle : binGCViolationProb (0.4 : ℝ) (0.6 : ℝ)
        (extendWindowState probCycleState0 (probCycleState1 ⟨5 - 2, by omega⟩)) ≤ ε := by
      change binGCViolationProb (0.4 : ℝ) (0.6 : ℝ)
        (extendWindowState probCycleState0 (probCycleState1 ⟨3, by decide⟩)) ≤ ε
      rw [binGCViolationProb_probCycle01]; exact hε
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hov, hle⟩).elim]
    have hcard : (probabilityBin 4 (probCycleState1 ⟨5 - 2, by omega⟩)).card = 5 := by
      rw [card_probabilityBin]; rfl
    rw [hcard]; norm_num
  · rw [windowTransitionMatrix_apply]
    have hov : IsWindowOverlap probCycleState1 probCycleState0 := by decide
    have hle : binGCViolationProb (0.4 : ℝ) (0.6 : ℝ)
        (extendWindowState probCycleState1 (probCycleState0 ⟨5 - 2, by omega⟩)) ≤ ε := by
      change binGCViolationProb (0.4 : ℝ) (0.6 : ℝ)
        (extendWindowState probCycleState1 (probCycleState0 ⟨3, by decide⟩)) ≤ ε
      rw [binGCViolationProb_probCycle10]; exact hε
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hov, hle⟩).elim]
    have hcard : (probabilityBin 4 (probCycleState0 ⟨5 - 2, by omega⟩)).card = 5 := by
      rw [card_probabilityBin]; rfl
    rw [hcard]; norm_num

/-- Positivity of the probabilistic sliding-window Perron root $\lambda(T_\epsilon) > 0$ at the
benchmark parameters $k = 4, w = 5, \alpha = 0.4, \beta = 0.6$ for every $\epsilon \ge 0$. -/
theorem perronRoot_windowTransitionMatrix_four_five_pos {ε : ℝ} (hε : 0 ≤ ε) :
    0 < Matrix.perronRoot (windowTransitionMatrix 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ) ε) :=
  lt_of_lt_of_le (by norm_num) (five_le_perronRoot_windowTransitionMatrix_four_five hε)

/-- For the benchmark parameters $k = 4, w = 5, \alpha = 0.4, \beta = 0.6$, the sliding-window
capacity at $\epsilon = 0.05$ coincides with the deterministic baseline capacity at
$\epsilon = 0$. -/
theorem windowGCCapacity_remark16_eq_zero :
    windowGCCapacity 4 5 (0.4 : ℝ) (0.6 : ℝ) (0.05 : ℝ) =
      windowGCCapacity 4 5 (0.4 : ℝ) (0.6 : ℝ) 0 := by
  simp only [windowGCCapacity_def, validWindowGCSeqs_remark16_eq_zero]

/-- For the benchmark parameters $k = 4, w = 5, \alpha = 0.4, \beta = 0.6$, the sliding-window
capacity at $\epsilon = 0.05$ equals $\log_2 \lambda(T_0^{\mathrm{red}})$ of the reduced
3-bin deterministic transition matrix. -/
theorem windowGCCapacity_remark16_eq_logb_det_perronRoot :
    windowGCCapacity 4 5 (0.4 : ℝ) (0.6 : ℝ) (0.05 : ℝ) =
      Real.logb 2 (Matrix.perronRoot
        (detWindowTransitionMatrix 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ))) := by
  rw [windowGCCapacity_remark16_eq_zero,
    windowGCCapacity_zero_eq_logb_perronRoot 4 5 (by decide) (by decide) (0.4 : ℝ) (0.6 : ℝ)
      perronRoot_detWindowTransitionMatrix_four_five_pos]

/-! ### 3. Sliding-Window State Transition Example -/

/-- The current length-$2$ state $(b_1, b_1) = (\mathrm{pureAT}, \mathrm{pureAT})$ for window
length $w = 3$ over the 3-bin alphabet. -/
def example20CurrState : DetWindowState 3 := ![.pureAT, .pureAT]

/-- Definitional expansion of `example20CurrState`. -/
theorem example20CurrState_def : example20CurrState = ![.pureAT, .pureAT] := by rfl

/-- The successor length-$2$ state $(b_1, b_2) = (\mathrm{pureAT}, \mathrm{mixed})$ for window
length $w = 3$ over the 3-bin alphabet. -/
def example20NextState : DetWindowState 3 := ![.pureAT, .mixed]

/-- Definitional expansion of `example20NextState`. -/
theorem example20NextState_def : example20NextState = ![.pureAT, .mixed] := by rfl

/-- For window length $w = 3$, a successor state $d' = (d'_0, d'_1)$ overlaps with the current
state `example20CurrState = (b₁, b₁)` if and only if $d'_0 = b_1 = \mathrm{pureAT}$. -/
theorem isDetWindowOverlap_example20CurrState_iff (d' : DetWindowState 3) :
    IsDetWindowOverlap example20CurrState d' ↔ d' 0 = .pureAT := by
  rw [isDetWindowOverlap_iff]
  constructor
  · intro h; exact (h 0 (by decide)).symm
  · intro h j hj
    obtain rfl : j = 0 := by omega
    exact h.symm

/-- Abstract 3-bin sliding-window transition characterization for $w = 3$: if a local window
constraint $P : (\mathrm{Fin}\ 3 \to \mathrm{DetBin}) \to \mathrm{Prop}$ on extensions of
`example20CurrState` holds only when the appended bin is $b_2 = \mathrm{mixed}$, then a state
$d' : \mathrm{DetWindowState}\ 3$ has both valid overlap with `example20CurrState` and a
$P$-valid length-$3$ window if and only if $d' = \mathrm{example20NextState} = (b_1, b_2)$. -/
theorem isValidDetWindowEdge_example20_iff
    (P : (Fin 3 → DetBin) → Prop)
    (hP : ∀ b : DetBin, P (extendDetWindowState example20CurrState b) ↔ b = .mixed)
    (d' : DetWindowState 3) :
    (IsDetWindowOverlap example20CurrState d' ∧
      P (extendDetWindowState example20CurrState (d' ⟨1, by decide⟩))) ↔
      d' = example20NextState := by
  rw [isDetWindowOverlap_example20CurrState_iff, hP]
  refine ⟨?_, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
  rintro ⟨h0, h1⟩; funext j; fin_cases j
  · exact h0
  · exact h1

/-- Concrete repeated-bin current state $(1, 1) \in \{0, 1, 2\}^2$ for the $w = 3$, $k = 2$
probabilistic sliding-window transition witness. -/
def example20ProbCurrState : WindowState 2 3 := ![1, 1]

/-- Definitional expansion of `example20ProbCurrState`. -/
theorem example20ProbCurrState_def : example20ProbCurrState = ![1, 1] := by rfl

/-- Concrete unique valid successor state $(1, 0) \in \{0, 1, 2\}^2$ for the $w = 3$, $k = 2$,
$\alpha = \beta = 1/3$, $\epsilon = 1/2$ probabilistic sliding-window transition witness. -/
def example20ProbNextState : WindowState 2 3 := ![1, 0]

/-- Definitional expansion of `example20ProbNextState`. -/
theorem example20ProbNextState_def : example20ProbNextState = ![1, 0] := by rfl

private lemma poissonBinomialWeight_fin3_eq (b : Fin 3 → Fin 3) (s : Finset (Fin 3)) :
    (poissonBinomialWeight (fun j : Fin 3 ↦ binProbUnit 2 (b j)) s : ℝ) =
      ((∏ j : Fin 3, if j ∈ s then (b j).1 else 2 - (b j).1 : ℕ) : ℝ) / 8 := by
  classical
  rw [poissonBinomialWeight_def]; push_cast
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, coe_binProbUnit, Nat.cast_ofNat]
  have hcompl : ∏ j ∈ sᶜ, (1 - ((b j).1 : ℝ) / 2) =
      ∏ j ∈ sᶜ, (((2 - (b j).1 : ℕ) : ℝ) / 2) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Nat.cast_sub (Nat.le_of_lt_succ (b j).2)]; ring
  have hprod : (∏ j ∈ s, ((b j).1 : ℝ) / 2) * (∏ j ∈ sᶜ, ((2 - (b j).1 : ℕ) : ℝ) / 2) =
      ∏ j : Fin 3, ((if j ∈ s then (b j).1 else 2 - (b j).1 : ℕ) : ℝ) / 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 3 ↦ j ∈ s)]
    congr 1
    · exact Finset.prod_congr (by ext j; simp) fun j hj ↦ by simp [Finset.mem_filter.mp hj]
    · exact Finset.prod_congr (by ext j; simp) fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hcompl, hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num [Nat.cast_prod]

private lemma binGCViolationProb_fin3_eq (b : Fin 3 → Fin 3) :
    binGCViolationProb (1 / 3 : ℝ) (1 / 3 : ℝ) b =
      (((2 - (b 0).1) * (2 - (b 1).1) * (2 - (b 2).1) +
        (b 0).1 * (b 1).1 * (2 - (b 2).1) +
        (b 0).1 * (2 - (b 1).1) * (b 2).1 +
        (2 - (b 0).1) * (b 1).1 * (b 2).1 +
        (b 0).1 * (b 1).1 * (b 2).1 : ℕ) : ℝ) / 8 := by
  classical
  rw [binGCViolationProb_def, binGCCountMeasure_def, measureReal_def, measureReal_def,
    poissonBinomialMeasure_apply, poissonBinomialMeasure_apply,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal, Set.mem_ofPred_eq]
  have hf1 :
      Finset.univ.filter (fun s : Finset (Fin 3) ↦ (s.card : ℝ) < ((3 : ℕ) : ℝ) * (1 / 3)) =
        Finset.univ.filter (fun s : Finset (Fin 3) ↦ s.card < 1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show ((3 : ℕ) : ℝ) * (1 / 3) = ((1 : ℕ) : ℝ) by norm_num, Nat.cast_lt]
  have hf2 :
      Finset.univ.filter (fun s : Finset (Fin 3) ↦ ((3 : ℕ) : ℝ) * (1 / 3) < (s.card : ℝ)) =
        Finset.univ.filter (fun s : Finset (Fin 3) ↦ 1 < s.card) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show ((3 : ℕ) : ℝ) * (1 / 3) = ((1 : ℕ) : ℝ) by norm_num, Nat.cast_lt]
  rw [hf1, hf2, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
  have hsets :
      Finset.univ.filter (fun s : Finset (Fin 3) ↦ s.card < 1) ∪
          Finset.univ.filter (fun s : Finset (Fin 3) ↦ 1 < s.card) =
        ({∅, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
  rw [hsets]
  simp_rw [poissonBinomialWeight_fin3_eq b]
  rw [← Finset.sum_div]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  push_cast
  simp
  ring

/-- For $k = 2$, $w = 3$, and $\alpha = \beta = 1/3$, appending bin $0$ to state $(1, 1)$ gives
exact GC violation probability $1/2$ (strictly positive yet $\le 1/2$). -/
theorem binGCViolationProb_example20Prob_zero :
    binGCViolationProb (1 / 3 : ℝ) (1 / 3 : ℝ) (![1, 1, 0] : Fin 3 → Fin 3) = 1 / 2 := by
  rw [binGCViolationProb_fin3_eq]; norm_num

/-- For $k = 2$, $w = 3$, and $\alpha = \beta = 1/3$, appending bin $1$ to state $(1, 1)$ gives
exact GC violation probability $5/8 > 1/2$. -/
theorem binGCViolationProb_example20Prob_one :
    binGCViolationProb (1 / 3 : ℝ) (1 / 3 : ℝ) (![1, 1, 1] : Fin 3 → Fin 3) = 5 / 8 := by
  rw [binGCViolationProb_fin3_eq]; norm_num

/-- For $k = 2$, $w = 3$, and $\alpha = \beta = 1/3$, appending bin $2$ to state $(1, 1)$ gives
exact GC violation probability $3/4 > 1/2$. -/
theorem binGCViolationProb_example20Prob_two :
    binGCViolationProb (1 / 3 : ℝ) (1 / 3 : ℝ) (![1, 1, 2] : Fin 3 → Fin 3) = 3 / 4 := by
  rw [binGCViolationProb_fin3_eq]; norm_num

/-- Concrete probabilistic transition-matrix witness for $k = 2$, $w = 3$, $\alpha = \beta = 1/3$,
and $\epsilon = 1/2$: from the repeated-bin state `example20ProbCurrState = ![1, 1]`, the unique
valid transition is to `example20ProbNextState = ![1, 0]` with weight $|\mathcal{B}_0| = 3$. -/
theorem windowTransitionMatrix_example20Prob (s' : WindowState 2 3) :
    windowTransitionMatrix 2 3 (by decide) (1 / 3 : ℝ) (1 / 3 : ℝ) (1 / 2 : ℝ)
        example20ProbCurrState s' =
      if s' = example20ProbNextState then ((probabilityBin 2 0).card : ℝ) else 0 := by
  classical
  rw [windowTransitionMatrix_apply]
  have hov_iff : IsWindowOverlap example20ProbCurrState s' ↔ s' 0 = 1 := by
    rw [isWindowOverlap_iff]
    constructor
    · intro h; exact (h 0 (by decide)).symm
    · intro h j hj
      obtain rfl : j = 0 := by omega
      simpa [example20ProbCurrState_def] using h.symm
  by_cases h0 : s' 0 = 1
  · have hov : IsWindowOverlap example20ProbCurrState s' := hov_iff.mpr h0
    have hcases : s' 1 = 0 ∨ s' 1 = 1 ∨ s' 1 = 2 := by
      generalize s' 1 = v; fin_cases v <;> simp
    rcases hcases with hlast | hlast | hlast
    · have hext : extendWindowState example20ProbCurrState (s' ⟨3 - 2, by omega⟩) =
          ![1, 1, 0] := by
        funext j; fin_cases j <;> simp [example20ProbCurrState_def, hlast]
      have hs' : s' = example20ProbNextState := by
        funext j; fin_cases j
        · exact h0
        · exact hlast
      have hle : binGCViolationProb (1 / 3 : ℝ) (1 / 3 : ℝ)
          (extendWindowState example20ProbCurrState (s' ⟨3 - 2, by omega⟩)) ≤ 1 / 2 := by
        rw [hext, binGCViolationProb_example20Prob_zero]
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hov, hle⟩).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hs').elim]
      change ((probabilityBin 2 (s' 1)).card : ℝ) = ((probabilityBin 2 0).card : ℝ)
      rw [hlast]
    · have hext : extendWindowState example20ProbCurrState (s' ⟨3 - 2, by omega⟩) =
          ![1, 1, 1] := by
        funext j; fin_cases j <;> simp [example20ProbCurrState_def, hlast]
      have hne : s' ≠ example20ProbNextState := fun h ↦ by
        have h1 : s' 1 = 0 := by simpa [example20ProbNextState_def] using congrFun h 1
        rw [hlast] at h1; exact absurd h1 (by decide)
      have hnot : ¬ binGCViolationProb (1 / 3 : ℝ) (1 / 3 : ℝ)
          (extendWindowState example20ProbCurrState (s' ⟨3 - 2, by omega⟩)) ≤ 1 / 2 := by
        rw [hext, binGCViolationProb_example20Prob_one]; norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h.2).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    · have hext : extendWindowState example20ProbCurrState (s' ⟨3 - 2, by omega⟩) =
          ![1, 1, 2] := by
        funext j; fin_cases j <;> simp [example20ProbCurrState_def, hlast]
      have hne : s' ≠ example20ProbNextState := fun h ↦ by
        have h1 : s' 1 = 0 := by simpa [example20ProbNextState_def] using congrFun h 1
        rw [hlast] at h1; exact absurd h1 (by decide)
      have hnot : ¬ binGCViolationProb (1 / 3 : ℝ) (1 / 3 : ℝ)
          (extendWindowState example20ProbCurrState (s' ⟨3 - 2, by omega⟩)) ≤ 1 / 2 := by
        rw [hext, binGCViolationProb_example20Prob_two]; norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h.2).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  · have hnot_ov : ¬ IsWindowOverlap example20ProbCurrState s' := fun h ↦ h0 (hov_iff.mp h)
    have hne : s' ≠ example20ProbNextState := fun h ↦ h0 (by rw [h]; rfl)
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot_ov h.1).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

/-- The unique valid transition from `example20ProbCurrState` to `example20ProbNextState` has
exact nonzero weight $|\mathcal{B}_0| = 3$. -/
theorem windowTransitionMatrix_example20Prob_next :
    windowTransitionMatrix 2 3 (by decide) (1 / 3 : ℝ) (1 / 3 : ℝ) (1 / 2 : ℝ)
      example20ProbCurrState example20ProbNextState = 3 := by
  rw [windowTransitionMatrix_example20Prob]
  simp

end Papers.arxiv_2610_09998
end
