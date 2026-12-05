module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2610_09998.TypeCardinality
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Probabilistic Sliding-Window GC Capacity and Small-$\epsilon$ Threshold

This module formalizes Section III.C (Theorem 15, Equations (9)–(10), and Remark 16), the Proof of
Theorem 15 in Appendix A, and the Appendix B minimum-violation threshold note of H. Bodur,
F. Walter, and A. Wachter-Zeh, *"Probabilistic GC-Constraints for Composite DNA"*
(`arXiv:2610.09998v1`).

## Source correspondence

* Section III.C & Appendix A Proof of Theorem 15:
  * Theorem 15 (`\label{thm:window_prob_capacity}`, Eqs. (9)–(10)): `WindowState`,
    `card_windowState`, `IsWindowOverlap`, `extendWindowState`, `IsValidWindowEdge`,
    `windowTransitionMatrix`, `windowInitWeights`, `windowValidVec`, `validWindowGCSeqs`,
    `trailingWindowState`, `validSeqsWithState`, `card_validSeqsWithState_window`,
    `card_validWindowGCSeqs_eq_vecMul`, `card_validWindowGCSeqs_eq_initWeights_vecMul`,
    `tendsto_window_prob_capacity`, `windowGCCapacity`,
    `hasConstrainedCapacity_validWindowGCSeqs`, `windowGCCapacity_eq_logb_perronRoot`.
  * Remark 16 & Appendix B Threshold Note:
    `binGCViolationProb_le_iff_le_zero_of_lt_min_pos`,
    `windowTransitionMatrix_eq_zero_of_lt_min_pos`, `validWindowGCSeqs_eq_zero_of_lt_min_pos`,
    `remark16Window`, `binGCViolationProb_remark16Window`,
    `lt_binGCViolationProb_remark16Window`, `one_div_sixteen_le_binGCViolationProb_of_pos`,
    `windowTransitionMatrix_remark16_eq_zero`, `validWindowGCSeqs_remark16_eq_zero`.

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_09998

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Sliding-Window State Space, Overlap Graph, and Weighted Transition Matrix -/

/-- A sliding-window state at resolution $k$ and window length $w$ is a $(w-1)$-tuple of
probability-mass bin indices in $\{0, \dots, k\}$. -/
abbrev WindowState (k w : ℕ) : Type := Fin (w - 1) → Fin (k + 1)

/-- The sliding-window state space `WindowState k w` has cardinality $(k + 1)^{w - 1}$. -/
theorem card_windowState (k w : ℕ) :
    Fintype.card (WindowState k w) = (k + 1) ^ (w - 1) := by simp [WindowState]

/-- Condition (i) of Theorem 15: $s = (b_1, \dots, b_{w-1})$ overlaps with $s'$ if
$(b_2, \dots, b_{w-1}) = (b'_1, \dots, b'_{w-2})$. -/
def IsWindowOverlap {k w : ℕ} (s s' : WindowState k w) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < w - 1), s ⟨j + 1, hj⟩ = s' ⟨j, by omega⟩

/-- Definitional expansion of `IsWindowOverlap`. -/
theorem isWindowOverlap_def {k w : ℕ} (s s' : WindowState k w) :
    IsWindowOverlap s s' =
      (∀ (j : ℕ) (hj : j + 1 < w - 1), s ⟨j + 1, hj⟩ = s' ⟨j, by omega⟩) := by rfl

@[simp, grind =]
theorem isWindowOverlap_iff {k w : ℕ} (s s' : WindowState k w) :
    IsWindowOverlap s s' ↔
      ∀ (j : ℕ) (hj : j + 1 < w - 1), s ⟨j + 1, hj⟩ = s' ⟨j, by omega⟩ := by rfl

/-- Decidability of the shift-overlap relation `IsWindowOverlap`. -/
instance instDecidableIsWindowOverlap {k w : ℕ} (s s' : WindowState k w) :
    Decidable (IsWindowOverlap s s') :=
  decidable_of_iff (∀ j : Fin (w - 2), s ⟨j.1 + 1, by omega⟩ = s' ⟨j.1, by omega⟩)
    ⟨fun h ↦ (isWindowOverlap_iff s s').mpr fun j hj ↦ h ⟨j, by omega⟩,
     fun h j ↦ (isWindowOverlap_iff s s').mp h j.1 (by omega)⟩

/-- Extending a length-$(w-1)$ state $s$ by appending a bin index $b$ to form a length-$w$
window. -/
def extendWindowState {k w : ℕ} (s : WindowState k w) (b : Fin (k + 1)) (j : Fin w) :
    Fin (k + 1) :=
  if h : j.1 < w - 1 then s ⟨j.1, h⟩ else b

/-- Definitional expansion of `extendWindowState`. -/
theorem extendWindowState_def {k w : ℕ} (s : WindowState k w) (b : Fin (k + 1)) (j : Fin w) :
    extendWindowState s b j = if h : j.1 < w - 1 then s ⟨j.1, h⟩ else b := by rfl

@[simp]
theorem extendWindowState_of_lt {k w : ℕ} (s : WindowState k w) (b : Fin (k + 1))
    {j : Fin w} (hj : j.1 < w - 1) :
    extendWindowState s b j = s ⟨j.1, hj⟩ := by simp [extendWindowState_def, hj]

@[simp]
theorem extendWindowState_of_ge {k w : ℕ} (s : WindowState k w) (b : Fin (k + 1))
    {j : Fin w} (hj : w - 1 ≤ j.1) :
    extendWindowState s b j = b := by simp [extendWindowState_def, Nat.not_lt.mpr hj]

/-- Conditions (i) and (ii) of Theorem 15: $s \to s'$ is a valid directed edge in $\mathcal{G}$
if $s$ overlaps with $s'$ and the extended length-$w$ window complies with the $\epsilon$-GC
constraint. -/
def IsValidWindowEdge {k w : ℕ} (hw : 2 ≤ w) (α β ε : ℝ) (s s' : WindowState k w) : Prop :=
  IsWindowOverlap s s' ∧
    binGCViolationProb α β (extendWindowState s (s' ⟨w - 2, by omega⟩)) ≤ ε

/-- Definitional expansion of `IsValidWindowEdge`. -/
theorem isValidWindowEdge_def {k w : ℕ} (hw : 2 ≤ w) (α β ε : ℝ) (s s' : WindowState k w) :
    IsValidWindowEdge hw α β ε s s' =
      (IsWindowOverlap s s' ∧
        binGCViolationProb α β (extendWindowState s (s' ⟨w - 2, by omega⟩)) ≤ ε) := by rfl

@[simp, grind =]
theorem isValidWindowEdge_iff {k w : ℕ} (hw : 2 ≤ w) (α β ε : ℝ) (s s' : WindowState k w) :
    IsValidWindowEdge hw α β ε s s' ↔
      IsWindowOverlap s s' ∧
        binGCViolationProb α β (extendWindowState s (s' ⟨w - 2, by omega⟩)) ≤ ε := by rfl

/-- The weighted transition matrix $T_\epsilon$ of Theorem 15, whose $(s, s')$ entry equals
$|\mathcal{B}_{b'_{w-1}}|$ on valid edges $s \to s'$ and $0$ otherwise. -/
noncomputable def windowTransitionMatrix (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ) :
    Matrix (WindowState k w) (WindowState k w) ℝ := by
  classical exact fun s s' ↦
    if IsWindowOverlap s s' ∧
        binGCViolationProb α β (extendWindowState s (s' ⟨w - 2, by omega⟩)) ≤ ε then
      ((probabilityBin k (s' ⟨w - 2, by omega⟩)).card : ℝ)
    else 0

/-- Definitional formula for `windowTransitionMatrix`. -/
theorem windowTransitionMatrix_def (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ) :
    windowTransitionMatrix k w hw α β ε = by
      classical exact fun s s' ↦
        if IsWindowOverlap s s' ∧
            binGCViolationProb α β (extendWindowState s (s' ⟨w - 2, by omega⟩)) ≤ ε then
          ((probabilityBin k (s' ⟨w - 2, by omega⟩)).card : ℝ)
        else 0 := by rfl

@[simp]
theorem windowTransitionMatrix_apply (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ)
    (s s' : WindowState k w) [Decidable (IsWindowOverlap s s' ∧
      binGCViolationProb α β (extendWindowState s (s' ⟨w - 2, by omega⟩)) ≤ ε)] :
    windowTransitionMatrix k w hw α β ε s s' =
      if IsWindowOverlap s s' ∧
          binGCViolationProb α β (extendWindowState s (s' ⟨w - 2, by omega⟩)) ≤ ε then
        ((probabilityBin k (s' ⟨w - 2, by omega⟩)).card : ℝ)
      else 0 := by
  rw [windowTransitionMatrix_def]; dsimp; split_ifs <;> rfl

/-- Every entry of the weighted transition matrix $T_\epsilon$ is nonnegative. -/
theorem windowTransitionMatrix_nonneg (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ)
    (s s' : WindowState k w) :
    0 ≤ windowTransitionMatrix k w hw α β ε s s' := by
  classical rw [windowTransitionMatrix_apply]; split_ifs <;> positivity

/-- Initial prefix weight $u(s) = \prod_{j=1}^{w-1} |\mathcal{B}_{b_j}|$ of a
length-$(w - 1)$ prefix with bin-index tuple $s$. -/
def windowInitWeights (k w : ℕ) (s : WindowState k w) : ℝ :=
  ∏ j : Fin (w - 1), ((probabilityBin k (s j)).card : ℝ)

/-- Definitional formula for `windowInitWeights`. -/
theorem windowInitWeights_def (k w : ℕ) (s : WindowState k w) :
    windowInitWeights k w s = ∏ j : Fin (w - 1), ((probabilityBin k (s j)).card : ℝ) := by rfl

/-- The initial prefix weight $u(s)$ is at least $1$ for every state $s$. -/
theorem one_le_windowInitWeights (k w : ℕ) (s : WindowState k w) :
    1 ≤ windowInitWeights k w s := by
  rw [windowInitWeights_def]
  exact_mod_cast Finset.one_le_prod fun j _ ↦ card_probabilityBin_pos k (s j)

/-- The initial prefix weight $u(s)$ is nonnegative for every state $s$. -/
theorem windowInitWeights_nonneg (k w : ℕ) (s : WindowState k w) :
    0 ≤ windowInitWeights k w s := zero_le_one.trans (one_le_windowInitWeights k w s)

/-- The initial prefix weight $u(s)$ is at most $|\mathcal{A}_k|^{w - 1}$ for every state $s$. -/
theorem windowInitWeights_le_card_pow (k w : ℕ) (s : WindowState k w) :
    windowInitWeights k w s ≤ ((compositeAlphabet k).card : ℝ) ^ (w - 1) := by
  rw [windowInitWeights_def]
  have hnat : ∏ j : Fin (w - 1), (probabilityBin k (s j)).card ≤
      (compositeAlphabet k).card ^ (w - 1) := by
    calc ∏ j : Fin (w - 1), (probabilityBin k (s j)).card
        ≤ ∏ _j : Fin (w - 1), (compositeAlphabet k).card :=
          Finset.prod_le_prod fun j _ ↦ Finset.card_le_card (Finset.subset_univ _)
      _ = (compositeAlphabet k).card ^ (w - 1) := by simp
  exact_mod_cast hnat

/-- The valid length-$w$ sequence count vector $v^{(w)}_\epsilon = u T_\epsilon$ of Theorem 15. -/
noncomputable def windowValidVec (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ) : WindowState k w → ℝ :=
  Matrix.vecMul (windowInitWeights k w) (windowTransitionMatrix k w hw α β ε)

/-- Definitional formula for `windowValidVec`. -/
theorem windowValidVec_def (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ) :
    windowValidVec k w hw α β ε =
      Matrix.vecMul (windowInitWeights k w) (windowTransitionMatrix k w hw α β ε) := by rfl

/-- The finite set $\mathcal{V}_{\mathrm{w-GC}} \subseteq \mathcal{A}_k^n$ of composite DNA
sequences of length $n$ satisfying the $w$-windowed $\epsilon$-probabilistic GC constraint. -/
noncomputable def validWindowGCSeqs (k n w : ℕ) (α β ε : ℝ) :
    Finset (Fin n → CompositeSymbol k) := by
  classical exact Finset.univ.filter (CompliesWindowProbGC w α β ε)

/-- Definitional formula for `validWindowGCSeqs`. -/
theorem validWindowGCSeqs_def (k n w : ℕ) (α β ε : ℝ) :
    validWindowGCSeqs k n w α β ε = by
      classical exact Finset.univ.filter (CompliesWindowProbGC w α β ε) := by rfl

@[simp]
theorem mem_validWindowGCSeqs {k n w : ℕ} {α β ε : ℝ} {S : Fin n → CompositeSymbol k} :
    S ∈ validWindowGCSeqs k n w α β ε ↔ CompliesWindowProbGC w α β ε S := by
  classical rw [validWindowGCSeqs_def]; exact Finset.mem_filter_univ S

/-! ### 2. Exact Enumeration and Asymptotic Capacity (Theorem 15) -/

/-- The trailing length-$(w - 1)$ bin-index state of a sequence $\mathbf{S}$ of length
$L \ge w - 1$. -/
def trailingWindowState {k L : ℕ} (w : ℕ) (hL : w - 1 ≤ L) (S : Fin L → CompositeSymbol k) :
    WindowState k w :=
  fun j ↦ (S ⟨L - (w - 1) + j.1, by omega⟩).binIndex

/-- Definitional expansion of `trailingWindowState`. -/
theorem trailingWindowState_def {k L : ℕ} (w : ℕ) (hL : w - 1 ≤ L)
    (S : Fin L → CompositeSymbol k) :
    trailingWindowState w hL S =
      fun j ↦ (S ⟨L - (w - 1) + j.1, by omega⟩).binIndex := by rfl

@[simp]
theorem trailingWindowState_apply {k L : ℕ} (w : ℕ) (hL : w - 1 ≤ L)
    (S : Fin L → CompositeSymbol k) (j : Fin (w - 1)) :
    trailingWindowState w hL S j = (S ⟨L - (w - 1) + j.1, by omega⟩).binIndex := by rfl

/-- The finite set of valid $w$-windowed composite sequences of length $L \ge w - 1$ whose
trailing $(w - 1)$ bin indices equal $s$. -/
noncomputable def validSeqsWithState (k L w : ℕ) (hL : w - 1 ≤ L) (α β ε : ℝ)
    (s : WindowState k w) : Finset (Fin L → CompositeSymbol k) := by
  classical exact (validWindowGCSeqs k L w α β ε).filter (fun S ↦ trailingWindowState w hL S = s)

/-- Definitional expansion of `validSeqsWithState`. -/
theorem validSeqsWithState_def (k L w : ℕ) (hL : w - 1 ≤ L) (α β ε : ℝ) (s : WindowState k w) :
    validSeqsWithState k L w hL α β ε s = by
      classical
      exact (validWindowGCSeqs k L w α β ε).filter (fun S ↦ trailingWindowState w hL S = s) := by
  rfl

@[simp]
theorem mem_validSeqsWithState {k L w : ℕ} {hL : w - 1 ≤ L} {α β ε : ℝ}
    {s : WindowState k w} {S : Fin L → CompositeSymbol k} :
    S ∈ validSeqsWithState k L w hL α β ε s ↔
      CompliesWindowProbGC w α β ε S ∧ trailingWindowState w hL S = s := by
  classical rw [validSeqsWithState_def, Finset.mem_filter, mem_validWindowGCSeqs]

private lemma sum_card_validSeqsWithState (k L w : ℕ) (hL : w - 1 ≤ L) (α β ε : ℝ) :
    ∑ s : WindowState k w, ((validSeqsWithState k L w hL α β ε s).card : ℝ) =
      ((validWindowGCSeqs k L w α β ε).card : ℝ) := by
  classical
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise
    (s := validWindowGCSeqs k L w α β ε) (t := Finset.univ)
    (f := trailingWindowState w hL) (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma card_validSeqsWithState_base (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ)
    (s : WindowState k w) :
    ((validSeqsWithState k (w - 1) w (le_refl _) α β ε s).card : ℝ) =
      windowInitWeights k w s := by
  classical
  have heq : validSeqsWithState k (w - 1) w (le_refl _) α β ε s =
      Fintype.piFinset (fun j : Fin (w - 1) ↦ probabilityBin k (s j)) := by
    ext S; rw [mem_validSeqsWithState, Fintype.mem_piFinset]
    have hvac : CompliesWindowProbGC w α β ε S := by
      rw [compliesWindowProbGC_iff]; intro i hi; omega
    simp only [hvac, true_and, funext_iff, trailingWindowState_apply, mem_probabilityBin]
    refine forall_congr' fun j ↦ ?_
    rw [show (⟨w - 1 - (w - 1) + j.1, by omega⟩ : Fin (w - 1)) = j by ext; simp]
  rw [heq, Fintype.card_piFinset, windowInitWeights_def, Nat.cast_prod]

private lemma compliesWindowProbGC_snoc_iff {k L w : ℕ} (hw : 2 ≤ w) (hL : w - 1 ≤ L)
    (α β ε : ℝ) (S : Fin L → CompositeSymbol k) (x : CompositeSymbol k) :
    CompliesWindowProbGC w α β ε (Fin.snoc S x) ↔
      CompliesWindowProbGC w α β ε S ∧
        binGCViolationProb α β
          (extendWindowState (trailingWindowState w hL S) x.binIndex) ≤ ε := by
  rw [compliesWindowProbGC_iff, compliesWindowProbGC_iff]
  have hlast_iff :
      CompliesProbGC α β ε (subwindow (Fin.snoc S x) w (L - (w - 1)) (by omega)) ↔
        binGCViolationProb α β
          (extendWindowState (trailingWindowState w hL S) x.binIndex) ≤ ε := by
    rw [compliesProbGC_iff, gcViolationProb_eq_binGCViolationProb]
    suffices hbin : (fun j : Fin w ↦
        (subwindow (Fin.snoc S x) w (L - (w - 1)) (by omega) j).binIndex) =
        extendWindowState (trailingWindowState w hL S) x.binIndex by rw [hbin]
    funext j; rw [subwindow_apply]
    by_cases hj : j.1 < w - 1
    · rw [extendWindowState_of_lt _ _ hj, trailingWindowState_apply,
        show (⟨L - (w - 1) + j.1, by omega⟩ : Fin (L + 1)) =
          Fin.castSucc ⟨L - (w - 1) + j.1, by omega⟩ by ext; rfl, Fin.snoc_castSucc]
    · rw [extendWindowState_of_ge _ _ (Nat.not_lt.mp hj),
        show (⟨L - (w - 1) + j.1, by omega⟩ : Fin (L + 1)) = Fin.last L by ext; dsimp; omega,
        Fin.snoc_last]
  have hprev (i : ℕ) (hi : i + w ≤ L) :
      subwindow (Fin.snoc S x) w i (by omega) = subwindow S w i hi := by
    funext j; rw [subwindow_apply, subwindow_apply,
      show (⟨i + j.1, by omega⟩ : Fin (L + 1)) = Fin.castSucc ⟨i + j.1, by omega⟩ by ext; rfl,
      Fin.snoc_castSucc]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, hlast_iff.mp (h (L - (w - 1)) (by omega))⟩,
    fun ⟨hS, hlast⟩ i hi ↦ ?_⟩
  · rw [← hprev i hi]; exact h i (by omega)
  · rcases Nat.lt_or_eq_of_le hi with hlt | heq
    · rw [hprev i (by omega)]; exact hS i (by omega)
    · obtain rfl : i = L - (w - 1) := by omega
      exact hlast_iff.mpr hlast

private lemma trailingWindowState_snoc_eq_iff {k L w : ℕ} (hw : 2 ≤ w) (hL : w - 1 ≤ L)
    (S : Fin L → CompositeSymbol k) (x : CompositeSymbol k) (s' : WindowState k w) :
    trailingWindowState w (Nat.le_succ_of_le hL) (Fin.snoc S x) = s' ↔
      IsWindowOverlap (trailingWindowState w hL S) s' ∧
        x ∈ probabilityBin k (s' ⟨w - 2, by omega⟩) := by
  rw [funext_iff, isWindowOverlap_iff, mem_probabilityBin]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj' := h ⟨j, by omega⟩
      rw [trailingWindowState_apply,
        show (⟨L + 1 - (w - 1) + j, by omega⟩ : Fin (L + 1)) =
          Fin.castSucc ⟨L - (w - 1) + (j + 1), by omega⟩ by ext; dsimp; omega,
        Fin.snoc_castSucc] at hj'
      exact hj'
    · have hlast := h ⟨w - 2, by omega⟩
      rw [trailingWindowState_apply,
        show (⟨L + 1 - (w - 1) + (w - 2), by omega⟩ : Fin (L + 1)) = Fin.last L by
          ext; dsimp; omega, Fin.snoc_last] at hlast
      exact hlast
  · rintro ⟨hov, hbin⟩ ⟨j, hj⟩
    rw [trailingWindowState_apply]
    by_cases hlt : j + 1 < w - 1
    · rw [show (⟨L + 1 - (w - 1) + j, by omega⟩ : Fin (L + 1)) =
          Fin.castSucc ⟨L - (w - 1) + (j + 1), by omega⟩ by ext; dsimp; omega,
        Fin.snoc_castSucc]
      exact hov j hlt
    · obtain rfl : j = w - 2 := by omega
      rw [show (⟨L + 1 - (w - 1) + (w - 2), by omega⟩ : Fin (L + 1)) = Fin.last L by
          ext; dsimp; omega, Fin.snoc_last, hbin]

private def snocEmbedding (k L : ℕ) :
    (Fin L → CompositeSymbol k) × CompositeSymbol k ↪ (Fin (L + 1) → CompositeSymbol k) where
  toFun p := Fin.snoc p.1 p.2
  inj' p₁ p₂ h :=
    Prod.ext (by simpa using congrArg Fin.init h) (by simpa using congrFun h (Fin.last L))

@[simp]
private lemma snocEmbedding_apply (k L : ℕ)
    (p : (Fin L → CompositeSymbol k) × CompositeSymbol k) :
    snocEmbedding k L p = Fin.snoc p.1 p.2 := rfl

private lemma card_validSeqsWithState_succ (k L w : ℕ) (hw : 2 ≤ w) (hL : w - 1 ≤ L)
    (α β ε : ℝ) (s' : WindowState k w) :
    ((validSeqsWithState k (L + 1) w (Nat.le_succ_of_le hL) α β ε s').card : ℝ) =
      Matrix.vecMul
        (fun s ↦ ((validSeqsWithState k L w hL α β ε s).card : ℝ))
        (windowTransitionMatrix k w hw α β ε) s' := by
  classical
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := validSeqsWithState k (L + 1) w (Nat.le_succ_of_le hL) α β ε s')
    (t := (Finset.univ : Finset (WindowState k w)))
    (f := fun S' ↦ trailingWindowState w hL (Fin.init S')) (fun _ _ ↦ Finset.mem_univ _)
  rw [hfiber, Nat.cast_sum, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [windowTransitionMatrix_apply]
  by_cases hedge :
      IsWindowOverlap s s' ∧
        binGCViolationProb α β (extendWindowState s (s' ⟨w - 2, by omega⟩)) ≤ ε
  · simp only [hedge, and_self, ↓reduceIte]
    have hmap :
        (validSeqsWithState k (L + 1) w (Nat.le_succ_of_le hL) α β ε s').filter
            (fun S' ↦ trailingWindowState w hL (Fin.init S') = s) =
          (validSeqsWithState k L w hL α β ε s ×ˢ
            probabilityBin k (s' ⟨w - 2, by omega⟩)).map (snocEmbedding k L) := by
      ext S'; rw [Finset.mem_filter, mem_validSeqsWithState, Finset.mem_map]
      constructor
      · rintro ⟨⟨hcomp, htrail⟩, hinit⟩
        have hsnoc : Fin.snoc (Fin.init S') (S' (Fin.last L)) = S' := Fin.snoc_init_self S'
        rw [← hsnoc] at hcomp htrail
        have hcomp' := (compliesWindowProbGC_snoc_iff hw hL α β ε _ _).mp hcomp
        have htrail' := (trailingWindowState_snoc_eq_iff hw hL _ _ s').mp htrail
        refine ⟨(Fin.init S', S' (Fin.last L)), ?_, hsnoc⟩
        rw [Finset.mem_product, mem_validSeqsWithState]; exact ⟨⟨hcomp'.1, hinit⟩, htrail'.2⟩
      · rintro ⟨⟨S, x⟩, hmem, rfl⟩
        rw [Finset.mem_product, mem_validSeqsWithState] at hmem
        simp only [snocEmbedding_apply, Fin.init_snoc]
        refine ⟨⟨(compliesWindowProbGC_snoc_iff hw hL α β ε S x).mpr ?_,
          (trailingWindowState_snoc_eq_iff hw hL S x s').mpr ?_⟩, hmem.1.2⟩
        · rw [hmem.1.2, mem_probabilityBin.mp hmem.2]; exact ⟨hmem.1.1, hedge.2⟩
        · rw [hmem.1.2]; exact ⟨hedge.1, hmem.2⟩
    rw [hmap, Finset.card_map, Finset.card_product, Nat.cast_mul]
  · simp only [hedge, ↓reduceIte, mul_zero]
    have hempty :
        (validSeqsWithState k (L + 1) w (Nat.le_succ_of_le hL) α β ε s').filter
            (fun S' ↦ trailingWindowState w hL (Fin.init S') = s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro S' hS' hinit
      rw [mem_validSeqsWithState] at hS'
      have hsnoc : Fin.snoc (Fin.init S') (S' (Fin.last L)) = S' := Fin.snoc_init_self S'
      have hcomp := hS'.1; have htrail := hS'.2; rw [← hsnoc] at hcomp htrail
      have hcomp' := (compliesWindowProbGC_snoc_iff hw hL α β ε _ _).mp hcomp
      have htrail' := (trailingWindowState_snoc_eq_iff hw hL _ _ s').mp htrail
      rw [hinit, mem_probabilityBin.mp htrail'.2] at hcomp'
      rw [hinit] at htrail'; exact hedge ⟨htrail'.1, hcomp'.2⟩
    rw [hempty]; simp

private lemma card_validSeqsWithState_eq_vecMul_pow (k L w : ℕ) (hw : 2 ≤ w) (hL : w - 1 ≤ L)
    (α β ε : ℝ) :
    (fun s ↦ ((validSeqsWithState k L w hL α β ε s).card : ℝ)) =
      Matrix.vecMul (windowInitWeights k w)
        ((windowTransitionMatrix k w hw α β ε) ^ (L - (w - 1))) := by
  induction L, hL using Nat.le_induction with
  | base =>
    funext s
    rw [Nat.sub_self, pow_zero, Matrix.vecMul_one, card_validSeqsWithState_base k w hw α β ε s]
  | succ L hL ih =>
    funext s'
    rw [card_validSeqsWithState_succ k L w hw hL α β ε s', ih,
      Nat.succ_sub hL, pow_succ, ← Matrix.vecMul_vecMul]

/-- At sequence length $L = w$, the count of valid length-$w$ composite sequences ending in
state $s$ equals $v^{(w)}_\epsilon(s) = (u T_\epsilon)(s)$. -/
theorem card_validSeqsWithState_window (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ)
    (s : WindowState k w) :
    ((validSeqsWithState k w w (by omega) α β ε s).card : ℝ) =
      windowValidVec k w hw α β ε s := by
  have h := congrFun (card_validSeqsWithState_eq_vecMul_pow k w w hw (by omega) α β ε) s
  rw [h, show w - (w - 1) = 1 by omega, pow_one, windowValidVec_def]

/-- **Theorem 15, Equation (9)**: For $w \ge 2$ and
$n \ge w$, the number of composite sequences of length $n$ complying with the $w$-windowed
$\epsilon$-probabilistic GC constraint is
$|\mathcal{V}_{\mathrm{w-GC}}| = v^{(w)}_\epsilon T_\epsilon^{n - w} \mathbf{1}^T$. -/
theorem card_validWindowGCSeqs_eq_vecMul (k n w : ℕ) (hw : 2 ≤ w) (hn : w ≤ n)
    (α β ε : ℝ) :
    ((validWindowGCSeqs k n w α β ε).card : ℝ) =
      dotProduct
        (Matrix.vecMul (windowValidVec k w hw α β ε)
          ((windowTransitionMatrix k w hw α β ε) ^ (n - w)))
        (fun _ ↦ 1) := by
  have hL : w - 1 ≤ n := by omega
  rw [← sum_card_validSeqsWithState k n w hL α β ε, dotProduct,
    windowValidVec_def, Matrix.vecMul_vecMul, ← pow_succ']
  have hvec := card_validSeqsWithState_eq_vecMul_pow k n w hw hL α β ε
  rw [show n - (w - 1) = n - w + 1 by omega] at hvec
  exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_one, congrFun hvec s]

/-- Reformulation of Theorem 15, Equation (9) in terms of the initial prefix weight vector $u$:
$|\mathcal{V}_{\mathrm{w-GC}}| = u T_\epsilon^{n - w + 1} \mathbf{1}^T$. -/
theorem card_validWindowGCSeqs_eq_initWeights_vecMul (k n w : ℕ) (hw : 2 ≤ w) (hn : w ≤ n)
    (α β ε : ℝ) :
    ((validWindowGCSeqs k n w α β ε).card : ℝ) =
      dotProduct
        (Matrix.vecMul (windowInitWeights k w)
          ((windowTransitionMatrix k w hw α β ε) ^ (n - w + 1)))
        (fun _ ↦ 1) := by
  rw [card_validWindowGCSeqs_eq_vecMul k n w hw hn α β ε, windowValidVec_def,
    Matrix.vecMul_vecMul, ← pow_succ']

section GelfandAsymptotics

attribute [local instance] Matrix.linftyOpNormedRing

/-- Weighted sum of all entries of $u B$ expressed as a weighted sum of the row sums of $B$. -/
theorem dotProduct_vecMul_one {ι : Type*} [Fintype ι] (u : ι → ℝ) (B : Matrix ι ι ℝ) :
    dotProduct (Matrix.vecMul u B) (fun _ ↦ 1) = ∑ i : ι, u i * ∑ j : ι, B i j := by
  simp only [dotProduct, Matrix.vecMul, mul_one]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private lemma map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (m : ℕ) :
    (A.map Complex.ofReal) ^ m = (A ^ m).map Complex.ofReal := by
  induction m with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ m ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma sum_nnnorm_map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i : ι) :
    ((∑ j : ι, ‖((A ^ m).map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ) = ∑ j : ι, (A ^ m) i j := by
  rw [NNReal.coe_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
      Real.norm_of_nonneg (Matrix.pow_apply_nonneg hA m i j)]

/-- Every row sum of $A^m$ for an entrywise nonnegative real matrix $A$ is bounded above by the
$\ell^\infty$ operator norm $\|(A_{\mathbb{C}})^m\|_\infty$. -/
theorem rowSum_pow_le_linfty_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i : ι) :
    ∑ j : ι, (A ^ m) i j ≤ ‖(A.map Complex.ofReal) ^ m‖ := by
  rw [map_ofReal_pow, Matrix.linfty_opNorm_def, ← sum_nnnorm_map_ofReal_pow hA m i,
    NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun x : ι ↦ ∑ j : ι, ‖((A ^ m).map Complex.ofReal) x j‖₊)
    (Finset.mem_univ i)

/-- For an entrywise nonnegative real matrix $A$ on a nonempty finite index type, some row sum of
$A^m$ attains $\|(A_{\mathbb{C}})^m\|_\infty$. -/
theorem exists_rowSum_pow_eq_linfty_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) :
    ∃ i₀ : ι, ‖(A.map Complex.ofReal) ^ m‖ = ∑ j : ι, (A ^ m) i₀ j := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun x : ι ↦ ∑ j : ι, ‖((A ^ m).map Complex.ofReal) x j‖₊)
  exact ⟨i₀, by rw [map_ofReal_pow, Matrix.linfty_opNorm_def, hi₀,
    sum_nnnorm_map_ofReal_pow hA m i₀]⟩

private lemma linfty_opNorm_le_dotProduct_vecMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {u : ι → ℝ} (hu : ∀ i, 1 ≤ u i) (m : ℕ) :
    ‖(A.map Complex.ofReal) ^ m‖ ≤ dotProduct (Matrix.vecMul u (A ^ m)) (fun _ ↦ 1) := by
  obtain ⟨i₀, hi₀⟩ := exists_rowSum_pow_eq_linfty_opNorm hA m
  rw [hi₀, dotProduct_vecMul_one]
  have hrow_nn (i : ι) : 0 ≤ ∑ j : ι, (A ^ m) i j :=
    Finset.sum_nonneg fun j _ ↦ Matrix.pow_apply_nonneg hA m i j
  calc ∑ j : ι, (A ^ m) i₀ j = 1 * ∑ j : ι, (A ^ m) i₀ j := (one_mul _).symm
    _ ≤ u i₀ * ∑ j : ι, (A ^ m) i₀ j := mul_le_mul_of_nonneg_right (hu i₀) (hrow_nn i₀)
    _ ≤ ∑ i : ι, u i * ∑ j : ι, (A ^ m) i j := Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (zero_le_one.trans (hu i)) (hrow_nn i)) (Finset.mem_univ i₀)

private lemma dotProduct_vecMul_le_sum_mul_linfty_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (m : ℕ) :
    dotProduct (Matrix.vecMul u (A ^ m)) (fun _ ↦ 1) ≤
      (∑ i : ι, u i) * ‖(A.map Complex.ofReal) ^ m‖ := by
  rw [dotProduct_vecMul_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (rowSum_pow_le_linfty_opNorm hA m i) (hu i)

private lemma tendsto_logb_linfty_opNorm_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hpos : 0 < Matrix.perronRoot A) :
    Tendsto (fun m : ℕ ↦ Real.logb 2 ‖(A.map Complex.ofReal) ^ m‖ / (m : ℝ)) atTop
      (nhds (Real.logb 2 (Matrix.perronRoot A))) := by
  have hgelf : Tendsto (fun m : ℕ ↦ ‖(A.map Complex.ofReal) ^ m‖ ^ (m : ℝ)⁻¹)
      atTop (nhds (Matrix.perronRoot A)) := by
    rw [Matrix.perronRoot_eq_gelfandRadius]; exact tendsto_gelfandRadius (A.map Complex.ofReal)
  have hlog : Tendsto (fun m : ℕ ↦ Real.logb 2 (‖(A.map Complex.ofReal) ^ m‖ ^ (m : ℝ)⁻¹))
      atTop (nhds (Real.logb 2 (Matrix.perronRoot A))) :=
    ((Real.continuousAt_log hpos.ne').tendsto.comp hgelf).div_const (Real.log 2)
  refine hlog.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hnorm_pos : 0 < ‖(A.map Complex.ofReal) ^ m‖ := by
    have hle := gelfandRadius_pow_le_norm_pow (A.map Complex.ofReal) hm
    rw [← Matrix.perronRoot_eq_gelfandRadius] at hle
    exact (pow_pos hpos m).trans_le hle
  rw [Real.logb_rpow_eq_mul_logb_of_pos hnorm_pos]; ring

private lemma tendsto_sub_div_self_atTop (c : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - c : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ 1 - (c : ℝ) * (n : ℝ)⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (c : ℝ))
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (max c 1)] with n hn
  have hnc : c ≤ n := (le_max_left c 1).trans hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (le_max_right c 1).trans hn; omega)
  rw [Nat.cast_sub hnc, sub_div, div_self hne, div_eq_mul_inv]

/-- **Theorem 15, Equation (10)**: For $w \ge 2$, if
$\lambda(T_\epsilon) > 0$, then
$\lim_{n \to \infty} \frac{1}{n} \log_2 |\mathcal{V}_{\mathrm{w-GC}}| =
\log_2 \lambda(T_\epsilon)$. -/
theorem tendsto_window_prob_capacity (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ)
    (hpos : 0 < Matrix.perronRoot (windowTransitionMatrix k w hw α β ε)) :
    Tendsto
      (fun n : ℕ ↦ Real.logb 2 ((validWindowGCSeqs k n w α β ε).card : ℝ) / (n : ℝ))
      atTop
      (nhds (Real.logb 2 (Matrix.perronRoot (windowTransitionMatrix k w hw α β ε)))) := by
  let A := windowTransitionMatrix k w hw α β ε
  let u := windowInitWeights k w
  have hA := windowTransitionMatrix_nonneg k w hw α β ε
  have hu := one_le_windowInitWeights k w
  have hu_nn := windowInitWeights_nonneg k w
  let C : ℝ := ∑ s : WindowState k w, u s
  have hC_pos : 0 < C := lt_of_lt_of_le (zero_lt_one.trans_le (hu (fun _ ↦ 0)))
    (Finset.single_le_sum (fun s _ ↦ hu_nn s) (Finset.mem_univ (fun _ ↦ 0)))
  have hshift : Tendsto (fun n : ℕ ↦ n - (w - 1)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h _)
      (fun b ↦ ⟨b + (w - 1), by omega⟩)
  have hlow_lim : Tendsto (fun n : ℕ ↦ (((n - (w - 1) : ℕ) : ℝ) / (n : ℝ)) *
      (Real.logb 2 ‖(A.map Complex.ofReal) ^ (n - (w - 1))‖ / ((n - (w - 1) : ℕ) : ℝ)))
      atTop (nhds (Real.logb 2 (Matrix.perronRoot A))) := by
    simpa using (tendsto_sub_div_self_atTop (w - 1)).mul
      ((tendsto_logb_linfty_opNorm_div A hpos).comp hshift)
  have hconst_lim : Tendsto (fun n : ℕ ↦ Real.logb 2 C * (n : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.logb 2 C)
  have hhigh_lim := by simpa using hconst_lim.add hlow_lim
  have hstep (n : ℕ) (hn : w ≤ n) :
      0 < ‖(A.map Complex.ofReal) ^ (n - (w - 1))‖ ∧
        ‖(A.map Complex.ofReal) ^ (n - (w - 1))‖ ≤ ((validWindowGCSeqs k n w α β ε).card : ℝ) ∧
        ((validWindowGCSeqs k n w α β ε).card : ℝ) ≤
          C * ‖(A.map Complex.ofReal) ^ (n - (w - 1))‖ ∧
        (((n - (w - 1) : ℕ) : ℝ) / (n : ℝ)) *
          (Real.logb 2 ‖(A.map Complex.ofReal) ^ (n - (w - 1))‖ / ((n - (w - 1) : ℕ) : ℝ)) =
          Real.logb 2 ‖(A.map Complex.ofReal) ^ (n - (w - 1))‖ / (n : ℝ) := by
    have hm_eq : n - w + 1 = n - (w - 1) := by omega
    have hm_ne : n - (w - 1) ≠ 0 := by omega
    have hle_gelf := gelfandRadius_pow_le_norm_pow (A.map Complex.ofReal) hm_ne
    rw [← Matrix.perronRoot_eq_gelfandRadius] at hle_gelf
    refine ⟨(pow_pos hpos _).trans_le hle_gelf, ?_, ?_, ?_⟩
    · rw [card_validWindowGCSeqs_eq_initWeights_vecMul k n w hw hn α β ε, hm_eq]
      exact linfty_opNorm_le_dotProduct_vecMul hA hu (n - (w - 1))
    · rw [card_validWindowGCSeqs_eq_initWeights_vecMul k n w hw hn α β ε, hm_eq]
      exact dotProduct_vecMul_le_sum_mul_linfty_opNorm hA hu_nn (n - (w - 1))
    · rw [div_mul_div_comm, mul_comm ((n - (w - 1) : ℕ) : ℝ),
        mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hm_ne)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop w] with n hn
    obtain ⟨hnorm_pos, hle_card, _, hdiv_eq⟩ := hstep n hn
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right
      (Real.logb_le_logb_of_le (by norm_num) hnorm_pos hle_card) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop w] with n hn
    obtain ⟨hnorm_pos, hle_card, hcard_le, hdiv_eq⟩ := hstep n hn
    rw [hdiv_eq, ← div_eq_mul_inv, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [← Real.logb_mul hC_pos.ne' hnorm_pos.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (hnorm_pos.trans_le hle_card) hcard_le

end GelfandAsymptotics

/-- The $w$-windowed $\epsilon$-probabilistic GC capacity
$C_{\mathrm{w-GC}}(\epsilon) = \lim_{n \to \infty} \frac{1}{n} \log_2 |\mathcal{V}_{\mathrm{w-GC}}|$
of Definition 12 and Theorem 15, Equation (10). -/
noncomputable def windowGCCapacity (k w : ℕ) (α β ε : ℝ) : ℝ :=
  constrainedCapacity (fun n ↦ validWindowGCSeqs k n w α β ε)

/-- Definitional formula for `windowGCCapacity`. -/
theorem windowGCCapacity_def (k w : ℕ) (α β ε : ℝ) :
    windowGCCapacity k w α β ε =
      constrainedCapacity (fun n ↦ validWindowGCSeqs k n w α β ε) := by rfl

/-- **Theorem 15, Equation (10)** in `HasConstrainedCapacity` form: when
$\lambda(T_\epsilon) > 0$, the valid $w$-windowed codebooks have constrained capacity
$\log_2 \lambda(T_\epsilon)$. -/
theorem hasConstrainedCapacity_validWindowGCSeqs (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ)
    (hpos : 0 < Matrix.perronRoot (windowTransitionMatrix k w hw α β ε)) :
    HasConstrainedCapacity (fun n ↦ validWindowGCSeqs k n w α β ε)
      (Real.logb 2 (Matrix.perronRoot (windowTransitionMatrix k w hw α β ε))) :=
  tendsto_window_prob_capacity k w hw α β ε hpos

/-- **Theorem 15, Equation (10)**: When $w \ge 2$ and
$\lambda(T_\epsilon) > 0$, the sliding-window capacity equals
$C_{\mathrm{w-GC}}(\epsilon) = \log_2 \lambda(T_\epsilon)$. -/
theorem windowGCCapacity_eq_logb_perronRoot (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ)
    (hpos : 0 < Matrix.perronRoot (windowTransitionMatrix k w hw α β ε)) :
    windowGCCapacity k w α β ε =
      Real.logb 2 (Matrix.perronRoot (windowTransitionMatrix k w hw α β ε)) :=
  (hasConstrainedCapacity_validWindowGCSeqs k w hw α β ε hpos).constrainedCapacity_eq

/-! ### 3. Small-$\epsilon$ Coincidence with Deterministic Baseline (Remark 16 & Appendix B) -/

/-- When $\epsilon \ge 0$ is strictly smaller than every positive window violation probability,
a length-$w$ bin sequence has violation probability at most $\epsilon$ iff it is at most $0$. -/
theorem binGCViolationProb_le_iff_le_zero_of_lt_min_pos {k w : ℕ} {α β ε : ℝ} (hε : 0 ≤ ε)
    (hmin : ∀ b : Fin w → Fin (k + 1),
      0 < binGCViolationProb α β b → ε < binGCViolationProb α β b)
    (b : Fin w → Fin (k + 1)) :
    binGCViolationProb α β b ≤ ε ↔ binGCViolationProb α β b ≤ 0 :=
  ⟨fun hle ↦ by by_contra! hpos; exact (hmin b hpos).not_ge hle, fun hle ↦ hle.trans hε⟩

/-- **Remark 16 & Appendix B Threshold Note**: Whenever $\epsilon \ge 0$ is strictly smaller than
the smallest positive violation probability of any length-$w$ window, $T_\epsilon = T_0$. -/
theorem windowTransitionMatrix_eq_zero_of_lt_min_pos (k w : ℕ) (hw : 2 ≤ w) (α β ε : ℝ)
    (hε : 0 ≤ ε) (hmin : ∀ b : Fin w → Fin (k + 1),
      0 < binGCViolationProb α β b → ε < binGCViolationProb α β b) :
    windowTransitionMatrix k w hw α β ε = windowTransitionMatrix k w hw α β 0 := by
  classical ext s s'
  simp only [windowTransitionMatrix_apply,
    binGCViolationProb_le_iff_le_zero_of_lt_min_pos hε hmin]

/-- Whenever $\epsilon \ge 0$ is strictly smaller than the smallest positive violation probability
of any length-$w$ window, $\mathcal{V}_{\mathrm{w-GC}}(\epsilon) =
\mathcal{V}_{\mathrm{w-GC}}(0)$. -/
theorem validWindowGCSeqs_eq_zero_of_lt_min_pos (k n w : ℕ) (α β ε : ℝ) (hε : 0 ≤ ε)
    (hmin : ∀ b : Fin w → Fin (k + 1),
      0 < binGCViolationProb α β b → ε < binGCViolationProb α β b) :
    validWindowGCSeqs k n w α β ε = validWindowGCSeqs k n w α β 0 := by
  ext S
  simp only [mem_validWindowGCSeqs, compliesWindowProbGC_iff, compliesProbGC_iff,
    gcViolationProb_eq_binGCViolationProb,
    binGCViolationProb_le_iff_le_zero_of_lt_min_pos hε hmin]

private def violNum (b : Fin 5 → Fin 5) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin 5) ↦ s.card < 2 ∨ 3 < s.card),
    ∏ j : Fin 5, if j ∈ s then (b j).1 else 4 - (b j).1

private def violNumFast (a0 a1 a2 a3 a4 : ℕ) : ℕ :=
  (4 - a0) * (4 - a1) * (4 - a2) * (4 - a3) * (4 - a4) +
  a0 * (4 - a1) * (4 - a2) * (4 - a3) * (4 - a4) +
  (4 - a0) * a1 * (4 - a2) * (4 - a3) * (4 - a4) +
  (4 - a0) * (4 - a1) * a2 * (4 - a3) * (4 - a4) +
  (4 - a0) * (4 - a1) * (4 - a2) * a3 * (4 - a4) +
  (4 - a0) * (4 - a1) * (4 - a2) * (4 - a3) * a4 +
  (4 - a0) * a1 * a2 * a3 * a4 + a0 * (4 - a1) * a2 * a3 * a4 +
  a0 * a1 * (4 - a2) * a3 * a4 + a0 * a1 * a2 * (4 - a3) * a4 +
  a0 * a1 * a2 * a3 * (4 - a4) + a0 * a1 * a2 * a3 * a4

private lemma poissonBinomialWeight_fin5_eq (b : Fin 5 → Fin 5) (s : Finset (Fin 5)) :
    (poissonBinomialWeight (fun j : Fin 5 ↦ binProbUnit 4 (b j)) s : ℝ) =
      ((∏ j : Fin 5, if j ∈ s then (b j).1 else 4 - (b j).1 : ℕ) : ℝ) / 1024 := by
  classical
  rw [poissonBinomialWeight_def]; push_cast
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, coe_binProbUnit, Nat.cast_ofNat]
  have hcompl : ∏ j ∈ sᶜ, (1 - ((b j).1 : ℝ) / 4) =
      ∏ j ∈ sᶜ, (((4 - (b j).1 : ℕ) : ℝ) / 4) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Nat.cast_sub (Nat.le_of_lt_succ (b j).2)]; ring
  have hprod : (∏ j ∈ s, ((b j).1 : ℝ) / 4) * (∏ j ∈ sᶜ, ((4 - (b j).1 : ℕ) : ℝ) / 4) =
      ∏ j : Fin 5, ((if j ∈ s then (b j).1 else 4 - (b j).1 : ℕ) : ℝ) / 4 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 5 ↦ j ∈ s)]
    congr 1
    · exact Finset.prod_congr (by ext j; simp) fun j hj ↦ by simp [Finset.mem_filter.mp hj]
    · exact Finset.prod_congr (by ext j; simp) fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hcompl, hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num [Nat.cast_prod]

private lemma binGCViolationProb_fin5_eq_violNum_div (b : Fin 5 → Fin 5) :
    binGCViolationProb (0.4 : ℝ) (0.6 : ℝ) b = (violNum b : ℝ) / 1024 := by
  classical
  rw [binGCViolationProb_def, binGCCountMeasure_def, measureReal_def, measureReal_def,
    poissonBinomialMeasure_apply, poissonBinomialMeasure_apply,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal, Set.mem_ofPred_eq]
  have hf1 : Finset.univ.filter (fun s : Finset (Fin 5) ↦ (s.card : ℝ) < ((5 : ℕ) : ℝ) * 0.4) =
      Finset.univ.filter (fun s : Finset (Fin 5) ↦ s.card < 2) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show ((5 : ℕ) : ℝ) * 0.4 = ((2 : ℕ) : ℝ) by norm_num, Nat.cast_lt]
  have hf2 : Finset.univ.filter (fun s : Finset (Fin 5) ↦ ((5 : ℕ) : ℝ) * 0.6 < (s.card : ℝ)) =
      Finset.univ.filter (fun s : Finset (Fin 5) ↦ 3 < s.card) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show ((5 : ℕ) : ℝ) * 0.6 = ((3 : ℕ) : ℝ) by norm_num, Nat.cast_lt]
  rw [hf1, hf2, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
  have hunion : Finset.univ.filter (fun s : Finset (Fin 5) ↦ s.card < 2) ∪
      Finset.univ.filter (fun s : Finset (Fin 5) ↦ 3 < s.card) =
      Finset.univ.filter (fun s : Finset (Fin 5) ↦ s.card < 2 ∨ 3 < s.card) := by ext s; simp
  rw [hunion, violNum, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ ↦ poissonBinomialWeight_fin5_eq b s

private lemma violNum_comp_perm (b : Fin 5 → Fin 5) (π : Equiv.Perm (Fin 5)) :
    violNum (b ∘ π) = violNum b := by
  unfold violNum
  refine Finset.sum_equiv (Equiv.finsetCongr π) (fun s ↦ by simp [Equiv.finsetCongr_apply])
    fun s _ ↦ Fintype.prod_equiv π _ _ fun j ↦ by simp [Equiv.finsetCongr_apply]

private lemma violNum_eq_violNumFast (b : Fin 5 → Fin 5) :
    violNum b = violNumFast (b 0).1 (b 1).1 (b 2).1 (b 3).1 (b 4).1 := by
  have hsets :
      Finset.univ.filter (fun s : Finset (Fin 5) ↦ s.card < 2 ∨ 3 < s.card) =
        ({∅, {0}, {1}, {2}, {3}, {4},
          {1, 2, 3, 4}, {0, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3},
          {0, 1, 2, 3, 4}} : Finset (Finset (Fin 5))) := by decide
  rw [violNum, hsets]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [Fin.prod_univ_five, violNumFast]
  ring

private lemma violNumFast_sorted :
    ∀ a0 a1 a2 a3 a4 : Fin 5, a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      violNumFast a0.1 a1.1 a2.1 a3.1 a4.1 = 0 ∨
        64 ≤ violNumFast a0.1 a1.1 a2.1 a3.1 a4.1 := by decide

/-- The concrete length-$5$ probability-bin window $(0, 1, 1, 4, 4)$ at resolution $k = 4$ from
Appendix B, attaining the minimum positive window violation probability $1 / 16$ for
$\alpha = 0.4$ and $\beta = 0.6$. -/
def remark16Window : Fin 5 → Fin 5 := ![0, 1, 1, 4, 4]

/-- Definitional expansion of `remark16Window`. -/
theorem remark16Window_def : remark16Window = ![0, 1, 1, 4, 4] := by rfl

/-- For $k = 4$, $w = 5$, $\alpha = 0.4$, and $\beta = 0.6$, `remark16Window = ![0, 1, 1, 4, 4]`
has exact GC violation probability $1 / 16 = 0.0625$. -/
theorem binGCViolationProb_remark16Window :
    binGCViolationProb (0.4 : ℝ) (0.6 : ℝ) remark16Window = 1 / 16 := by
  rw [binGCViolationProb_fin5_eq_violNum_div, violNum_eq_violNumFast]
  norm_num [remark16Window_def, violNumFast]

/-- The error tolerance $\epsilon = 0.05$ from Remark 16 lies strictly below $1 / 16$. -/
theorem lt_binGCViolationProb_remark16Window :
    (0.05 : ℝ) < binGCViolationProb (0.4 : ℝ) (0.6 : ℝ) remark16Window := by
  rw [binGCViolationProb_remark16Window]; norm_num

/-- **Appendix B Threshold Note**: For $k = 4$, $w = 5$, $\alpha = 0.4$, and $\beta = 0.6$,
every length-$5$ probability-bin window with strictly positive GC violation probability has
violation probability at least $1 / 16$ (attained by `remark16Window`). -/
theorem one_div_sixteen_le_binGCViolationProb_of_pos (b : Fin 5 → Fin 5)
    (hpos : 0 < binGCViolationProb (0.4 : ℝ) (0.6 : ℝ) b) :
    (1 / 16 : ℝ) ≤ binGCViolationProb (0.4 : ℝ) (0.6 : ℝ) b := by
  rw [binGCViolationProb_fin5_eq_violNum_div] at hpos ⊢
  let π : Equiv.Perm (Fin 5) := Tuple.sort b
  have hmono : Monotone (b ∘ π) := Tuple.monotone_sort b
  have hv : violNum b = violNumFast (b (π 0)).1 (b (π 1)).1 (b (π 2)).1
      (b (π 3)).1 (b (π 4)).1 := by
    rw [← violNum_comp_perm b π, violNum_eq_violNumFast]; rfl
  have hcases := violNumFast_sorted (b (π 0)) (b (π 1)) (b (π 2)) (b (π 3)) (b (π 4))
    (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
  rw [← hv] at hcases
  rcases hcases with h0 | h64
  · rw [h0] at hpos; norm_num at hpos
  · have h64r : (64 : ℝ) ≤ (violNum b : ℝ) := by exact_mod_cast h64
    linarith

/-- **Remark 16 & Appendix B Threshold Note** ($k = 4, w = 5, \alpha = 0.4, \beta = 0.6$):
Because $\epsilon = 0.05 < 1 / 16$, $T_{0.05} = T_0$. -/
theorem windowTransitionMatrix_remark16_eq_zero :
    windowTransitionMatrix 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ) (0.05 : ℝ) =
      windowTransitionMatrix 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ) 0 :=
  windowTransitionMatrix_eq_zero_of_lt_min_pos 4 5 (by decide) (0.4 : ℝ) (0.6 : ℝ) (0.05 : ℝ)
    (by norm_num) fun b hb ↦
      lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_binGCViolationProb_of_pos b hb)

/-- **Remark 16 & Appendix B Threshold Note** ($k = 4, w = 5, \alpha = 0.4, \beta = 0.6$):
Because $\epsilon = 0.05 < 1 / 16$, $\mathcal{V}_{\mathrm{w-GC}}(0.05) =
\mathcal{V}_{\mathrm{w-GC}}(0)$ for every sequence length $n$. -/
theorem validWindowGCSeqs_remark16_eq_zero (n : ℕ) :
    validWindowGCSeqs 4 n 5 (0.4 : ℝ) (0.6 : ℝ) (0.05 : ℝ) =
      validWindowGCSeqs 4 n 5 (0.4 : ℝ) (0.6 : ℝ) 0 :=
  validWindowGCSeqs_eq_zero_of_lt_min_pos 4 n 5 (0.4 : ℝ) (0.6 : ℝ) (0.05 : ℝ) (by norm_num)
    fun b hb ↦ lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_binGCViolationProb_of_pos b hb)

end Papers.arxiv_2610_09998
end
