module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2605_18885.StaircaseStack

/-!
# Sequential Preisach Relay, 2D Preisach Integral, and Mayergoyz Wiping Property

This module formalizes the genuine sequential discrete-time elementary Preisach relay
$\hat{\gamma}_{\alpha,\beta}[u](n)$ and the 2D Lebesgue Bochner Preisach integral operator
$\mathcal{P}_\mu[u](n) = \iint_{\mathcal{T}} \hat{\gamma}_{\alpha,\beta}[u](n)\,\mu(\alpha,\beta)
\,d\alpha\,d\beta$ from `arXiv:2605.18885v1`:

- **Sequential relay & 2D Preisach integral**: `seqRelayStep`, `seqPreisachRelayBool`,
  `seqPreisachRelay`, `seqPreisachRelayRat`, `seqPreisachRelayPM`, `unitPreisachTriangle`, and
  `preisachIntegral`.
- **Counterexamples under strict Definition 3 (`extremumStack`)**:
  `not_isRateIndependent_seqPreisachRelay` and `not_isRateIndependent_preisachIntegral`, showing
  that because Definition 3 drops unclosed ascending endpoints (`M_i > m_i`),
  `extremumStack [0, 1/2] = [] = extremumStack [0, 1]` fails to determine either the true relay
  or the true 2D Preisach integral.
- **Mayergoyz's wiping-out theorem under `staircaseStack`**:
  `seqPreisachRelayBool_eq_relayStack_staircaseStack` proves that for all $\beta < \alpha$ and all
  $u \in \mathcal{G}_L^+$, the sequential relay output equals `relayStack α β (staircaseStack u)`,
  yielding `isRateIndependentStaircase_seqPreisachRelay`,
  `seqPreisachRelayRat_isInClassRRatStaircase`, `seqPreisachRelay_rat_isInClassRStaircase`,
  and `isRateIndependentStaircase_preisachIntegral`.

## Main declarations

- `Papers.arxiv_2605_18885.seqRelayStep`, `Papers.arxiv_2605_18885.seqPreisachRelayBool`,
  `Papers.arxiv_2605_18885.seqPreisachRelayRat`, `Papers.arxiv_2605_18885.seqPreisachRelay`,
  `Papers.arxiv_2605_18885.seqPreisachRelayPM`, `Papers.arxiv_2605_18885.unitPreisachTriangle`,
  `Papers.arxiv_2605_18885.preisachIntegral`.
- `Papers.arxiv_2605_18885.not_isRateIndependent_seqPreisachRelay`,
  `Papers.arxiv_2605_18885.not_isRateIndependent_preisachIntegral`.
- `Papers.arxiv_2605_18885.relayStackStep`, `Papers.arxiv_2605_18885.relayStack`,
  `Papers.arxiv_2605_18885.seqPreisachRelayBool_eq_relayStack_staircaseStack`,
  `Papers.arxiv_2605_18885.isRateIndependentStaircase_seqPreisachRelay`,
  `Papers.arxiv_2605_18885.seqPreisachRelayRat_isInClassRRatStaircase`,
  `Papers.arxiv_2605_18885.seqPreisachRelay_rat_isInClassRStaircase`,
  `Papers.arxiv_2605_18885.isRateIndependentStaircase_preisachIntegral`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  `\label{prop:suff}` (lines 305–310), `\label{sec:discussion}` (Section 5.4, lines 511–515).
-/

public section

namespace Papers.arxiv_2605_18885

open MeasureTheory

/-! ### True Sequential Discrete-Time Preisach Relay and 2D Preisach Integral -/

section SequentialPreisach

/-- Single sequential time-step update of the elementary Preisach relay
$\hat{\gamma}_{\alpha,\beta}$ starting in Boolean state `state` upon real input `x`:
switches ON (`true`) for `α ≤ x`, OFF (`false`) for `x ≤ β`, and retains memory for
`β < x < α`. -/
@[expose]
noncomputable def seqRelayStep (α β : ℝ) (state : Bool) (x : ℝ) : Bool :=
  if α ≤ x then true else if x ≤ β then false else state

/-- Definitional characterization of `seqRelayStep`. -/
lemma seqRelayStep_def (α β : ℝ) (state : Bool) (x : ℝ) :
    seqRelayStep α β state x = if α ≤ x then true else if x ≤ β then false else state := rfl

/-- Boolean state of the sequential Preisach relay $\hat{\gamma}_{\alpha,\beta}[u](n)$ started
from the unexcited state `false` and driven sequentially through `u.toList` (`GridPoint.toReal`). -/
@[expose]
noncomputable def seqPreisachRelayBool {L : ℕ} (α β : ℝ) (u : GridSeq L) : Bool :=
  (u.toList.map GridPoint.toReal).foldl (seqRelayStep α β) false

/-- Definitional characterization of `seqPreisachRelayBool`. -/
lemma seqPreisachRelayBool_def {L : ℕ} (α β : ℝ) (u : GridSeq L) :
    seqPreisachRelayBool α β u = (u.toList.map GridPoint.toReal).foldl (seqRelayStep α β) false :=
  rfl

/-- Rational-valued sequential Preisach relay functional in $\{0, 1\} \subset \mathbb{Q}$. -/
@[expose]
noncomputable def seqPreisachRelayRat {L : ℕ} (α β : ℚ) (u : GridSeq L) : ℚ :=
  if seqPreisachRelayBool (α : ℝ) (β : ℝ) u then 1 else 0

/-- Definitional characterization of `seqPreisachRelayRat`. -/
lemma seqPreisachRelayRat_def {L : ℕ} (α β : ℚ) (u : GridSeq L) :
    seqPreisachRelayRat α β u = if seqPreisachRelayBool (α : ℝ) (β : ℝ) u then 1 else 0 := rfl

/-- Active-indicator real-valued sequential Preisach relay functional
$\hat{\gamma}_{\alpha,\beta}[u](n) \in \{0, 1\} \subset \mathbb{R}$. -/
@[expose]
noncomputable def seqPreisachRelay {L : ℕ} (α β : ℝ) (u : GridSeq L) : ℝ :=
  if seqPreisachRelayBool α β u then 1 else 0

/-- Definitional characterization of `seqPreisachRelay`. -/
lemma seqPreisachRelay_def {L : ℕ} (α β : ℝ) (u : GridSeq L) :
    seqPreisachRelay α β u = if seqPreisachRelayBool α β u then 1 else 0 := rfl

/-- Casting `seqPreisachRelayRat α β u` to `ℝ` equals `seqPreisachRelay (α : ℝ) (β : ℝ) u`. -/
@[simp, grind =]
lemma coe_seqPreisachRelayRat {L : ℕ} (α β : ℚ) (u : GridSeq L) :
    (seqPreisachRelayRat α β u : ℝ) = seqPreisachRelay (α : ℝ) (β : ℝ) u := by
  rw [seqPreisachRelayRat_def, seqPreisachRelay_def]
  split_ifs <;> simp

/-- Signed $\{-1, +1\}$ sequential Preisach relay functional
$2\hat{\gamma}_{\alpha,\beta}[u](n) - 1$. -/
@[expose]
noncomputable def seqPreisachRelayPM {L : ℕ} (α β : ℝ) (u : GridSeq L) : ℝ :=
  if seqPreisachRelayBool α β u then 1 else -1

/-- Definitional characterization of `seqPreisachRelayPM`. -/
lemma seqPreisachRelayPM_def {L : ℕ} (α β : ℝ) (u : GridSeq L) :
    seqPreisachRelayPM α β u = if seqPreisachRelayBool α β u then 1 else -1 := rfl

/-- Classical Preisach triangle $\mathcal{T} = \{(\alpha, \beta) \in [0, 1]^2 : \beta \le \alpha\}$
in $\mathbb{R}^2$. -/
@[expose]
def unitPreisachTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

/-- Strict interior Preisach triangle $\{(\alpha, \beta) \in [0, 1]^2 : \beta < \alpha\}$. -/
@[expose]
def strictUnitPreisachTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 1}

/-- Definitional characterization of `unitPreisachTriangle`. -/
lemma unitPreisachTriangle_def :
    unitPreisachTriangle = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := rfl

/-- `unitPreisachTriangle` is Borel measurable in `ℝ × ℝ`. -/
lemma measurableSet_unitPreisachTriangle : MeasurableSet unitPreisachTriangle := by
  have h1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ (1 : ℝ)} :=
    measurableSet_le measurable_fst measurable_const
  simpa [unitPreisachTriangle, Set.ofPred_and] using h1.inter (h2.inter h3)

/-- Genuine 2D Lebesgue Bochner Preisach integral operator
$\mathcal{P}_\mu[u](n) = \iint_{\mathcal{T}} \hat{\gamma}_{\alpha,\beta}[u](n)\,\mu(\alpha,\beta)
\,d\alpha\,d\beta$. -/
@[expose]
noncomputable def preisachIntegral {L : ℕ} (μ : ℝ × ℝ → ℝ) (u : GridSeq L) : ℝ :=
  ∫ p in unitPreisachTriangle, seqPreisachRelay p.1 p.2 u * μ p

/-- Definitional characterization of `preisachIntegral`. -/
lemma preisachIntegral_def {L : ℕ} (μ : ℝ × ℝ → ℝ) (u : GridSeq L) :
    preisachIntegral μ u =
      ∫ p in unitPreisachTriangle, seqPreisachRelay p.1 p.2 u * μ p := rfl

end SequentialPreisach

/-! ### Mayergoyz Staircase Evaluation and Wiping-Out Theorem -/

section StaircaseWiping

/-- Single-pair transition of the relay on a staircase pair `p = (M, m)` traversed from oldest to
newest (`β < α`). -/
@[expose]
noncomputable def relayStackStep {L : ℕ} (α β : ℝ) (state : Bool)
    (p : GridPoint L × GridPoint L) : Bool :=
  if α ≤ p.1.toReal then decide (β < p.2.toReal)
  else if p.2.toReal ≤ β then false
  else state

/-- Definitional characterization of `relayStackStep`. -/
lemma relayStackStep_def {L : ℕ} (α β : ℝ) (state : Bool) (p : GridPoint L × GridPoint L) :
    relayStackStep α β state p =
      if α ≤ p.1.toReal then decide (β < p.2.toReal)
      else if p.2.toReal ≤ β then false
      else state := rfl

/-- Evaluates a Preisach relay `(α, β)` across a staircase stack `s` from bottom to top. -/
@[expose]
noncomputable def relayStack {L : ℕ} (α β : ℝ) (s : List (GridPoint L × GridPoint L)) : Bool :=
  s.foldl (relayStackStep α β) false

/-- Definitional characterization of `relayStack`. -/
lemma relayStack_def {L : ℕ} (α β : ℝ) (s : List (GridPoint L × GridPoint L)) :
    relayStack α β s = s.foldl (relayStackStep α β) false := rfl

/-- Evaluating `relayStack α β` on the empty list yields `false`. -/
@[simp, grind =]
lemma relayStack_nil {L : ℕ} (α β : ℝ) :
    relayStack α β ([] : List (GridPoint L × GridPoint L)) = false := rfl

private lemma relayStack_cons_rev {L : ℕ} (α β : ℝ) (p : GridPoint L × GridPoint L)
    (s : List (GridPoint L × GridPoint L)) :
    relayStack α β (p :: s).reverse =
      relayStackStep α β (relayStack α β s.reverse) p := by
  rw [relayStack_def, relayStack_def, List.reverse_cons, List.foldl_concat]

private lemma gridPoint_toReal_mono {L : ℕ} : Monotone (GridPoint.toReal (L := L)) := by
  intro x y hxy
  rw [GridPoint.toReal_def, GridPoint.toReal_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) (Nat.cast_nonneg L)

private lemma seqRelayStep_idemp (α β : ℝ) (b : Bool) (x : ℝ) :
    seqRelayStep α β (seqRelayStep α β b x) x = seqRelayStep α β b x := by
  rw [seqRelayStep_def, seqRelayStep_def]
  split_ifs <;> rfl

private lemma seqRelayStep_pair {α β M m : ℝ} (hβα : β < α) (hmM : m ≤ M) (b : Bool) :
    seqRelayStep α β (seqRelayStep α β b M) m =
      if α ≤ M then decide (β < m) else if m ≤ β then false else b := by
  rw [seqRelayStep_def, seqRelayStep_def]
  by_cases hαM : α ≤ M
  · simp only [hαM, ↓reduceIte]
    by_cases hαm : α ≤ m
    · have hβm : β < m := hβα.trans_le hαm
      simp [hαm, hβm]
    · by_cases hmβ : m ≤ β
      · simp [hαm, hmβ, not_lt_of_ge hmβ]
      · have hβm : β < m := lt_of_not_ge hmβ
        simp [hαm, hmβ, hβm]
  · have hMα : M < α := lt_of_not_ge hαM
    have hmα : m < α := hmM.trans_lt hMα
    have hnam : ¬ (α ≤ m) := not_le_of_gt hmα
    simp only [hαM, hnam, ↓reduceIte]
    by_cases hMβ : M ≤ β
    · have hmβ : m ≤ β := hmM.trans hMβ
      simp [hmβ]
    · simp only [hMβ, ↓reduceIte]

private lemma foldl_relayStackStep_eq_false_of_forall_snd_le {L : ℕ} {α β : ℝ}
    {s : List (GridPoint L × GridPoint L)} (h : ∀ q ∈ s, q.2.toReal ≤ β) :
    s.foldl (relayStackStep α β) false = false := by
  induction s with
  | nil => rfl
  | cons q rest ih =>
    have hq : q.2.toReal ≤ β := h q (by simp)
    have hstep : relayStackStep α β false q = false := by
      rw [relayStackStep_def]
      split_ifs
      · exact decide_eq_false (not_lt_of_ge hq)
      · rfl
    rw [List.foldl_cons, hstep]
    exact ih fun r hr ↦ h r (by simp [hr])

private lemma relayStack_popWhileMax_of_lt {L : ℕ} {α β : ℝ} {M : GridPoint L}
    (hMα : M.toReal < α) {s : List (GridPoint L × GridPoint L)}
    (hmin : List.Pairwise (fun a b ↦ a.2 > b.2) s) :
    relayStack α β (popWhileMax M s).reverse = relayStack α β s.reverse := by
  induction s with
  | nil => simp
  | cons q rest ih =>
    rcases q with ⟨M', m'⟩
    rw [popWhileMax_cons]
    split_ifs with hle
    · have hM'α : M'.toReal < α := (gridPoint_toReal_mono hle).trans_lt hMα
      have hnM' : ¬ (α ≤ M'.toReal) := not_le_of_gt hM'α
      rw [ih hmin.tail, relayStack_cons_rev, relayStackStep_def]
      simp only [hnM', ↓reduceIte]
      by_cases hm'β : m'.toReal ≤ β
      · simp only [hm'β, ↓reduceIte]
        rw [relayStack_def]
        exact foldl_relayStackStep_eq_false_of_forall_snd_le (α := α) fun r hr ↦
          (gridPoint_toReal_mono
            ((List.pairwise_cons.mp hmin).1 r (List.mem_reverse.mp hr)).le).trans hm'β
      · simp [hm'β]
    · rfl

private lemma seqRelayStep_popWhileMin_step {α β M m M' m' : ℝ}
    (hmM : m ≤ M) (hMM' : M ≤ M') (hmm' : m ≤ m') (prev : Bool) :
    seqRelayStep α β (seqRelayStep α β prev M') m =
      seqRelayStep α β
        (seqRelayStep α β (if α ≤ M' then decide (β < m') else if m' ≤ β then false else prev)
          M) m := by
  by_cases hαm : α ≤ m
  · rw [seqRelayStep_def (x := m), seqRelayStep_def (x := m)]
    simp [hαm]
  · by_cases hmβ : m ≤ β
    · rw [seqRelayStep_def (x := m), seqRelayStep_def (x := m)]
      simp [hαm, hmβ]
    · have hβm : β < m := lt_of_not_ge hmβ
      have hβM : β < M := hβm.trans_le hmM
      have hm'β : ¬ (m' ≤ β) := not_le_of_gt (hβm.trans_le hmm')
      have hMβ : ¬ (M ≤ β) := not_le_of_gt hβM
      have hM'β : ¬ (M' ≤ β) := not_le_of_gt (hβM.trans_le hMM')
      have hβm' : β < m' := hβm.trans_le hmm'
      rw [seqRelayStep_def (x := m), seqRelayStep_def (x := m)]
      simp only [hαm, hmβ, ↓reduceIte]
      by_cases hαM' : α ≤ M'
      · have htrue : seqRelayStep α β prev M' = true := by
          rw [seqRelayStep_def]; simp [hαM']
        rw [htrue]
        simp only [hαM', hβm', decide_true, ↓reduceIte]
        rw [seqRelayStep_def]
        by_cases hαM : α ≤ M <;> simp [hαM, hMβ]
      · have hαM : ¬ (α ≤ M) := fun h ↦ hαM' (h.trans hMM')
        simp only [hαM', hm'β, ↓reduceIte]
        rw [seqRelayStep_def, seqRelayStep_def]
        simp [hαM', hM'β, hαM, hMβ]

private lemma relayStack_popWhileMin {L : ℕ} {α β : ℝ} (hβα : β < α) (M m : GridPoint L)
    (hmM : m ≤ M) (s : List (GridPoint L × GridPoint L))
    (hmax : List.Pairwise (fun a b ↦ a.1 < b.1) s)
    (hM_lt : ∀ p ∈ s, M < p.1) :
    relayStack α β (((popWhileMin M m s).1, m) :: (popWhileMin M m s).2).reverse =
      seqRelayStep α β (seqRelayStep α β (relayStack α β s.reverse) M.toReal) m.toReal := by
  induction s generalizing M with
  | nil =>
    rw [popWhileMin_nil, relayStack_cons_rev, List.reverse_nil, relayStack_nil, relayStackStep_def]
    exact (seqRelayStep_pair hβα (gridPoint_toReal_mono hmM) false).symm
  | cons q rest ih =>
    rcases q with ⟨M', m'⟩
    rw [popWhileMin_cons]
    have hMM' : M < M' := hM_lt (M', m') (by simp)
    have hM'_lt : ∀ p ∈ rest, M' < p.1 := (List.pairwise_cons.mp hmax).1
    split_ifs with hmm'
    · rw [ih M' (hmM.trans hMM'.le) hmax.tail hM'_lt,
        relayStack_cons_rev, relayStackStep_def]
      exact seqRelayStep_popWhileMin_step (gridPoint_toReal_mono hmM)
        (gridPoint_toReal_mono hMM'.le) (gridPoint_toReal_mono hmm')
        (relayStack α β rest.reverse)
    · rw [relayStack_cons_rev, relayStackStep_def]
      exact (seqRelayStep_pair hβα (gridPoint_toReal_mono hmM) _).symm

private noncomputable def evalStaircase {L : ℕ} (α β : ℝ) (st : StackState L) : Bool :=
  relayStack α β (finalizeStaircase st).reverse

private lemma evalStaircase_init {L : ℕ} {α β : ℝ} (hβα : β < α) (x : GridPoint L) :
    evalStaircase α β ⟨[], none, x, .flat⟩ = seqRelayStep α β false x.toReal := by
  rw [evalStaircase, finalizeStaircase_def]
  dsimp only [popWhileMax_nil]
  rw [relayStack_cons_rev, List.reverse_nil, relayStack_nil, relayStackStep_def]
  dsimp only
  rw [← seqRelayStep_pair hβα (le_rfl : x.toReal ≤ x.toReal) false, seqRelayStep_idemp]

private lemma evalStaircase_ePrev_idemp {L t : ℕ} {α β : ℝ} (hβα : β < α)
    {st : StackState L} (hinv : TopStackInv t st) :
    seqRelayStep α β (evalStaircase α β st) st.ePrev.toReal = evalStaircase α β st := by
  rw [evalStaircase, finalizeStaircase_def]
  cases hpm : st.pendingMax with
  | none =>
    dsimp only
    rw [relayStack_cons_rev, relayStackStep_def,
      ← seqRelayStep_pair hβα (le_rfl : st.ePrev.toReal ≤ st.ePrev.toReal) _]
    exact seqRelayStep_idemp α β _ st.ePrev.toReal
  | some M =>
    dsimp only
    obtain ⟨hMle, _, _, _⟩ :=
      popWhileMin_spec M st.ePrev st.topPairs hinv.max_lt hinv.min_gt (hinv.some_lt_max M hpm)
    have heM : st.ePrev ≤ (popWhileMin M st.ePrev st.topPairs).1 :=
      (hinv.some_ePrev_lt M hpm).le.trans hMle
    rw [relayStack_cons_rev, relayStackStep_def,
      ← seqRelayStep_pair hβα (gridPoint_toReal_mono heM) _]
    exact seqRelayStep_idemp α β _ st.ePrev.toReal

private lemma evalStaircase_step {L t : ℕ} {α β : ℝ} (hβα : β < α)
    {st : StackState L} (hinv : TopStackInv t st) (u : GridPoint L) :
    evalStaircase α β (stackStep st u) = seqRelayStep α β (evalStaircase α β st) u.toReal := by
  by_cases heq : u = st.ePrev
  · rw [stackStep_def]
    simp only [heq, ↓reduceIte]
    exact (evalStaircase_ePrev_idemp hβα hinv).symm
  · rw [stackStep_def]
    simp only [heq, ↓reduceIte]
    cases hdir : st.dir with
    | flat =>
      have hnone : st.pendingMax = none := by
        cases hpm : st.pendingMax with
        | none => rfl
        | some M =>
          have hd : st.dir = .down := hinv.dir_down_iff.mpr (by simp [hpm])
          rw [hdir] at hd; cases hd
      dsimp only
      by_cases hlt : st.ePrev < u
      · simp only [hlt, ↓reduceIte]
        rw [evalStaircase, finalizeStaircase_def, hnone]
        dsimp only
        rw [evalStaircase, finalizeStaircase_def, hnone]
        dsimp only
        rw [hinv.flat_nil hdir, popWhileMax_nil, popWhileMax_nil,
          relayStack_cons_rev, relayStack_cons_rev, List.reverse_nil, relayStack_nil,
          relayStackStep_def, relayStackStep_def,
          ← seqRelayStep_pair hβα (le_rfl : u.toReal ≤ u.toReal) false,
          ← seqRelayStep_pair hβα (le_rfl : st.ePrev.toReal ≤ st.ePrev.toReal) false,
          seqRelayStep_idemp, seqRelayStep_idemp]
        by_cases hαu : α ≤ u.toReal
        · rw [seqRelayStep_def (x := u.toReal), seqRelayStep_def (x := u.toReal)]
          simp [hαu]
        · have huα : u.toReal < α := lt_of_not_ge hαu
          have heα : st.ePrev.toReal < α := (gridPoint_toReal_mono hlt.le).trans_lt huα
          have hneα : ¬ (α ≤ st.ePrev.toReal) := not_le_of_gt heα
          have hfalse : seqRelayStep α β false st.ePrev.toReal = false := by
            rw [seqRelayStep_def]
            simp only [hneα, ↓reduceIte]
            split_ifs <;> rfl
          rw [hfalse]
      · simp only [hlt, ↓reduceIte]
        have hu_lt : u < st.ePrev := lt_of_le_of_ne (le_of_not_gt hlt) heq
        rw [evalStaircase, finalizeStaircase_def]
        dsimp only
        rw [evalStaircase, finalizeStaircase_def, hnone]
        dsimp only
        rw [hinv.flat_nil hdir, popWhileMax_nil, popWhileMin_nil,
          relayStack_cons_rev, relayStack_cons_rev, List.reverse_nil, relayStack_nil,
          relayStackStep_def, relayStackStep_def,
          ← seqRelayStep_pair hβα (gridPoint_toReal_mono hu_lt.le) false,
          ← seqRelayStep_pair hβα (le_rfl : st.ePrev.toReal ≤ st.ePrev.toReal) false,
          seqRelayStep_idemp]
    | up =>
      have hnone : st.pendingMax = none := by
        cases hpm : st.pendingMax with
        | none => rfl
        | some M =>
          have hd : st.dir = .down := hinv.dir_down_iff.mpr (by simp [hpm])
          rw [hdir] at hd; cases hd
      dsimp only
      by_cases hlt : st.ePrev < u
      · simp only [hlt, ↓reduceIte]
        rw [evalStaircase, finalizeStaircase_def, hnone]
        dsimp only
        rw [evalStaircase, finalizeStaircase_def, hnone]
        dsimp only
        rw [relayStack_cons_rev, relayStack_cons_rev, relayStackStep_def, relayStackStep_def,
          ← seqRelayStep_pair hβα (le_rfl : u.toReal ≤ u.toReal) _,
          ← seqRelayStep_pair hβα (le_rfl : st.ePrev.toReal ≤ st.ePrev.toReal) _,
          seqRelayStep_idemp, seqRelayStep_idemp]
        by_cases hαu : α ≤ u.toReal
        · rw [seqRelayStep_def (x := u.toReal), seqRelayStep_def (x := u.toReal)]
          simp [hαu]
        · have huα : u.toReal < α := lt_of_not_ge hαu
          have heα : st.ePrev.toReal < α := (gridPoint_toReal_mono hlt.le).trans_lt huα
          rw [relayStack_popWhileMax_of_lt huα hinv.min_gt,
            relayStack_popWhileMax_of_lt heα hinv.min_gt]
          set P := relayStack α β st.topPairs.reverse
          have hneα : ¬ (α ≤ st.ePrev.toReal) := not_le_of_gt heα
          by_cases heβ : st.ePrev.toReal ≤ β
          · have hP : P = false := by
              dsimp only [P]
              rw [relayStack_def]
              exact foldl_relayStackStep_eq_false_of_forall_snd_le fun q hq ↦
                (gridPoint_toReal_mono (hinv.none_min_lt hnone q (List.mem_reverse.mp hq)).le).trans
                  heβ
            rw [seqRelayStep_def (x := u.toReal), seqRelayStep_def (x := u.toReal),
              seqRelayStep_def (x := st.ePrev.toReal)]
            simp only [hneα, heβ, ↓reduceIte, hP]
          · rw [seqRelayStep_def (x := u.toReal), seqRelayStep_def (x := u.toReal),
              seqRelayStep_def (x := st.ePrev.toReal)]
            simp only [hneα, heβ, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hu_lt : u < st.ePrev := lt_of_le_of_ne (le_of_not_gt hlt) heq
        rw [evalStaircase, finalizeStaircase_def]
        dsimp only
        rw [evalStaircase, finalizeStaircase_def, hnone]
        dsimp only
        set s₀ := popWhileMax st.ePrev st.topPairs
        have hsuf : s₀ <:+ st.topPairs := popWhileMax_suffix st.ePrev st.topPairs
        have hpop := relayStack_popWhileMin hβα st.ePrev u hu_lt.le s₀
          (hinv.max_lt.sublist hsuf.sublist) (popWhileMax_lt_fst st.ePrev hinv.max_lt)
        rw [hpop, relayStack_cons_rev, relayStackStep_def,
          ← seqRelayStep_pair hβα (le_rfl : st.ePrev.toReal ≤ st.ePrev.toReal)
            (relayStack α β s₀.reverse),
          seqRelayStep_idemp]
    | down =>
      have hsome_is : st.pendingMax.isSome = true := hinv.dir_down_iff.mp hdir
      rcases Option.isSome_iff_exists.mp hsome_is with ⟨M, hpm⟩
      dsimp only
      by_cases hlt : u < st.ePrev
      · simp only [hlt, ↓reduceIte, hpm]
        rw [evalStaircase, finalizeStaircase_def]
        dsimp only
        rw [evalStaircase, finalizeStaircase_def, hpm]
        dsimp only
        have hu_lt_M : u < M := hlt.trans (hinv.some_ePrev_lt M hpm)
        have he_lt_M : st.ePrev < M := hinv.some_ePrev_lt M hpm
        rw [relayStack_popWhileMin hβα M u hu_lt_M.le st.topPairs hinv.max_lt
              (hinv.some_lt_max M hpm),
            relayStack_popWhileMin hβα M st.ePrev he_lt_M.le st.topPairs hinv.max_lt
              (hinv.some_lt_max M hpm)]
        set Q := seqRelayStep α β (relayStack α β st.topPairs.reverse) M.toReal
        by_cases huβ : u.toReal ≤ β
        · rw [seqRelayStep_def (x := u.toReal), seqRelayStep_def (x := u.toReal)]
          have hαu : ¬ (α ≤ u.toReal) := not_le_of_gt (huβ.trans_lt hβα)
          simp [hαu, huβ]
        · have hβu : β < u.toReal := lt_of_not_ge huβ
          have hβe : β < st.ePrev.toReal := hβu.trans_le (gridPoint_toReal_mono hlt.le)
          have hneβ : ¬ (st.ePrev.toReal ≤ β) := not_le_of_gt hβe
          by_cases hαe : α ≤ st.ePrev.toReal
          · have hαM : α ≤ M.toReal := hαe.trans (gridPoint_toReal_mono he_lt_M.le)
            have hQ : Q = true := by
              dsimp only [Q]
              rw [seqRelayStep_def]
              simp [hαM]
            have hstep_e : seqRelayStep α β Q st.ePrev.toReal = true := by
              rw [seqRelayStep_def]
              simp [hαe]
            rw [hstep_e, hQ]
          · have hstep_e : seqRelayStep α β Q st.ePrev.toReal = Q := by
              rw [seqRelayStep_def]
              simp [hαe, hneβ]
            rw [hstep_e]
      · simp only [hlt, ↓reduceIte, hpm]
        set res := popWhileMin M st.ePrev st.topPairs
        have hsuf : res.2 <:+ st.topPairs :=
          (popWhileMin_spec M st.ePrev st.topPairs hinv.max_lt hinv.min_gt
            (hinv.some_lt_max M hpm)).2.1
        have hmin_res : List.Pairwise (fun a b ↦ a.2 > b.2) res.2 :=
          hinv.min_gt.sublist hsuf.sublist
        have hmin_tail : ∀ p ∈ res.2, p.2 < st.ePrev :=
          (popWhileMin_spec M st.ePrev st.topPairs hinv.max_lt hinv.min_gt
            (hinv.some_lt_max M hpm)).2.2.2
        have hmin_s1 : List.Pairwise (fun a b ↦ a.2 > b.2) ((res.1, st.ePrev) :: res.2) :=
          List.pairwise_cons.mpr ⟨hmin_tail, hmin_res⟩
        rw [evalStaircase, finalizeStaircase_def]
        dsimp only
        rw [evalStaircase, finalizeStaircase_def, hpm]
        dsimp only
        rw [relayStack_cons_rev, relayStackStep_def,
          ← seqRelayStep_pair hβα (le_rfl : u.toReal ≤ u.toReal) _, seqRelayStep_idemp]
        by_cases hαu : α ≤ u.toReal
        · rw [seqRelayStep_def (x := u.toReal), seqRelayStep_def (x := u.toReal)]
          simp [hαu]
        · have huα : u.toReal < α := lt_of_not_ge hαu
          rw [relayStack_popWhileMax_of_lt huα hmin_s1]

private lemma evalStaircase_snoc {L : ℕ} {α β : ℝ} (hβα : β < α)
    (x₀ : GridPoint L) (xs : List (GridPoint L)) :
    (xs.map GridPoint.toReal).foldl (seqRelayStep α β) (evalStaircase α β ⟨[], none, x₀, .flat⟩) =
      evalStaircase α β (xs.foldl stackStep ⟨[], none, x₀, .flat⟩) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
    let u_ys : GridSeq L := ⟨x₀ :: ys, List.cons_ne_nil x₀ ys⟩
    have hinv : TopStackInv u_ys.order (ys.foldl stackStep ⟨[], none, x₀, .flat⟩) :=
      topStackInv_runStack u_ys
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      ← evalStaircase_step hβα hinv y]

/-- **Mayergoyz Wiping-Out Theorem** (`\label{prop:suff}`, `\label{sec:discussion}` Section 5.4):
for all relay thresholds $\beta < \alpha$ and every nonempty sequence $u \in \mathcal{G}_L^+$, the
output of the genuine sequential Preisach relay $\hat{\gamma}_{\alpha,\beta}[u](n)$ coincides
with evaluating the relay from oldest to newest across the complete staircase stack
`staircaseStack u`. -/
theorem seqPreisachRelayBool_eq_relayStack_staircaseStack {L : ℕ} {α β : ℝ} (hβα : β < α)
    (u : GridSeq L) :
    seqPreisachRelayBool α β u = relayStack α β (staircaseStack u) := by
  have hcons : u.toList = u.head :: u.tail := by
    rcases u with ⟨_ | ⟨x, xs⟩, hne⟩
    · exact False.elim (hne rfl)
    · rfl
  rw [seqPreisachRelayBool_def, hcons, List.map_cons, List.foldl_cons,
    ← evalStaircase_init hβα u.head, evalStaircase_snoc hβα u.head u.tail,
    staircaseStack_def, runStack_def, evalStaircase]

private lemma seqRelayStep_of_le {α β : ℝ} (hαβ : α ≤ β) (b : Bool) (x : ℝ) :
    seqRelayStep α β b x = decide (α ≤ x) := by
  rw [seqRelayStep_def]
  by_cases hαx : α ≤ x
  · simp [hαx]
  · have hxβ : x ≤ β := (lt_of_not_ge hαx).le.trans hαβ
    simp [hαx, hxβ]

private lemma foldl_decide_le (α : ℝ) (x : ℝ) (xs : List ℝ) (b : Bool) :
    (x :: xs).foldl (fun _ y ↦ decide (α ≤ y)) b =
      decide (α ≤ (x :: xs).getLast (List.cons_ne_nil x xs)) := by
  induction xs generalizing x b with
  | nil => simp only [List.foldl_cons, List.foldl_nil, List.getLast_singleton]; rfl
  | cons y rest ih =>
    rw [List.foldl_cons, List.getLast_cons (List.cons_ne_nil y rest)]
    exact ih y (decide (α ≤ x))

private lemma foldl_congr_elem {α β : Type*} (l : List β) (init : α) (f g : α → β → α)
    (h : ∀ a b, f a b = g a b) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, List.foldl_cons, h init x, ih]

private lemma runStack_ePrev_eq_getLast {L : ℕ} (u : GridSeq L) :
    (runStack u).ePrev = u.toList.getLast u.ne_nil := by
  rcases u with ⟨xs, hne⟩
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest =>
    rw [runStack_def, GridSeq.head_def, GridSeq.tail_def, List.head_cons, List.tail_cons]
    have hfold : ∀ (st : StackState L) (l : List (GridPoint L)),
        (l.foldl stackStep st).ePrev = l.foldl (fun _ y ↦ y) st.ePrev := by
      intro st l
      induction l generalizing st with
      | nil => rfl
      | cons y ys ih =>
        rw [List.foldl_cons, List.foldl_cons, ih (stackStep st y)]
        congr 1
        rw [stackStep_def]
        by_cases heq : y = st.ePrev
        · simp [heq]
        · simp only [heq, ↓reduceIte]
          cases st.dir <;> dsimp only <;> split_ifs <;> try rfl
          cases st.pendingMax <;> rfl
    rw [hfold ⟨[], none, x, .flat⟩ rest]
    change rest.foldl (fun _ y ↦ y) x = (x :: rest).getLast (List.cons_ne_nil x rest)
    clear hne
    induction rest generalizing x with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons, List.getLast_cons (List.cons_ne_nil y ys)]
      exact ih y

private lemma staircaseStack_getLast_snd {L : ℕ} (u : GridSeq L) :
    ((staircaseStack u).getLast (staircaseStack_nonempty u)).2 = u.toList.getLast u.ne_nil := by
  have hfin : ∃ p₀ tail₀, finalizeStaircase (runStack u) = p₀ :: tail₀ ∧
      p₀.2 = (runStack u).ePrev := by
    rw [finalizeStaircase_def]
    cases (runStack u).pendingMax <;> exact ⟨_, _, rfl, rfl⟩
  rcases hfin with ⟨p₀, tail₀, hfin_eq, hp₀⟩
  have hst : staircaseStack u = tail₀.reverse ++ [p₀] := by
    rw [staircaseStack_def, hfin_eq, List.reverse_cons]
  have hgl : (staircaseStack u).getLast (staircaseStack_nonempty u) = p₀ := by
    simp only [hst, List.getLast_concat]
  rw [hgl, hp₀, runStack_ePrev_eq_getLast]

/-- For every pair of real thresholds `α β : ℝ`, the sequential Preisach relay
`seqPreisachRelayBool α β` is staircase rate-independent. -/
theorem isRateIndependentStaircase_seqPreisachRelayBool {L : ℕ} (α β : ℝ) :
    IsRateIndependentStaircase (fun u : GridSeq L ↦ seqPreisachRelayBool α β u) := by
  rw [isRateIndependentStaircase_iff]
  intro u v huv
  by_cases hβα : β < α
  · rw [seqPreisachRelayBool_eq_relayStack_staircaseStack hβα u,
      seqPreisachRelayBool_eq_relayStack_staircaseStack hβα v, huv]
  · have hαβ : α ≤ β := le_of_not_gt hβα
    have hfold_last : ∀ (l : List ℝ) (hl : l ≠ []),
        l.foldl (fun _ y ↦ decide (α ≤ y)) false = decide (α ≤ l.getLast hl) := by
      intro l hl
      cases l with
      | nil => exact False.elim (hl rfl)
      | cons x xs => exact foldl_decide_le α x xs false
    have hlast_eq : ∀ w : GridSeq L,
        seqPreisachRelayBool α β w = decide (α ≤ (w.toList.getLast w.ne_nil).toReal) := by
      intro w
      rw [seqPreisachRelayBool_def,
        foldl_congr_elem _ false (seqRelayStep α β) (fun _ y ↦ decide (α ≤ y))
          (fun b y ↦ seqRelayStep_of_le hαβ b y),
        hfold_last (w.toList.map GridPoint.toReal) (by simp [w.ne_nil]),
        List.getLast_map]
    have hlast_u_v : u.toList.getLast u.ne_nil = v.toList.getLast v.ne_nil := by
      rw [← staircaseStack_getLast_snd u, ← staircaseStack_getLast_snd v]
      simp [huv]
    rw [hlast_eq u, hlast_eq v, hlast_u_v]

/-- For every pair of real thresholds `α β : ℝ`, `seqPreisachRelay α β` is staircase
rate-independent. -/
theorem isRateIndependentStaircase_seqPreisachRelay {L : ℕ} (α β : ℝ) :
    IsRateIndependentStaircase (seqPreisachRelay (L := L) α β) := by
  rw [isRateIndependentStaircase_iff]
  intro u v huv
  rw [seqPreisachRelay_def, seqPreisachRelay_def,
    isRateIndependentStaircase_iff.mp
      (isRateIndependentStaircase_seqPreisachRelayBool α β) u v huv]

/-- Signed sequential relay `seqPreisachRelayPM α β` is staircase rate-independent. -/
theorem isRateIndependentStaircase_seqPreisachRelayPM {L : ℕ} (α β : ℝ) :
    IsRateIndependentStaircase (seqPreisachRelayPM (L := L) α β) := by
  rw [isRateIndependentStaircase_iff]
  intro u v huv
  rw [seqPreisachRelayPM_def, seqPreisachRelayPM_def,
    isRateIndependentStaircase_iff.mp
      (isRateIndependentStaircase_seqPreisachRelayBool α β) u v huv]

private lemma primrec_fin_table {L : ℕ} {β : Type*} [Primcodable β] (f : GridPoint L → β) :
    Primrec f := by
  have hnat : ∀ (n : ℕ) (g : ℕ → β) (d : β),
      Primrec (fun k : ℕ ↦ if k < n then g k else d) := by
    intro n g d
    induction n with
    | zero => simpa using Primrec.const d
    | succ n ih =>
      refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const n))
        (Primrec.const (g n)) ih).of_eq fun k ↦ ?_
      by_cases hkn : k = n
      · subst hkn; simp
      · by_cases hlt : k < n
        · have hlt1 : k < n + 1 := Nat.lt_succ_of_lt hlt
          simp [hkn, hlt, hlt1]
        · have hnlt : ¬ (k < n + 1) := by omega
          simp [hkn, hlt, hnlt]
  let g (k : ℕ) : β := if h : k < L + 1 then f ⟨⟨k, h⟩⟩ else f ⊥
  have hcomp := (hnat (L + 1) g (f ⊥)).comp (primrec_gridPoint_val L)
  refine hcomp.of_eq fun x ↦ ?_
  rcases x with ⟨⟨k, hk⟩⟩
  dsimp only [g]
  split_ifs
  rfl

/-- For rational thresholds `α β : ℚ`, `seqPreisachRelayBool (α : ℝ) (β : ℝ)` is primitive
recursive on `GridSeq L`. -/
lemma primrec_seqPreisachRelayBool (L : ℕ) (α β : ℚ) :
    Primrec (fun u : GridSeq L ↦ seqPreisachRelayBool (α : ℝ) (β : ℝ) u) := by
  let stepRat (b : Bool) (x : GridPoint L) : Bool :=
    if α ≤ x.toRat then true else if x.toRat ≤ β then false else b
  have hT : Primrec (fun x : GridPoint L ↦ stepRat true x) := primrec_fin_table _
  have hF : Primrec (fun x : GridPoint L ↦ stepRat false x) := primrec_fin_table _
  have hstep : Primrec₂ (fun (_ : GridSeq L) (p : Bool × GridPoint L) ↦ stepRat p.1 p.2) := by
    refine Primrec₂.mk ?_
    refine (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (hT.comp (Primrec.snd.comp Primrec.snd))
      (hF.comp (Primrec.snd.comp Primrec.snd))).of_eq fun p ↦ ?_
    cases p.2.1 <;> rfl
  have hlist : Primrec (fun u : GridSeq L ↦ u.toList) := by
    have hpair : Primrec (fun u : GridSeq L ↦ gridSeqEquivProd L u) :=
      (Primrec.encode_iff (f := gridSeqEquivProd L)).mp
        (Primrec.encode : Primrec (Encodable.encode : GridSeq L → ℕ))
    exact (Primrec.list_cons.comp (Primrec.fst.comp hpair) (Primrec.snd.comp hpair)).of_eq
      fun u ↦ by
        rcases u with ⟨_ | ⟨x, xs⟩, hne⟩
        · exact False.elim (hne rfl)
        · rfl
  refine (Primrec.list_foldl hlist (Primrec.const false) hstep).of_eq fun u ↦ ?_
  rw [seqPreisachRelayBool_def, List.foldl_map]
  refine foldl_congr_elem u.toList false (fun b x ↦ stepRat b x)
    (fun b x ↦ seqRelayStep (α : ℝ) (β : ℝ) b x.toReal) fun b x ↦ ?_
  dsimp only [stepRat]
  rw [seqRelayStep_def, ← GridPoint.coe_toRat]
  by_cases h1 : α ≤ x.toRat
  · have h1r : (α : ℝ) ≤ (x.toRat : ℝ) := Rat.cast_le.mpr h1
    simp only [h1, h1r, ↓reduceIte]
  · have h1r : ¬ ((α : ℝ) ≤ (x.toRat : ℝ)) := fun h ↦ h1 (Rat.cast_le.mp h)
    simp only [h1, h1r, ↓reduceIte]
    by_cases h2 : x.toRat ≤ β
    · have h2r : (x.toRat : ℝ) ≤ (β : ℝ) := Rat.cast_le.mpr h2
      simp only [h2, h2r, ↓reduceIte]
    · have h2r : ¬ ((x.toRat : ℝ) ≤ (β : ℝ)) := fun h ↦ h2 (Rat.cast_le.mp h)
      simp only [h2, h2r, ↓reduceIte]

/-- Rational sequential Preisach relay `seqPreisachRelayRat α β` belongs to the staircase
rational class $\mathcal{R}_{\mathbb{Q}}^{\mathrm{st}}$. -/
theorem seqPreisachRelayRat_isInClassRRatStaircase {L : ℕ} (α β : ℚ) :
    IsInClassRRatStaircase L (seqPreisachRelayRat α β) := by
  refine (isInClassRRatStaircase_iff L).mpr ⟨fun u v huv ↦ ?_, ?_⟩
  · rw [seqPreisachRelayRat_def, seqPreisachRelayRat_def,
      isRateIndependentStaircase_iff.mp
        (isRateIndependentStaircase_seqPreisachRelayBool (α : ℝ) (β : ℝ)) u v huv]
  · have hrat : Primrec (seqPreisachRelayRat α β) :=
      (Primrec.cond (primrec_seqPreisachRelayBool L α β)
        (Primrec.const (1 : ℚ)) (Primrec.const (0 : ℚ))).of_eq fun u ↦ by
        rw [seqPreisachRelayRat_def]
        cases seqPreisachRelayBool (α : ℝ) (β : ℝ) u <;> rfl
    exact hrat.to_comp

/-- For rational thresholds `α β : ℚ`, the real sequential Preisach relay
`seqPreisachRelay (α : ℝ) (β : ℝ)` belongs to $\mathcal{R}^{\mathrm{st}}$. -/
theorem seqPreisachRelay_rat_isInClassRStaircase {L : ℕ} (α β : ℚ) :
    IsInClassRStaircase L (seqPreisachRelay (α : ℝ) (β : ℝ)) := by
  have h := (seqPreisachRelayRat_isInClassRRatStaircase (L := L) α β).toReal
  have heq :
      (fun u : GridSeq L ↦ (seqPreisachRelayRat α β u : ℝ)) =
        seqPreisachRelay (α : ℝ) (β : ℝ) :=
    funext (coe_seqPreisachRelayRat α β)
  rwa [heq] at h

/-- The diagonal `{p : ℝ × ℝ | p.1 = p.2}` has zero 2D Lebesgue measure. -/
lemma volume_diag_eq_zero : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hpre : ∀ x : ℝ, (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {x} := fun x ↦ by
    ext y
    simp [eq_comm]
  simp_rw [hpre, measure_singleton]
  simp

/-- Proposition (`\label{prop:suff}`, staircase wiping property for the 2D Preisach integral):
for any weight $\mu : \mathbb{R}^2 \to \mathbb{R}$, the genuine 2D Bochner Preisach integral
$\mathcal{P}_\mu[u](n) = \iint_{\mathcal{T}} \hat{\gamma}_{\alpha,\beta}[u](n)\,\mu(\alpha,\beta)
\,d\alpha\,d\beta$ depends on $u \in \mathcal{G}_L^+$ only through `staircaseStack u`. -/
theorem isRateIndependentStaircase_preisachIntegral {L : ℕ} (μ : ℝ × ℝ → ℝ) :
    IsRateIndependentStaircase (preisachIntegral (L := L) μ) := by
  rw [isRateIndependentStaircase_iff]
  intro u v huv
  rw [preisachIntegral_def, preisachIntegral_def]
  refine setIntegral_congr_ae measurableSet_unitPreisachTriangle ?_
  exact Filter.Eventually.of_forall fun p _ ↦ by
    rw [isRateIndependentStaircase_iff.mp
      (isRateIndependentStaircase_seqPreisachRelay p.1 p.2) u v huv]

end StaircaseWiping

/-! ### Counterexamples Showing Strict Definition 3 (`extremumStack`) Fails Preisach Wiping -/

section Def3Refutation

/-- Ascending test sequence `u = [0, 1/2]` at grid resolution `L = 2` (`L ≥ 2`), producing
`extremumStack u = []`. -/
def def3WipingSeqHalf : GridSeq 2 :=
  ⟨[⟨⟨0, by omega⟩⟩, ⟨⟨1, by omega⟩⟩], by simp⟩

/-- Ascending test sequence `v = [0, 1]` at grid resolution `L = 2`, also producing
`extremumStack v = []`. -/
def def3WipingSeqOne : GridSeq 2 :=
  ⟨[⟨⟨0, by omega⟩⟩, ⟨⟨2, by omega⟩⟩], by simp⟩

private lemma def3WipingSeqHalf_extremumStack : extremumStack def3WipingSeqHalf = [] := by
  rw [extremumStack_def, runStack_def, def3WipingSeqHalf, GridSeq.head_def, GridSeq.tail_def]
  simp [stackStep_def, finalizeStack_def]

private lemma def3WipingSeqOne_extremumStack : extremumStack def3WipingSeqOne = [] := by
  rw [extremumStack_def, runStack_def, def3WipingSeqOne, GridSeq.head_def, GridSeq.tail_def]
  simp [stackStep_def, finalizeStack_def]

private lemma relay_half_eq {α β : ℝ} (hβ0 : 0 ≤ β) :
    seqPreisachRelay α β def3WipingSeqHalf = if α ≤ (1 / 2 : ℝ) then 1 else 0 := by
  have h0 : (⟨⟨0, by omega⟩⟩ : GridPoint 2).toReal = 0 := by
    rw [GridPoint.toReal_def]; norm_num
  have h1 : (⟨⟨1, by omega⟩⟩ : GridPoint 2).toReal = 1 / 2 := by
    rw [GridPoint.toReal_def]; norm_num
  rw [seqPreisachRelay_def, seqPreisachRelayBool_def, def3WipingSeqHalf]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, h0, h1]
  rw [seqRelayStep_def, seqRelayStep_def]
  have hstep0 :
      (if α ≤ (0 : ℝ) then true else if (0 : ℝ) ≤ β then false else false) =
        decide (α ≤ (0 : ℝ)) := by
    split_ifs <;> simp_all
  rw [hstep0]
  by_cases hαhalf : α ≤ (1 / 2 : ℝ)
  · have hstep1 :
        (if α ≤ (1 / 2 : ℝ) then true else if (1 / 2 : ℝ) ≤ β then false else
          decide (α ≤ (0 : ℝ))) = true := by
      split_ifs
      · rfl
    rw [hstep1]
    simp only [hαhalf, ↓reduceIte]
  · have hna0 : decide (α ≤ (0 : ℝ)) = false :=
      decide_eq_false fun h ↦ hαhalf (h.trans (by norm_num))
    have hstep1 :
        (if α ≤ (1 / 2 : ℝ) then true else if (1 / 2 : ℝ) ≤ β then false else
          decide (α ≤ (0 : ℝ))) = false := by
      rw [hna0]
      split_ifs <;> rfl
    rw [hstep1]
    simp only [hαhalf, Bool.false_eq_true, ↓reduceIte]

private lemma relay_one_eq_one {α β : ℝ} (hα1 : α ≤ 1) :
    seqPreisachRelay α β def3WipingSeqOne = 1 := by
  have h0 : (⟨⟨0, by omega⟩⟩ : GridPoint 2).toReal = 0 := by
    rw [GridPoint.toReal_def]; norm_num
  have h2 : (⟨⟨2, by omega⟩⟩ : GridPoint 2).toReal = 1 := by
    rw [GridPoint.toReal_def]; norm_num
  rw [seqPreisachRelay_def, seqPreisachRelayBool_def, def3WipingSeqOne]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, h0, h2]
  rw [seqRelayStep_def, seqRelayStep_def]
  simp [hα1]

/-- **Refutation of Definition 3 wiping on sequential Preisach relays**: on `L = 2`,
`extremumStack [0, 1/2] = [] = extremumStack [0, 1]`, yet the elementary Preisach relay
$\hat{\gamma}_{3/4, 1/4}$ evaluates to `0` on `[0, 1/2]` and `1` on `[0, 1]`; hence
`seqPreisachRelay (3/4) (1/4)` is NOT rate-independent in the sense of Definition 3
(`\label{def:ri}` / `\label{def:stack}`). -/
theorem not_isRateIndependent_seqPreisachRelay :
    extremumStack def3WipingSeqHalf = extremumStack def3WipingSeqOne ∧
      seqPreisachRelay (3 / 4 : ℝ) (1 / 4 : ℝ) def3WipingSeqHalf = 0 ∧
      seqPreisachRelay (3 / 4 : ℝ) (1 / 4 : ℝ) def3WipingSeqOne = 1 ∧
      ¬ IsRateIndependent (seqPreisachRelay (L := 2) (3 / 4 : ℝ) (1 / 4 : ℝ)) := by
  have hstack : extremumStack def3WipingSeqHalf = extremumStack def3WipingSeqOne := by
    rw [def3WipingSeqHalf_extremumStack, def3WipingSeqOne_extremumStack]
  have hr1 : seqPreisachRelay (3 / 4 : ℝ) (1 / 4 : ℝ) def3WipingSeqHalf = 0 := by
    rw [relay_half_eq (by norm_num)]
    norm_num
  have hr2 : seqPreisachRelay (3 / 4 : ℝ) (1 / 4 : ℝ) def3WipingSeqOne = 1 :=
    relay_one_eq_one (by norm_num)
  refine ⟨hstack, hr1, hr2, fun hri ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := by
    calc
      (0 : ℝ) = seqPreisachRelay (3 / 4 : ℝ) (1 / 4 : ℝ) def3WipingSeqHalf := hr1.symm
      _ = seqPreisachRelay (3 / 4 : ℝ) (1 / 4 : ℝ) def3WipingSeqOne :=
        isRateIndependent_iff.mp hri def3WipingSeqHalf def3WipingSeqOne hstack
      _ = 1 := hr2
  norm_num at h01

/-- **Refutation of Definition 3 wiping on the 2D Preisach integral**: for unit density `μ = 1`
on `unitPreisachTriangle`, `extremumStack [0, 1/2] = [] = extremumStack [0, 1]`, yet
`preisachIntegral (fun _ ↦ 1) [0, 1/2] < preisachIntegral (fun _ ↦ 1) [0, 1]`, proving that
the genuine 2D Preisach integral operator is NOT `IsRateIndependent` under strict Definition 3
(`extremumStack`), whereas it IS `IsRateIndependentStaircase` under `staircaseStack`. -/
theorem not_isRateIndependent_preisachIntegral :
    extremumStack def3WipingSeqHalf = extremumStack def3WipingSeqOne ∧
      preisachIntegral (L := 2) (fun _ ↦ 1) def3WipingSeqHalf <
        preisachIntegral (L := 2) (fun _ ↦ 1) def3WipingSeqOne ∧
      ¬ IsRateIndependent (preisachIntegral (L := 2) (fun _ ↦ 1)) := by
  have hstack : extremumStack def3WipingSeqHalf = extremumStack def3WipingSeqOne := by
    rw [def3WipingSeqHalf_extremumStack, def3WipingSeqOne_extremumStack]
  let T := unitPreisachTriangle
  let S : Set (ℝ × ℝ) := Set.Icc (3 / 4 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (1 / 4 : ℝ)
  have hT_sub : T ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    rcases hp with ⟨hp2, hp21, hp1⟩
    exact ⟨⟨hp2.trans hp21, hp1⟩, ⟨hp2, hp21.trans hp1⟩⟩
  have hbox_lt : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hT_fin : volume T < ⊤ := (measure_mono hT_sub).trans_lt hbox_lt
  have hS_sub : S ⊆ T := by
    intro p hp
    rcases hp with ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩
    exact ⟨hp2a, hp2b.trans (by linarith), hp1b⟩
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ if p.1 ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const)
      measurable_const measurable_const
  have hf_bdd : ∀ p ∈ T, ‖if p.1 ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0‖ ≤ (1 : ℝ) := by
    intro p _
    split_ifs <;> norm_num
  have hf_int : IntegrableOn (fun p : ℝ × ℝ ↦ if p.1 ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) T :=
    IntegrableOn.of_bound hT_fin hf_meas.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_unitPreisachTriangle hf_bdd)
  have h1_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) T :=
    integrableOn_const hT_fin.ne
  have hdiff_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ (1 : ℝ) - if p.1 ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) T :=
    h1_int.sub hf_int
  have hu_eq : preisachIntegral (fun _ ↦ 1) def3WipingSeqHalf =
      ∫ p in T, (if p.1 ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) := by
    rw [preisachIntegral_def]
    refine setIntegral_congr_ae measurableSet_unitPreisachTriangle ?_
    exact Filter.Eventually.of_forall fun p hp ↦ by
      rw [mul_one, relay_half_eq hp.1]
  have hv_eq : preisachIntegral (fun _ ↦ 1) def3WipingSeqOne = ∫ _ in T, (1 : ℝ) := by
    rw [preisachIntegral_def]
    refine setIntegral_congr_ae measurableSet_unitPreisachTriangle ?_
    exact Filter.Eventually.of_forall fun p hp ↦ by
      rw [mul_one, relay_one_eq_one hp.2.2]
  have hdiff_nonneg :
      (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict T]
        fun p : ℝ × ℝ ↦ (1 : ℝ) - if p.1 ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0 :=
    Filter.Eventually.of_forall fun p ↦ by
      dsimp only
      split_ifs <;> norm_num
  have hmono := setIntegral_mono_set hdiff_int hdiff_nonneg
    (Filter.Eventually.of_forall fun _ hp ↦ hS_sub hp)
  have hS_eval :
      ∫ p in S, ((1 : ℝ) - if p.1 ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) = (1 / 16 : ℝ) := by
    have hcongr :
        ∫ p in S, ((1 : ℝ) - if p.1 ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) = ∫ _ in S, (1 : ℝ) := by
      refine setIntegral_congr_ae hS_meas (Filter.Eventually.of_forall fun p hp ↦ ?_)
      have hgt : ¬ (p.1 ≤ (1 / 2 : ℝ)) := by
        have hp1 : (3 / 4 : ℝ) ≤ p.1 := hp.1.1
        linarith
      simp only [hgt, ↓reduceIte, sub_zero]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hlt : preisachIntegral (fun _ ↦ 1) def3WipingSeqHalf <
      preisachIntegral (fun _ ↦ 1) def3WipingSeqOne := by
    rw [hu_eq, hv_eq, ← sub_pos, ← integral_sub h1_int hf_int]
    have hpos : (0 : ℝ) < 1 / 16 := by norm_num
    exact hpos.trans_le (hS_eval ▸ hmono)
  refine ⟨hstack, hlt, fun hri ↦ ?_⟩
  have heq := isRateIndependent_iff.mp hri def3WipingSeqHalf def3WipingSeqOne hstack
  linarith

end Def3Refutation

end Papers.arxiv_2605_18885

end
