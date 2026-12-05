module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Namachivayam, "Topological
   Semantics for Common Inductive Knowledge", arXiv:2602.06927 (v3),
   https://arxiv.org/abs/2602.06927v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06927.InfoBasis
public import Mathlib.Data.ENat.Lattice

/-!
# Starting Points, Reasons to Limit Decide, and Local Epistemic Criteria (`arXiv:2602.06927v3`)

This module formalizes the second half of Section 3 (`example.tex:310–422`) from Siddharth
Namachivayam, *Topological Semantics for Common Inductive Knowledge* (`arXiv:2602.06927v3`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_06927.HasStartingPoint`, `Papers.arxiv_2602_06927.StartsFrom`,
  `Papers.arxiv_2602_06927.HasAtMostSwitchesFrom`,
  `Papers.arxiv_2602_06927.CanLimitDecideFrom`, `Papers.arxiv_2602_06927.CanLimitDecide`:
  decision methods starting from `Set.univ` (`example.tex:310–320`).
- `Papers.arxiv_2602_06927.minSwitches`,
  `Papers.arxiv_2602_06927.HasReasonToLimitDecideFrom`,
  `Papers.arxiv_2602_06927.hasReasonToLimitDecideFrom_yes_iff`,
  `Papers.arxiv_2602_06927.hasReasonToLimitDecideFrom_no_iff_compl`,
  `Papers.arxiv_2602_06927.hasReasonToLimitDecideFrom_no_iff`: minimum switch complexity
  $n_{i,W}$, Theorem 3.1, Lemma 3.2, and Corollary 3.1 (`example.tex:321–363`).
- `Papers.arxiv_2602_06927.GivesReasonYes`, `Papers.arxiv_2602_06927.GivesReasonNo`:
  relativized reason predicates $\mathrm{Yes}_i(W \mid E)$ and $\mathrm{No}_i(W \mid E)$
  (`example.tex:366–376`) and their low-tolerance characterizations.
- `Papers.arxiv_2602_06927.infoBasis_isDiffOpen_iUnion_of_eq_inter`,
  `Papers.arxiv_2602_06927.isDiffOpen_succ_inter_mem_isDiffClosed`,
  `Papers.arxiv_2602_06927.isDiffOpen_succ_iff_forall_givesReasonYes`,
  `Papers.arxiv_2602_06927.isDiffClosed_succ_iff_forall_givesReasonNo`: Lemma 3.3, Lemma 3.4,
  Theorem 3.2, and Corollary 3.2 (`example.tex:378–421`), plus Sierpinski-space witnesses.
-/

public section

namespace Papers.arxiv_2602_06927

open Set TopologicalSpace PaperLib

/-! ### Starting points and switch bounds (`example.tex:310–320`) -/

section StartingPoint

variable {Ω : Type*}

/-- An information basis $\mathcal{E}$ **has a starting point** if $\Omega \in \mathcal{E}$
(`example.tex:310`). -/
def HasStartingPoint (ℰ : InfoBasis Ω) : Prop := Set.univ ∈ ℰ.sets

/-- Definitional equality for `HasStartingPoint`. -/
theorem hasStartingPoint_def (ℰ : InfoBasis Ω) :
    HasStartingPoint ℰ = (Set.univ ∈ ℰ.sets) := by rfl

/-- Characterization of `HasStartingPoint`. -/
@[grind =] theorem hasStartingPoint_iff (ℰ : InfoBasis Ω) :
    HasStartingPoint ℰ ↔ Set.univ ∈ ℰ.sets := by rfl

/-- Every relativized basis $\mathcal{E} \mid E$ ($E \in \mathcal{E}$) has a starting point. -/
@[simp] theorem hasStartingPoint_restrict (ℰ : InfoBasis Ω) {E : Set Ω} (hE : E ∈ ℰ.sets) :
    HasStartingPoint (ℰ.restrict hE) := ℰ.restrict_hasStartingPoint hE

/-- A decision method $m$ **starts from `start`** when $m(\Omega) = \mathrm{start}$
(`example.tex:315`). -/
def StartsFrom (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (m : DecisionMethod ℰ)
    (start : DecisionAnswer) : Prop := m ⟨Set.univ, h0⟩ = start

/-- Definitional equality for `StartsFrom`. -/
theorem startsFrom_def (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (m : DecisionMethod ℰ)
    (start : DecisionAnswer) :
    StartsFrom ℰ h0 m start = (m ⟨Set.univ, (hasStartingPoint_iff ℰ).mp h0⟩ = start) := by rfl

/-- Characterization of `StartsFrom`. -/
@[grind =] theorem startsFrom_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (m : DecisionMethod ℰ) (start : DecisionAnswer) :
    StartsFrom ℰ h0 m start ↔ m ⟨Set.univ, (hasStartingPoint_iff ℰ).mp h0⟩ = start := by rfl

/-- If $m$ starts from `start`, it outputs `start` on any evidence set equal to `Set.univ`. -/
theorem StartsFrom.eq {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ} {m : DecisionMethod ℰ}
    {start : DecisionAnswer} (hm : StartsFrom ℰ h0 m start) (E₀ : ↥ℰ.sets)
    (hE₀ : E₀.1 = Set.univ) : m E₀ = start := by
  have heq : E₀ = ⟨Set.univ, (hasStartingPoint_iff ℰ).mp h0⟩ := Subtype.ext hE₀
  simpa [heq, startsFrom_iff] using hm

/-- Flipping all outputs flips the starting output. -/
theorem startsFrom_flip_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (m : DecisionMethod ℰ)
    (start : DecisionAnswer) :
    StartsFrom ℰ h0 (fun E ↦ (m E).flip) start.flip ↔ StartsFrom ℰ h0 m start := by
  simp only [startsFrom_iff]; exact DecisionAnswer.flip_injective.eq_iff

/-- A method $m$ **has at most $n$ switches starting from `start`** if it starts from `start`
and has at most $n$ switches after `start` (`example.tex:316`). -/
def HasAtMostSwitchesFrom (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (m : DecisionMethod ℰ)
    (start : DecisionAnswer) (n : ℕ) : Prop :=
  StartsFrom ℰ h0 m start ∧ HasAtMostSwitchesAfter m start n

/-- Definitional equality for `HasAtMostSwitchesFrom`. -/
theorem hasAtMostSwitchesFrom_def (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (m : DecisionMethod ℰ) (start : DecisionAnswer) (n : ℕ) :
    HasAtMostSwitchesFrom ℰ h0 m start n =
      (StartsFrom ℰ h0 m start ∧ HasAtMostSwitchesAfter m start n) := by rfl

/-- Characterization of `HasAtMostSwitchesFrom`. -/
@[grind =] theorem hasAtMostSwitchesFrom_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (m : DecisionMethod ℰ) (start : DecisionAnswer) (n : ℕ) :
    HasAtMostSwitchesFrom ℰ h0 m start n ↔
      StartsFrom ℰ h0 m start ∧ HasAtMostSwitchesAfter m start n := by rfl

/-- A method with at most $n$ switches starting from `start` has bounded switches. -/
theorem HasAtMostSwitchesFrom.hasBoundedSwitches {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {m : DecisionMethod ℰ} {start : DecisionAnswer} {n : ℕ}
    (h : HasAtMostSwitchesFrom ℰ h0 m start n) : HasBoundedSwitches m := h.2.hasBoundedSwitches

/-- Flipping outputs preserves `HasAtMostSwitchesFrom` with the flipped starting answer. -/
theorem HasAtMostSwitchesFrom.flip {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {m : DecisionMethod ℰ} {start : DecisionAnswer} {n : ℕ}
    (h : HasAtMostSwitchesFrom ℰ h0 m start n) :
    HasAtMostSwitchesFrom ℰ h0 (fun E ↦ (m E).flip) start.flip n :=
  ⟨(startsFrom_flip_iff ℰ h0 m start).mpr h.1, h.2.flip⟩

/-- Monotonicity of `HasAtMostSwitchesFrom` in the switch bound. -/
theorem HasAtMostSwitchesFrom.mono {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {m : DecisionMethod ℰ} {start : DecisionAnswer} {k n : ℕ} (hkn : k ≤ n)
    (h : HasAtMostSwitchesFrom ℰ h0 m start k) : HasAtMostSwitchesFrom ℰ h0 m start n :=
  ⟨h.1, h.2.mono hkn⟩

/-- A decision method with $0$ switches starting from `start` is constantly `start`. -/
theorem HasAtMostSwitchesFrom.eq_of_zero {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {m : DecisionMethod ℰ} {start : DecisionAnswer}
    (h : HasAtMostSwitchesFrom ℰ h0 m start 0) (E : ↥ℰ.sets) : m E = start :=
  eq_of_hasAtMostSwitchesAfter_zero_univ h.2 (E₀ := ⟨Set.univ, (hasStartingPoint_iff ℰ).mp h0⟩)
    rfl h.1 E

/-- Agent $i$ **can limit decide $W$ in $n$ switches starting from `start`** if some method
$m$ has at most $n$ switches starting from `start` and $\sigma_m^{-1}(\mathrm{Yes}) = W$
(`example.tex:318`). -/
def CanLimitDecideFrom (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (start : DecisionAnswer)
    (n : ℕ) (W : Set Ω) : Prop :=
  ∃ m : DecisionMethod ℰ,
    HasAtMostSwitchesFrom ℰ h0 m start n ∧ {w : Ω | limitOutput m w = .yes} = W

/-- Definitional equality for `CanLimitDecideFrom`. -/
theorem canLimitDecideFrom_def (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (start : DecisionAnswer) (n : ℕ) (W : Set Ω) :
    CanLimitDecideFrom ℰ h0 start n W =
      (∃ m : DecisionMethod ℰ,
        HasAtMostSwitchesFrom ℰ h0 m start n ∧ {w : Ω | limitOutput m w = .yes} = W) := by rfl

/-- Characterization of `CanLimitDecideFrom`. -/
@[grind =] theorem canLimitDecideFrom_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (start : DecisionAnswer) (n : ℕ) (W : Set Ω) :
    CanLimitDecideFrom ℰ h0 start n W ↔
      ∃ m : DecisionMethod ℰ,
        HasAtMostSwitchesFrom ℰ h0 m start n ∧ {w : Ω | limitOutput m w = .yes} = W := by rfl

/-- Limit deciding starting from `start` implies limit deciding after `start`. -/
theorem CanLimitDecideFrom.canLimitDecideAfter {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {start : DecisionAnswer} {n : ℕ} {W : Set Ω} (h : CanLimitDecideFrom ℰ h0 start n W) :
    CanLimitDecideAfter ℰ start n W :=
  let ⟨m, hm, hW⟩ := h; (canLimitDecideAfter_iff ℰ start n W).mpr ⟨m, hm.2, hW⟩

/-- Monotonicity of `CanLimitDecideFrom` in the switch bound. -/
theorem CanLimitDecideFrom.mono {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {start : DecisionAnswer} {k n : ℕ} (hkn : k ≤ n) {W : Set Ω}
    (h : CanLimitDecideFrom ℰ h0 start k W) : CanLimitDecideFrom ℰ h0 start n W :=
  let ⟨m, hm, hW⟩ := h; ⟨m, hm.mono hkn, hW⟩

/-- Limit deciding $W$ starting from `No` equals limit deciding $W^c$ starting from `Yes`. -/
theorem canLimitDecideFrom_no_iff_compl (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (n : ℕ)
    (W : Set Ω) :
    CanLimitDecideFrom ℰ h0 .no n W ↔ CanLimitDecideFrom ℰ h0 .yes n Wᶜ := by
  constructor <;> rintro ⟨m, hm, hW⟩ <;> refine ⟨fun E ↦ (m E).flip, by simpa using hm.flip, ?_⟩
  · rw [hm.hasBoundedSwitches.preimage_yes_flip, hW]
  · rw [hm.hasBoundedSwitches.preimage_yes_flip, hW, compl_compl]

/-- A set can be limit decided in $0$ switches starting from `Yes` iff it equals `Set.univ`
(`example.tex:310`). -/
@[simp, grind =] theorem canLimitDecideFrom_zero_yes_iff (ℰ : InfoBasis Ω)
    (h0 : HasStartingPoint ℰ) (W : Set Ω) :
    CanLimitDecideFrom ℰ h0 .yes 0 W ↔ W = Set.univ := by
  constructor
  · rintro ⟨m, hm, rfl⟩; ext w
    simp only [mem_ofPred_eq, mem_univ, iff_true, limitOutput_eq_yes_iff]
    obtain ⟨E, hE, hwE⟩ := ℰ.cover w
    exact (stabilizesTo_iff m .yes w).mpr ⟨⟨E, hE⟩, hwE, fun E' _ _ ↦ hm.eq_of_zero E'⟩
  · rintro rfl; refine ⟨fun _ ↦ .yes, ⟨rfl, ?_⟩, ?_⟩
    · rw [hasAtMostSwitchesAfter_iff_not_succ]; rintro ⟨seq, hseq⟩
      have h1 := ((isSwitchingSeq_iff _ .yes 1 seq).mp hseq).2 1; simp at h1
    · ext w; simp only [mem_ofPred_eq, mem_univ, iff_true, limitOutput_eq_yes_iff]
      obtain ⟨E, hE, hwE⟩ := ℰ.cover w
      exact (stabilizesTo_iff _ .yes w).mpr ⟨⟨E, hE⟩, hwE, fun _ _ _ ↦ rfl⟩

/-- A set can be limit decided in $0$ switches starting from `No` iff it is empty
(`example.tex:310`). -/
@[simp, grind =] theorem canLimitDecideFrom_zero_no_iff (ℰ : InfoBasis Ω)
    (h0 : HasStartingPoint ℰ) (W : Set Ω) :
    CanLimitDecideFrom ℰ h0 .no 0 W ↔ W = ∅ := by
  rw [canLimitDecideFrom_no_iff_compl, canLimitDecideFrom_zero_yes_iff]
  exact ⟨fun h ↦ by simpa [h] using (compl_compl W).symm, by rintro rfl; exact compl_empty⟩

/-- Every set limit decidable in $n$ switches starting from `Yes` is $n$-closed. -/
theorem isDiffClosed_of_canLimitDecideFrom_yes {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {n : ℕ} {W : Set Ω} (h : CanLimitDecideFrom ℰ h0 .yes n W) :
    @Topology.IsDiffClosed Ω ℰ.topology n W := by
  rcases h with ⟨m, hm, rfl⟩
  exact isDiffClosed_of_hasAtMostSwitchesAfter_head_univ hm.2
    (E₀ := ⟨Set.univ, (hasStartingPoint_iff ℰ).mp h0⟩) rfl hm.1

/-- Every set limit decidable in $n$ switches starting from `No` is $n$-open. -/
theorem isDiffOpen_of_canLimitDecideFrom_no {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {n : ℕ} {W : Set Ω} (h : CanLimitDecideFrom ℰ h0 .no n W) :
    @Topology.IsDiffOpen Ω ℰ.topology n W := by
  let _ := ℰ.topology; rw [← Topology.isDiffClosed_compl_iff]
  exact isDiffClosed_of_canLimitDecideFrom_yes ((canLimitDecideFrom_no_iff_compl ℰ h0 n W).mp h)

/-- If $W$ is $k$-closed and either $k = 0$ or $W$ is not $(k - 1)$-open, then $W$ can be limit
decided in $k$ switches starting from `Yes` (`example.tex:333–337`). -/
theorem canLimitDecideFrom_yes_of_isDiffClosed_not_isDiffOpen {ℰ : InfoBasis Ω}
    (h0 : HasStartingPoint ℰ) {k : ℕ} {W : Set Ω}
    (hclosed : @Topology.IsDiffClosed Ω ℰ.topology k W)
    (hnot : k = 0 ∨ ¬ @Topology.IsDiffOpen Ω ℰ.topology (k - 1) W) :
    CanLimitDecideFrom ℰ h0 .yes k W := by
  let _ := ℰ.topology
  cases k with
  | zero =>
    exact (canLimitDecideFrom_zero_yes_iff ℰ h0 W).mpr (Topology.isDiffClosed_zero_iff.mp hclosed)
  | succ m =>
    have hnot_open : ¬ Topology.IsDiffOpen m W := by
      simpa using hnot.resolve_left (Nat.succ_ne_zero m)
    obtain ⟨m_d, hm_after, hW⟩ := (canLimitDecideAfter_iff ℰ .no m W).mp
      ((canLimitDecideAfter_no_iff_isDiffClosed ℰ m W).mpr hclosed)
    have hstart : StartsFrom ℰ h0 m_d .yes := by
      rw [startsFrom_iff]; by_contra hne
      have hno : m_d ⟨Set.univ, (hasStartingPoint_iff ℰ).mp h0⟩ = .no := by
        simpa using DecisionAnswer.ne_iff_eq_flip.mp hne
      exact hnot_open (isDiffOpen_of_canLimitDecideFrom_no ⟨m_d, ⟨hno, hm_after⟩, hW⟩)
    exact ⟨m_d, ⟨hstart,
      HasAtMostSwitchesAfter.succ_flip (start := .yes) (by simpa using hm_after)⟩, hW⟩

/-- If $W$ is $k$-open and either $k = 0$ or $W$ is not $(k - 1)$-closed, then $W$ can be limit
decided in $k$ switches starting from `No`. -/
theorem canLimitDecideFrom_no_of_isDiffOpen_not_isDiffClosed {ℰ : InfoBasis Ω}
    (h0 : HasStartingPoint ℰ) {k : ℕ} {W : Set Ω}
    (hopen : @Topology.IsDiffOpen Ω ℰ.topology k W)
    (hnot : k = 0 ∨ ¬ @Topology.IsDiffClosed Ω ℰ.topology (k - 1) W) :
    CanLimitDecideFrom ℰ h0 .no k W := by
  let _ := ℰ.topology; rw [canLimitDecideFrom_no_iff_compl]
  exact canLimitDecideFrom_yes_of_isDiffClosed_not_isDiffOpen h0
    (by simpa only [Topology.isDiffClosed_compl_iff] using hopen)
    (by simpa only [Topology.isDiffOpen_compl_iff] using hnot)

/-- Agent $i$ **can limit decide $W$ in $n$ switches** if it can limit decide $W$ in $n$
switches starting from `Yes` or starting from `No` (`example.tex:319`). -/
def CanLimitDecide (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (n : ℕ) (W : Set Ω) : Prop :=
  CanLimitDecideFrom ℰ h0 .yes n W ∨ CanLimitDecideFrom ℰ h0 .no n W

/-- Definitional equality for `CanLimitDecide`. -/
theorem canLimitDecide_def (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (n : ℕ) (W : Set Ω) :
    CanLimitDecide ℰ h0 n W =
      (CanLimitDecideFrom ℰ h0 .yes n W ∨ CanLimitDecideFrom ℰ h0 .no n W) := by rfl

/-- Characterization of `CanLimitDecide`. -/
@[grind =] theorem canLimitDecide_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (n : ℕ)
    (W : Set Ω) : CanLimitDecide ℰ h0 n W ↔
      CanLimitDecideFrom ℰ h0 .yes n W ∨ CanLimitDecideFrom ℰ h0 .no n W := by rfl

/-- Monotonicity of `CanLimitDecide` in the switch bound. -/
theorem CanLimitDecide.mono {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ} {k n : ℕ}
    (hkn : k ≤ n) {W : Set Ω} (h : CanLimitDecide ℰ h0 k W) : CanLimitDecide ℰ h0 n W :=
  h.imp (CanLimitDecideFrom.mono hkn) (CanLimitDecideFrom.mono hkn)

/-- Limit decidability in $n$ switches is preserved under complementation. -/
theorem canLimitDecide_compl_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (n : ℕ)
    (W : Set Ω) : CanLimitDecide ℰ h0 n Wᶜ ↔ CanLimitDecide ℰ h0 n W := by
  simp only [canLimitDecide_iff]
  rw [← canLimitDecideFrom_no_iff_compl ℰ h0 n W,
    canLimitDecideFrom_no_iff_compl ℰ h0 n Wᶜ, compl_compl, or_comm]

end StartingPoint

/-! ### Minimum switches, Theorem 3.1, Lemma 3.2, and Corollary 3.1 (`example.tex:321–363`) -/

section Theorem31

variable {Ω : Type*}

/-- The minimum number of switches $n_{i,W} \in \mathbb{N}_\infty$ needed to limit decide $W$
(`example.tex:321`). -/
noncomputable def minSwitches (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (W : Set Ω) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : CanLimitDecide ℰ h0 k W), (k : ℕ∞)

/-- Definitional equality for `minSwitches`. -/
theorem minSwitches_def (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (W : Set Ω) :
    minSwitches ℰ h0 W = ⨅ (k : ℕ) (_ : CanLimitDecide ℰ h0 k W), (k : ℕ∞) := by rfl

/-- Any valid switch bound $k$ bounds `minSwitches` from above. -/
theorem minSwitches_le_of_canLimitDecide {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {k : ℕ} {W : Set Ω} (hk : CanLimitDecide ℰ h0 k W) : minSwitches ℰ h0 W ≤ (k : ℕ∞) :=
  iInf₂_le k hk

/-- No set can be limit decided strictly below `minSwitches`. -/
theorem lt_minSwitches_not_canLimitDecide {ℰ : InfoBasis Ω} {h0 : HasStartingPoint ℰ}
    {k : ℕ} {W : Set Ω} (hk : (k : ℕ∞) < minSwitches ℰ h0 W) : ¬ CanLimitDecide ℰ h0 k W :=
  fun hdec ↦ not_le_of_gt hk (minSwitches_le_of_canLimitDecide hdec)

/-- Exact characterization of `minSwitches ℰ h0 W = (k : ℕ∞)`. -/
theorem minSwitches_eq_natCast_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (k : ℕ)
    (W : Set Ω) : minSwitches ℰ h0 W = (k : ℕ∞) ↔
      CanLimitDecide ℰ h0 k W ∧ ∀ m < k, ¬ CanLimitDecide ℰ h0 m W := by
  classical
  constructor
  · intro heq
    have hex : ∃ m : ℕ, CanLimitDecide ℰ h0 m W := by
      by_contra hno; push Not at hno
      have htop : minSwitches ℰ h0 W = ⊤ := by simp [minSwitches, hno]
      exact ENat.natCast_ne_top k (heq ▸ htop)
    let m₀ := Nat.find hex
    have hm₀ : CanLimitDecide ℰ h0 m₀ W := Nat.find_spec hex
    have hle : minSwitches ℰ h0 W ≤ (m₀ : ℕ∞) := minSwitches_le_of_canLimitDecide hm₀
    have hge : (m₀ : ℕ∞) ≤ minSwitches ℰ h0 W :=
      le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (Nat.find_min' hex hm)
    have hm₀_eq : m₀ = k :=
      ENat.natCast_inj.mp (le_antisymm (hge.trans heq.le) (heq.ge.trans hle))
    subst hm₀_eq; exact ⟨hm₀, fun m hm ↦ Nat.find_min hex hm⟩
  · rintro ⟨hk, hmin⟩
    refine le_antisymm (minSwitches_le_of_canLimitDecide hk) (le_iInf₂ fun m hm ↦ ?_)
    exact Nat.cast_le.mpr (Nat.le_of_not_lt fun hlt ↦ hmin m hlt hm)

/-- If `minSwitches ℰ h0 W = (k : ℕ∞)`, then $W$ can be limit decided in $k$ switches. -/
theorem exists_canLimitDecide_of_minSwitches_eq_coe {ℰ : InfoBasis Ω}
    {h0 : HasStartingPoint ℰ} {k : ℕ} {W : Set Ω}
    (heq : minSwitches ℰ h0 W = (k : ℕ∞)) : CanLimitDecide ℰ h0 k W :=
  ((minSwitches_eq_natCast_iff ℰ h0 k W).mp heq).1

/-- `minSwitches ℰ h0 W = ⊤` iff $W$ cannot be limit decided in any finite number of switches. -/
theorem minSwitches_eq_top_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ) (W : Set Ω) :
    minSwitches ℰ h0 W = ⊤ ↔ ∀ k : ℕ, ¬ CanLimitDecide ℰ h0 k W := by
  constructor
  · intro htop k hk
    exact ENat.natCast_ne_top k (top_unique (htop ▸ minSwitches_le_of_canLimitDecide hk))
  · intro hno; simp [minSwitches, hno]

/-- Minimum switch complexity is invariant under complementation. -/
@[simp, grind =] theorem minSwitches_compl (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (W : Set Ω) : minSwitches ℰ h0 Wᶜ = minSwitches ℰ h0 W := by
  simp only [minSwitches, canLimitDecide_compl_iff]

/-- Agent $i$ **has reason to limit decide $W$ starting from `start`** within tolerance
$n_{\mathrm{tol}}$ when $n_{i,W} \le n_{\mathrm{tol}}$ and $i$ can limit decide $W$ in
$n_{i,W}$ switches starting from `start` (`example.tex:323`). -/
def HasReasonToLimitDecideFrom (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (start : DecisionAnswer) (n_tol : ℕ) (W : Set Ω) : Prop :=
  ∃ k : ℕ, (k : ℕ∞) = minSwitches ℰ h0 W ∧ k ≤ n_tol ∧ CanLimitDecideFrom ℰ h0 start k W

/-- Definitional equality for `HasReasonToLimitDecideFrom`. -/
theorem hasReasonToLimitDecideFrom_def (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (start : DecisionAnswer) (n_tol : ℕ) (W : Set Ω) :
    HasReasonToLimitDecideFrom ℰ h0 start n_tol W = (∃ k : ℕ, (k : ℕ∞) = minSwitches ℰ h0 W ∧
      k ≤ n_tol ∧ CanLimitDecideFrom ℰ h0 start k W) := by rfl

/-- Characterization of `HasReasonToLimitDecideFrom`. -/
@[grind =] theorem hasReasonToLimitDecideFrom_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (start : DecisionAnswer) (n_tol : ℕ) (W : Set Ω) :
    HasReasonToLimitDecideFrom ℰ h0 start n_tol W ↔ (∃ k : ℕ, (k : ℕ∞) = minSwitches ℰ h0 W ∧
      k ≤ n_tol ∧ CanLimitDecideFrom ℰ h0 start k W) := by rfl

/-- **Theorem 3.1** (`example.tex:325–348`): agent $i$ has reason to limit decide $W$ starting
from `Yes` within tolerance $n_{\mathrm{tol}}$ iff $\exists k \le n_{\mathrm{tol}}$ such that
$W$ is $k$-closed in `ℰ.topology` and (for $k > 0$) not $(k - 1)$-open. -/
theorem hasReasonToLimitDecideFrom_yes_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (n_tol : ℕ) (W : Set Ω) :
    HasReasonToLimitDecideFrom ℰ h0 .yes n_tol W ↔
      ∃ k ≤ n_tol, @Topology.IsDiffClosed Ω ℰ.topology k W ∧
        (k = 0 ∨ ¬ @Topology.IsDiffOpen Ω ℰ.topology (k - 1) W) := by
  let _ := ℰ.topology
  constructor
  · rintro ⟨k, hk_min, hk_le, hk_yes⟩
    refine ⟨k, hk_le, isDiffClosed_of_canLimitDecideFrom_yes hk_yes, ?_⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ m =>
      right; cases m with
      | zero =>
        intro h0open
        exact lt_minSwitches_not_canLimitDecide (hk_min ▸ Nat.cast_lt.mpr Nat.zero_lt_one)
          (Or.inr ((canLimitDecideFrom_zero_no_iff ℰ h0 W).mpr
            (Topology.isDiffOpen_zero_iff.mp h0open)))
      | succ j =>
        simp only [Nat.add_sub_cancel]; intro hj_open
        obtain ⟨m_d, hm_after, hW⟩ := (canLimitDecideAfter_iff ℰ .yes j W).mp
          ((canLimitDecideAfter_yes_iff_isDiffOpen ℰ j W).mpr hj_open)
        cases hm0 : m_d ⟨Set.univ, (hasStartingPoint_iff ℰ).mp h0⟩ with
        | yes =>
          exact lt_minSwitches_not_canLimitDecide
            (hk_min ▸ Nat.cast_lt.mpr (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
            (Or.inl ⟨m_d, ⟨hm0, hm_after⟩, hW⟩)
        | no =>
          exact lt_minSwitches_not_canLimitDecide
            (hk_min ▸ Nat.cast_lt.mpr (Nat.lt_succ_self (j + 1)))
            (Or.inr ⟨m_d, ⟨hm0,
              HasAtMostSwitchesAfter.succ_flip (start := .no) (by simpa using hm_after)⟩, hW⟩)
  · rintro ⟨k, hk_le, hk_closed, hk_not⟩
    have hyes_k := canLimitDecideFrom_yes_of_isDiffClosed_not_isDiffOpen h0 hk_closed hk_not
    have hle_top := minSwitches_le_of_canLimitDecide (Or.inl hyes_k)
    have hne_top := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle_top
    obtain ⟨n_min, hn_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hn_le_k : n_min ≤ k := Nat.cast_le.mp (hn_eq ▸ hle_top)
    refine ⟨n_min, hn_eq, hn_le_k.trans hk_le, ?_⟩
    rcases eq_or_lt_of_le hn_le_k with rfl | hlt
    · exact hyes_k
    · have hnot_pred := hk_not.resolve_left (Nat.ne_zero_of_lt hlt)
      rcases exists_canLimitDecide_of_minSwitches_eq_coe hn_eq.symm with hn_yes | hn_no
      · exact hn_yes
      · exact absurd ((isDiffOpen_of_canLimitDecideFrom_no hn_no).mono
          (Nat.le_pred_of_lt hlt)) hnot_pred

/-- **Lemma 3.2** (`example.tex:350–356`): agent $i$ has reason to limit decide $W$ starting from
`No` iff $i$ has reason to limit decide $W^c$ starting from `Yes`. -/
theorem hasReasonToLimitDecideFrom_no_iff_compl (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (n_tol : ℕ) (W : Set Ω) :
    HasReasonToLimitDecideFrom ℰ h0 .no n_tol W ↔
      HasReasonToLimitDecideFrom ℰ h0 .yes n_tol Wᶜ := by
  simp only [hasReasonToLimitDecideFrom_iff, minSwitches_compl, canLimitDecideFrom_no_iff_compl]

/-- **Corollary 3.1** (`example.tex:359–363`): agent $i$ has reason to limit decide $W$ starting
from `No` within tolerance $n_{\mathrm{tol}}$ iff $\exists k \le n_{\mathrm{tol}}$ such that
$W$ is $k$-open in `ℰ.topology` and (for $k > 0$) not $(k - 1)$-closed. -/
theorem hasReasonToLimitDecideFrom_no_iff (ℰ : InfoBasis Ω) (h0 : HasStartingPoint ℰ)
    (n_tol : ℕ) (W : Set Ω) :
    HasReasonToLimitDecideFrom ℰ h0 .no n_tol W ↔
      ∃ k ≤ n_tol, @Topology.IsDiffOpen Ω ℰ.topology k W ∧
        (k = 0 ∨ ¬ @Topology.IsDiffClosed Ω ℰ.topology (k - 1) W) := by
  let _ := ℰ.topology
  rw [hasReasonToLimitDecideFrom_no_iff_compl, hasReasonToLimitDecideFrom_yes_iff]
  simp only [Topology.isDiffClosed_compl_iff, Topology.isDiffOpen_compl_iff]

end Theorem31

/-! ### Relativized reason predicates (`example.tex:366–376`) -/

section GivesReason

variable {Ω : Type*}

/-- Predicate $\mathrm{Yes}_i(W \mid E)$ (`example.tex:368, 376`): evidence $E$ gives agent $i$
reason simpliciter to believe $W$ under tolerance $n_{\mathrm{tol}}$. -/
def GivesReasonYes (ℰ : InfoBasis Ω) (n_tol : ℕ) (W E : Set Ω) : Prop :=
  ∃ k ≤ n_tol, @Topology.IsDiffClosed E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology) k
      (((↑) : E → Ω) ⁻¹' W) ∧
    (k = 0 ∨ ¬ @Topology.IsDiffOpen E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology)
      (k - 1) (((↑) : E → Ω) ⁻¹' W))

/-- Definitional equality for `GivesReasonYes`. -/
theorem givesReasonYes_def (ℰ : InfoBasis Ω) (n_tol : ℕ) (W E : Set Ω) :
    GivesReasonYes ℰ n_tol W E = (∃ k ≤ n_tol,
      @Topology.IsDiffClosed E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology) k
          (((↑) : E → Ω) ⁻¹' W) ∧
        (k = 0 ∨ ¬ @Topology.IsDiffOpen E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology)
          (k - 1) (((↑) : E → Ω) ⁻¹' W))) := by rfl

/-- Characterization of `GivesReasonYes`. -/
@[grind =] theorem givesReasonYes_iff (ℰ : InfoBasis Ω) (n_tol : ℕ) (W E : Set Ω) :
    GivesReasonYes ℰ n_tol W E ↔ (∃ k ≤ n_tol,
      @Topology.IsDiffClosed E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology) k
          (((↑) : E → Ω) ⁻¹' W) ∧
        (k = 0 ∨ ¬ @Topology.IsDiffOpen E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology)
          (k - 1) (((↑) : E → Ω) ⁻¹' W))) := by rfl

/-- Predicate $\mathrm{No}_i(W \mid E)$ (`example.tex:369, 376`): evidence $E$ gives agent $i$
reason simpliciter to disbelieve $W$ under tolerance $n_{\mathrm{tol}}$. -/
def GivesReasonNo (ℰ : InfoBasis Ω) (n_tol : ℕ) (W E : Set Ω) : Prop :=
  ∃ k ≤ n_tol, @Topology.IsDiffOpen E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology) k
      (((↑) : E → Ω) ⁻¹' W) ∧
    (k = 0 ∨ ¬ @Topology.IsDiffClosed E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology)
      (k - 1) (((↑) : E → Ω) ⁻¹' W))

/-- Definitional equality for `GivesReasonNo`. -/
theorem givesReasonNo_def (ℰ : InfoBasis Ω) (n_tol : ℕ) (W E : Set Ω) :
    GivesReasonNo ℰ n_tol W E = (∃ k ≤ n_tol,
      @Topology.IsDiffOpen E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology) k
          (((↑) : E → Ω) ⁻¹' W) ∧
        (k = 0 ∨ ¬ @Topology.IsDiffClosed E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology)
          (k - 1) (((↑) : E → Ω) ⁻¹' W))) := by rfl

/-- Characterization of `GivesReasonNo`. -/
@[grind =] theorem givesReasonNo_iff (ℰ : InfoBasis Ω) (n_tol : ℕ) (W E : Set Ω) :
    GivesReasonNo ℰ n_tol W E ↔ (∃ k ≤ n_tol,
      @Topology.IsDiffOpen E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology) k
          (((↑) : E → Ω) ⁻¹' W) ∧
        (k = 0 ∨ ¬ @Topology.IsDiffClosed E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology)
          (k - 1) (((↑) : E → Ω) ⁻¹' W))) := by rfl

/-- Relativization (`example.tex:366–368`): for $E \in \mathcal{E}$, `GivesReasonYes` matches
`HasReasonToLimitDecideFrom` on $\mathcal{E} \mid E$ starting from `Yes`. -/
theorem givesReasonYes_iff_hasReasonToLimitDecideFrom (ℰ : InfoBasis Ω) (n_tol : ℕ) (W : Set Ω)
    {E : Set Ω} (hE : E ∈ ℰ.sets) :
    GivesReasonYes ℰ n_tol W E ↔
      HasReasonToLimitDecideFrom (ℰ.restrict hE) (hasStartingPoint_restrict ℰ hE) .yes n_tol
        (((↑) : E → Ω) ⁻¹' W) := by
  rw [hasReasonToLimitDecideFrom_yes_iff, ℰ.restrict_topology_eq hE, givesReasonYes_iff]

/-- Relativization (`example.tex:366–369`): for $E \in \mathcal{E}$, `GivesReasonNo` matches
`HasReasonToLimitDecideFrom` on $\mathcal{E} \mid E$ starting from `No`. -/
theorem givesReasonNo_iff_hasReasonToLimitDecideFrom (ℰ : InfoBasis Ω) (n_tol : ℕ) (W : Set Ω)
    {E : Set Ω} (hE : E ∈ ℰ.sets) :
    GivesReasonNo ℰ n_tol W E ↔
      HasReasonToLimitDecideFrom (ℰ.restrict hE) (hasStartingPoint_restrict ℰ hE) .no n_tol
        (((↑) : E → Ω) ⁻¹' W) := by
  rw [hasReasonToLimitDecideFrom_no_iff, ℰ.restrict_topology_eq hE, givesReasonNo_iff]

/-- Duality between `GivesReasonNo` and `GivesReasonYes` (`example.tex:421`). -/
theorem givesReasonNo_iff_givesReasonYes_compl (ℰ : InfoBasis Ω) (n_tol : ℕ) (W E : Set Ω) :
    GivesReasonNo ℰ n_tol W E ↔ GivesReasonYes ℰ n_tol Wᶜ E := by
  let _ : TopologicalSpace E := @instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology
  simp only [givesReasonNo_iff, givesReasonYes_iff, preimage_compl,
    Topology.isDiffClosed_compl_iff, Topology.isDiffOpen_compl_iff]

/-- Monotonicity of `GivesReasonYes` in the switching tolerance. -/
theorem givesReasonYes_mono {ℰ : InfoBasis Ω} {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {W E : Set Ω}
    (h : GivesReasonYes ℰ n₁ W E) : GivesReasonYes ℰ n₂ W E :=
  let ⟨k, hk, hclosed, hnot⟩ := h; ⟨k, hk.trans hn, hclosed, hnot⟩

/-- Monotonicity of `GivesReasonNo` in the switching tolerance. -/
theorem givesReasonNo_mono {ℰ : InfoBasis Ω} {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {W E : Set Ω}
    (h : GivesReasonNo ℰ n₁ W E) : GivesReasonNo ℰ n₂ W E :=
  let ⟨k, hk, hopen, hnot⟩ := h; ⟨k, hk.trans hn, hopen, hnot⟩

private lemma preimage_eq_preimage_of_inter_eq {W₁ W₂ E : Set Ω} (h : W₁ ∩ E = W₂ ∩ E) :
    (((↑) : E → Ω) ⁻¹' W₁) = (((↑) : E → Ω) ⁻¹' W₂) := by
  ext ⟨w, hwE⟩; simpa [mem_inter_iff, hwE] using Set.ext_iff.mp h w

private lemma subtype_val_image_preimage (E W : Set Ω) :
    ((↑) : E → Ω) '' (((↑) : E → Ω) ⁻¹' W) = W ∩ E := by ext x; simp [and_comm]

/-- `GivesReasonYes` depends only on $W \cap E$. -/
theorem givesReasonYes_of_inter_eq (ℰ : InfoBasis Ω) (n_tol : ℕ) {W₁ W₂ E : Set Ω}
    (h : W₁ ∩ E = W₂ ∩ E) : GivesReasonYes ℰ n_tol W₁ E ↔ GivesReasonYes ℰ n_tol W₂ E := by
  simp only [givesReasonYes_iff, preimage_eq_preimage_of_inter_eq h]

/-- `GivesReasonNo` depends only on $W \cap E$. -/
theorem givesReasonNo_of_inter_eq (ℰ : InfoBasis Ω) (n_tol : ℕ) {W₁ W₂ E : Set Ω}
    (h : W₁ ∩ E = W₂ ∩ E) : GivesReasonNo ℰ n_tol W₁ E ↔ GivesReasonNo ℰ n_tol W₂ E := by
  simp only [givesReasonNo_iff, preimage_eq_preimage_of_inter_eq h]

/-- Replacing $W$ with $W \cap E$ preserves `GivesReasonYes` (`example.tex:368, 504`). -/
@[simp, grind =] theorem givesReasonYes_inter_right (ℰ : InfoBasis Ω) (n_tol : ℕ)
    (W E : Set Ω) : GivesReasonYes ℰ n_tol (W ∩ E) E ↔ GivesReasonYes ℰ n_tol W E :=
  givesReasonYes_of_inter_eq ℰ n_tol (by rw [inter_assoc, inter_self])

/-- If $E \subseteq W$, then $E$ gives reason simpliciter to believe $W$ at any tolerance. -/
theorem givesReasonYes_of_subset (ℰ : InfoBasis Ω) (n_tol : ℕ) {W E : Set Ω} (hEW : E ⊆ W) :
    GivesReasonYes ℰ n_tol W E := by
  let _ : TopologicalSpace E := @instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology
  refine ⟨0, Nat.zero_le n_tol, Topology.isDiffClosed_zero_iff.mpr ?_, Or.inl rfl⟩
  ext ⟨x, hxE⟩; simp [hEW hxE]

/-- Every evidence set gives reason simpliciter to believe `Set.univ`. -/
@[simp] theorem givesReasonYes_univ (ℰ : InfoBasis Ω) (n_tol : ℕ) (E : Set Ω) :
    GivesReasonYes ℰ n_tol Set.univ E := givesReasonYes_of_subset ℰ n_tol (subset_univ E)

/-- Under zero switching tolerance, $E$ gives reason to believe $W$ iff $E \subseteq W$
(`example.tex:473`). -/
@[simp, grind =] theorem givesReasonYes_zero_iff (ℰ : InfoBasis Ω) (W E : Set Ω) :
    GivesReasonYes ℰ 0 W E ↔ E ⊆ W := by
  let _ : TopologicalSpace E := @instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology
  constructor
  · rintro ⟨k, hk, hclosed, _⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [Topology.isDiffClosed_zero_iff] at hclosed
    intro x hxE
    have hmem : (⟨x, hxE⟩ : E) ∈ ((↑) : E → Ω) ⁻¹' W := hclosed ▸ mem_univ _
    exact hmem
  · exact givesReasonYes_of_subset ℰ 0

/-- If $W$ and $E$ are disjoint, then $E$ gives reason simpliciter to disbelieve $W$. -/
theorem givesReasonNo_of_disjoint (ℰ : InfoBasis Ω) (n_tol : ℕ) {W E : Set Ω}
    (hdisj : Disjoint W E) : GivesReasonNo ℰ n_tol W E :=
  (givesReasonNo_iff_givesReasonYes_compl ℰ n_tol W E).mpr
    (givesReasonYes_of_subset ℰ n_tol hdisj.subset_compl_left)

/-- Every set gives reason simpliciter to disbelieve `∅`. -/
@[simp] theorem givesReasonNo_empty (ℰ : InfoBasis Ω) (n_tol : ℕ) (E : Set Ω) :
    GivesReasonNo ℰ n_tol ∅ E := givesReasonNo_of_disjoint ℰ n_tol (empty_disjoint E)

/-- Under zero switching tolerance, $E$ gives reason to disbelieve $W$ iff $W$ and $E$ are
disjoint. -/
@[simp, grind =] theorem givesReasonNo_zero_iff (ℰ : InfoBasis Ω) (W E : Set Ω) :
    GivesReasonNo ℰ 0 W E ↔ Disjoint W E := by
  rw [givesReasonNo_iff_givesReasonYes_compl, givesReasonYes_zero_iff,
    subset_compl_iff_disjoint_left]

/-- For $E \in \mathcal{E}$, if $E$ gives reason to believe $W$ within tolerance
$n_{\mathrm{tol}}$, then $W \cap E$ is $(n_{\mathrm{tol}} + 1)$-open (`example.tex:514`). -/
theorem givesReasonYes_isDiffOpen_inter (ℰ : InfoBasis Ω) (n_tol : ℕ) {W E : Set Ω}
    (hE : E ∈ ℰ.sets) (h : GivesReasonYes ℰ n_tol W E) :
    @Topology.IsDiffOpen Ω ℰ.topology (n_tol + 1) (W ∩ E) := by
  let _ := ℰ.topology
  rcases h with ⟨k, hk, hclosed, _⟩
  have hsub_open :
      Topology.IsDiffOpen (n_tol + 1) (((↑) : E → Ω) '' (((↑) : E → Ω) ⁻¹' W)) :=
    Topology.isDiffClosed_subtype_open_to_ambient (ℰ.isOpen_of_mem hE) (hclosed.mono hk)
  rwa [subtype_val_image_preimage E W] at hsub_open

end GivesReason

/-! ### Lemma 3.3, Lemma 3.4, Theorem 3.2, and Corollary 3.2 (`example.tex:378–421`) -/

section Theorem32

variable {Ω : Type*}

/-- **Lemma 3.3** (`example.tex:378–389`): a union of $(n + 1)$-open sets
$X_j = \mathrm{nestedDiff}(n + 1)(O_j)$ in `ℰ.topology` satisfying
$X_m = O_{m, 0} \cap \bigcup_j X_j$ equals `Topology.nestedDiff (n + 1) (fun k ↦ ⋃ j, O j k)` and
is $(n + 1)$-open in `ℰ.topology`. -/
theorem infoBasis_isDiffOpen_iUnion_of_eq_inter (ℰ : InfoBasis Ω) {J : Type*} (n : ℕ)
    (O : J → Fin (n + 1) → Set Ω) (X_ : J → Set Ω)
    (hO_open : ∀ j k, @IsOpen Ω ℰ.topology (O j k)) (hO_anti : ∀ j, Antitone (O j))
    (hX : ∀ j, X_ j = Topology.nestedDiff (n + 1) (O j))
    (hinter : ∀ m, X_ m = O m 0 ∩ ⋃ j, X_ j) :
    ⋃ j, X_ j = Topology.nestedDiff (n + 1) (fun k ↦ ⋃ j, O j k) ∧
      @Topology.IsDiffOpen Ω ℰ.topology (n + 1) (⋃ j, X_ j) := by
  let _ := ℰ.topology
  exact ⟨Topology.nestedDiff_iUnion_of_eq_inter n O X_ hO_anti hX hinter,
    Topology.isDiffOpen_iUnion_of_eq_inter n O X_ hO_open hO_anti hX hinter⟩

/-- **Lemma 3.4** (`example.tex:391–397`): if $W$ is $(n + 1)$-open in `ℰ.topology` and
$w \in W$, then some $E \in \mathcal{E}(w)$ makes $W \cap E$ $n$-closed in $E$. -/
theorem isDiffOpen_succ_inter_mem_isDiffClosed (ℰ : InfoBasis Ω) {n : ℕ} {W : Set Ω}
    (hW : @Topology.IsDiffOpen Ω ℰ.topology (n + 1) W) {w : Ω} (hw : w ∈ W) :
    ∃ E ∈ ℰ.setsAt w,
      @Topology.IsDiffClosed E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology) n
        (((↑) : E → Ω) ⁻¹' W) := by
  let _ := ℰ.topology
  obtain ⟨U, hU_open, hwU, hU_closed⟩ := hW.inter_open_isDiffClosed_subtype w hw
  obtain ⟨E, hEw, hEU⟩ := ℰ.exists_subset_of_isOpen hU_open hwU
  refine ⟨E, hEw, ?_⟩
  let ι : E → U := fun x ↦ ⟨x.1, hEU x.2⟩
  have hpre : ι ⁻¹' (((↑) : U → Ω) ⁻¹' W) = ((↑) : E → Ω) ⁻¹' W := rfl
  exact hpre ▸ hU_closed.preimage (continuous_subtype_val.subtype_mk _)

/-- **Theorem 3.2** (`example.tex:400–414`): $W$ is $(n_{\mathrm{tol}} + 1)$-open in
`ℰ.topology` iff for every $w \in W$, there is $E \in \mathcal{E}(w)$ such that
$\mathrm{Yes}_i(W \mid E)$ holds within tolerance $n_{\mathrm{tol}}$. -/
theorem isDiffOpen_succ_iff_forall_givesReasonYes (ℰ : InfoBasis Ω) (n_tol : ℕ) (W : Set Ω) :
    @Topology.IsDiffOpen Ω ℰ.topology (n_tol + 1) W ↔
      ∀ w ∈ W, ∃ E ∈ ℰ.setsAt w, GivesReasonYes ℰ n_tol W E := by
  classical
  let _ := ℰ.topology
  constructor
  · intro hW w hw
    have hex : ∃ k : ℕ, ∃ E ∈ ℰ.setsAt w,
        @Topology.IsDiffClosed E (@instTopologicalSpaceSubtype Ω (· ∈ E) ℰ.topology) k
          (((↑) : E → Ω) ⁻¹' W) := ⟨n_tol, isDiffOpen_succ_inter_mem_isDiffClosed ℰ hW hw⟩
    let k_w := Nat.find hex
    have hk_le : k_w ≤ n_tol := Nat.find_min' hex (isDiffOpen_succ_inter_mem_isDiffClosed ℰ hW hw)
    obtain ⟨E_w, hEw_mem, hEw_closed⟩ := Nat.find_spec hex
    have hEw_parts := (ℰ.mem_setsAt_iff w E_w).mp hEw_mem
    refine ⟨E_w, hEw_mem, k_w, hk_le, hEw_closed, ?_⟩
    cases hkw : k_w with
    | zero => exact Or.inl rfl
    | succ m =>
      right; cases m with
      | zero =>
        rw [Nat.zero_add, Nat.sub_self, Topology.isDiffOpen_zero_iff]; intro h_empty
        have hwEw : (⟨w, hEw_parts.2⟩ : E_w) ∈ (((↑) : E_w → Ω) ⁻¹' W) := hw
        rw [h_empty] at hwEw; exact hwEw
      | succ j =>
        change ¬ Topology.IsDiffOpen (j + 1) (((↑) : E_w → Ω) ⁻¹' W); intro h_open
        obtain ⟨U, hU_open, hwU, hU_closed⟩ :=
          h_open.inter_open_isDiffClosed_subtype ⟨w, hEw_parts.2⟩ hw
        have hV_open : IsOpen (((↑) : E_w → Ω) '' U) :=
          (ℰ.isOpen_of_mem hEw_parts.1).isOpenMap_subtype_val U hU_open
        obtain ⟨E', hE'w, hE'sub⟩ :=
          ℰ.exists_subset_of_isOpen hV_open ⟨⟨w, hEw_parts.2⟩, hwU, rfl⟩
        have hE'mem_U : ∀ x : E', ∃ hx : x.1 ∈ E_w, (⟨x.1, hx⟩ : E_w) ∈ U := by
          intro x; obtain ⟨⟨y, hyE⟩, hyU, hyx⟩ := hE'sub x.2
          dsimp at hyx; subst hyx; exact ⟨hyE, hyU⟩
        let ι : E' → U := fun x ↦ ⟨⟨x.1, (hE'mem_U x).1⟩, (hE'mem_U x).2⟩
        have hpre : ι ⁻¹' (((↑) : U → E_w) ⁻¹' (((↑) : E_w → Ω) ⁻¹' W)) =
            ((↑) : E' → Ω) ⁻¹' W := rfl
        have hι : Continuous ι := (continuous_subtype_val.subtype_mk _).subtype_mk _
        exact Nat.find_min hex (hkw ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2))
          ⟨E', hE'w, hpre ▸ hU_closed.preimage hι⟩
  · intro hall
    choose E hE_mem hE_reason using hall
    have hex_fam : ∀ j : ↥W, ∃ O : Fin (n_tol + 1) → Set Ω,
        (∀ k, IsOpen (O k)) ∧ Antitone O ∧ O 0 = E j.1 j.2 ∧
          W ∩ E j.1 j.2 = Topology.nestedDiff (n_tol + 1) O := by
      intro j
      have hj_parts := (ℰ.mem_setsAt_iff j.1 (E j.1 j.2)).mp (hE_mem j.1 j.2)
      rcases (givesReasonYes_iff_hasReasonToLimitDecideFrom ℰ n_tol W hj_parts.1).mp
          (hE_reason j.1 j.2) with ⟨k, _, hk_le, m, hm, hW⟩
      obtain ⟨O_sub, hO_open, hO_anti, hO0, hO_eq⟩ :=
        exists_nestedDiff_head_univ_of_hasAtMostSwitchesAfter (hm.2.mono hk_le)
          (E₀ := ⟨Set.univ, (hasStartingPoint_iff _).mp (hasStartingPoint_restrict ℰ hj_parts.1)⟩)
          rfl hm.1
      rw [ℰ.restrict_topology_eq hj_parts.1] at hO_open
      refine ⟨fun k ↦ ((↑) : E j.1 j.2 → Ω) '' O_sub k,
        fun k ↦ (ℰ.isOpen_of_mem hj_parts.1).isOpenMap_subtype_val _ (hO_open k),
        fun _ _ hij ↦ image_mono (hO_anti hij), by simp [hO0], ?_⟩
      rw [← Topology.image_nestedDiff_of_injective Subtype.coe_injective, ← hO_eq, hW,
        subtype_val_image_preimage]
    choose O hO_open hO_anti hO0 hO_eq using hex_fam
    let X_ : ↥W → Set Ω := fun j ↦ W ∩ E j.1 j.2
    have hUnion : (⋃ j : ↥W, X_ j) = W := by
      ext w; simp only [mem_iUnion, Subtype.exists, X_, mem_inter_iff]
      exact ⟨fun ⟨_, _, hwW, _⟩ ↦ hwW,
        fun hwW ↦ ⟨w, hwW, hwW, ((ℰ.mem_setsAt_iff w (E w hwW)).mp (hE_mem w hwW)).2⟩⟩
    rw [← hUnion]
    exact (infoBasis_isDiffOpen_iUnion_of_eq_inter ℰ n_tol O X_ hO_open hO_anti hO_eq
      fun m ↦ by rw [hUnion, hO0 m, inter_comm]).2

/-- **Corollary 3.2** (`example.tex:417–421`): $W$ is $(n_{\mathrm{tol}} + 1)$-closed in
`ℰ.topology` iff for every $w \in W^c$, there is $E \in \mathcal{E}(w)$ such that
$\mathrm{No}_i(W \mid E)$ holds within tolerance $n_{\mathrm{tol}}$. -/
theorem isDiffClosed_succ_iff_forall_givesReasonNo (ℰ : InfoBasis Ω) (n_tol : ℕ) (W : Set Ω) :
    @Topology.IsDiffClosed Ω ℰ.topology (n_tol + 1) W ↔
      ∀ w ∈ Wᶜ, ∃ E ∈ ℰ.setsAt w, GivesReasonNo ℰ n_tol W E := by
  let _ := ℰ.topology
  rw [Topology.isDiffClosed_iff, isDiffOpen_succ_iff_forall_givesReasonYes]
  simp only [givesReasonNo_iff_givesReasonYes_compl]

end Theorem32

/-! ### Non-vacuity and sharpness witnesses on a finite Sierpinski basis -/

section Witnesses

/-- A non-trivial two-world Sierpinski information basis on `Fin 2` with evidence sets `{0}` and
`Set.univ`. -/
def sierpinskiBasis : InfoBasis (Fin 2) where
  sets := {({0} : Set (Fin 2)), Set.univ}
  nonempty_of_mem E hE := by rcases hE with rfl | rfl <;> exact ⟨0, by simp⟩
  cover w := ⟨Set.univ, Or.inr rfl, mem_univ w⟩
  inter_subset w E₁ h₁ E₂ h₂ hw₁ hw₂ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact ⟨{0}, Or.inl rfl, hw₁, subset_inter Subset.rfl Subset.rfl⟩
    · exact ⟨{0}, Or.inl rfl, hw₁, subset_inter Subset.rfl (subset_univ _)⟩
    · exact ⟨{0}, Or.inl rfl, hw₂, subset_inter (subset_univ _) Subset.rfl⟩
    · exact ⟨Set.univ, Or.inr rfl, mem_univ w, subset_inter Subset.rfl Subset.rfl⟩

/-- `sierpinskiBasis` has a starting point `Set.univ`. -/
theorem sierpinskiBasis_hasStartingPoint : HasStartingPoint sierpinskiBasis := Or.inr rfl

private lemma sierpinskiBasis_isOpen_iff (S : Set (Fin 2)) :
    @IsOpen (Fin 2) sierpinskiBasis.topology S ↔ S = ∅ ∨ S = {0} ∨ S = Set.univ := by
  rw [sierpinskiBasis.isOpen_iff]
  constructor
  · intro h
    by_cases h1 : (1 : Fin 2) ∈ S
    · obtain ⟨E, hE1, hES⟩ := h 1 h1
      rcases (sierpinskiBasis.mem_setsAt_iff 1 E).mp hE1 with ⟨rfl | rfl, h1E⟩
      · exact absurd h1E (by decide)
      · exact Or.inr (Or.inr (eq_univ_of_univ_subset hES))
    · by_cases h0 : (0 : Fin 2) ∈ S
      · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1]))
      · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1])
  · rintro (rfl | rfl | rfl) w hw
    · exact absurd hw (notMem_empty w)
    · exact ⟨{0}, (sierpinskiBasis.mem_setsAt_iff w {0}).mpr ⟨Or.inl rfl, hw⟩, Subset.rfl⟩
    · exact ⟨Set.univ, (sierpinskiBasis.mem_setsAt_iff w Set.univ).mpr ⟨Or.inr rfl, mem_univ w⟩,
        Subset.rfl⟩

/-- Non-vacuity and sharpness witnesses on `sierpinskiBasis`: `{1}` has reason to be decided
from `Yes` (not `No`) at tolerance $1$; `{0}` has reason to be decided from `No` (not `Yes`) at
tolerance $1$; `GivesReasonYes` and `¬ GivesReasonNo` hold for `{1}` given `Set.univ`; and `∅`
is $1$-closed yet not decidable in $1$ switch starting from `Yes`. -/
theorem sierpinskiBasis_witnesses :
    HasReasonToLimitDecideFrom sierpinskiBasis sierpinskiBasis_hasStartingPoint .yes 1 {1} ∧
    ¬ HasReasonToLimitDecideFrom sierpinskiBasis sierpinskiBasis_hasStartingPoint .no 1 {1} ∧
    HasReasonToLimitDecideFrom sierpinskiBasis sierpinskiBasis_hasStartingPoint .no 1 {0} ∧
    ¬ HasReasonToLimitDecideFrom sierpinskiBasis sierpinskiBasis_hasStartingPoint .yes 1 {0} ∧
    GivesReasonYes sierpinskiBasis 1 {1} Set.univ ∧
    ¬ GivesReasonNo sierpinskiBasis 1 {1} Set.univ ∧
    @Topology.IsDiffClosed (Fin 2) sierpinskiBasis.topology 1 ∅ ∧
    ¬ CanLimitDecideFrom sierpinskiBasis sierpinskiBasis_hasStartingPoint .yes 1 ∅ := by
  let _ := sierpinskiBasis.topology
  have h0_open : IsOpen ({0} : Set (Fin 2)) :=
    (sierpinskiBasis_isOpen_iff {0}).mpr (Or.inr (Or.inl rfl))
  have h1_not_open : ¬ IsOpen ({1} : Set (Fin 2)) := by
    rw [sierpinskiBasis_isOpen_iff]
    rintro (h | h | h)
    · exact absurd (Set.ext_iff.mp h 1) (by decide)
    · exact absurd (Set.ext_iff.mp h 1) (by decide)
    · exact absurd (Set.ext_iff.mp h 0) (by decide)
  have h1_closed : IsClosed ({1} : Set (Fin 2)) := by
    rw [← isOpen_compl_iff]
    simpa [show ({1} : Set (Fin 2))ᶜ = {0} by ext x; fin_cases x <;> decide] using h0_open
  have h0_not_closed : ¬ IsClosed ({0} : Set (Fin 2)) := by
    rw [← isOpen_compl_iff]
    simpa [show ({0} : Set (Fin 2))ᶜ = {1} by ext x; fin_cases x <;> decide] using h1_not_open
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Topology.isDiffClosed_empty 0, ?_⟩
  · rw [hasReasonToLimitDecideFrom_yes_iff]
    exact ⟨1, le_rfl, Topology.isDiffClosed_one_iff.mpr h1_closed,
      Or.inr (by simp [Topology.isDiffOpen_zero_iff])⟩
  · rw [hasReasonToLimitDecideFrom_no_iff]; rintro ⟨k, hk, hk_open, _⟩
    exact h1_not_open (Topology.isDiffOpen_one_iff.mp (hk_open.mono hk))
  · rw [hasReasonToLimitDecideFrom_no_iff]
    exact ⟨1, le_rfl, Topology.isDiffOpen_one_iff.mpr h0_open,
      Or.inr (by simp [Topology.isDiffClosed_zero_iff])⟩
  · rw [hasReasonToLimitDecideFrom_yes_iff]; rintro ⟨k, hk, hk_closed, _⟩
    exact h0_not_closed (Topology.isDiffClosed_one_iff.mp (hk_closed.mono hk))
  · let _ : TopologicalSpace ↥(Set.univ : Set (Fin 2)) :=
      @instTopologicalSpaceSubtype (Fin 2) (· ∈ Set.univ) sierpinskiBasis.topology
    refine ⟨1, le_rfl,
      Topology.isDiffClosed_one_iff.mpr (h1_closed.preimage continuous_subtype_val), Or.inr ?_⟩
    rw [Topology.isDiffOpen_zero_iff]; intro h_empty
    have hmem : (⟨1, mem_univ 1⟩ : ↥(Set.univ : Set (Fin 2))) ∈
        ((↑) : ↥(Set.univ : Set (Fin 2)) → Fin 2) ⁻¹' {1} := mem_singleton 1
    rw [h_empty] at hmem; exact hmem
  · let _ : TopologicalSpace ↥(Set.univ : Set (Fin 2)) :=
      @instTopologicalSpaceSubtype (Fin 2) (· ∈ Set.univ) sierpinskiBasis.topology
    rw [givesReasonNo_iff]; rintro ⟨k, hk, hk_open, _⟩
    rcases isOpen_induced_iff.mp (Topology.isDiffOpen_one_iff.mp (hk_open.mono hk)) with
      ⟨U, hU_open, hU_eq⟩
    exact h1_not_open ((by ext x; simpa using Set.ext_iff.mp hU_eq ⟨x, mem_univ x⟩ : U = {1}) ▸
      hU_open)
  · rintro ⟨m, hm, hW⟩
    have hstab : StabilizesTo m .yes (1 : Fin 2) :=
      (stabilizesTo_iff m .yes 1).mpr
        ⟨⟨Set.univ, sierpinskiBasis_hasStartingPoint⟩, mem_univ 1, fun E' h1E' _ ↦ by
          rcases E'.2 with h0E | huniv
          · exact absurd (h0E ▸ h1E') (by decide)
          · exact hm.1.eq E' huniv⟩
    have h1_in : (1 : Fin 2) ∈ ({w : Fin 2 | limitOutput m w = .yes}) :=
      (limitOutput_eq_yes_iff m 1).mpr hstab
    rw [hW] at h1_in; exact h1_in

end Witnesses

end Papers.arxiv_2602_06927
