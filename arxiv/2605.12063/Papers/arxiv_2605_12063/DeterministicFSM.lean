module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_12063.Defs
import Papers.arxiv_2605_12063.HellmanCoverConverse
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Deterministic Finite-State Machines and Binary Bernoulli Intervals

This module formalizes the deterministic time-invariant finite-state machine (DFSM) model from
Section VII of Managoli and Prabhakaran (`arXiv:2605.12063v2`)
under standard Lean axioms, together with binary Bernoulli interval hypothesis sets and monotone
DFSM regularity. Downstream modules prove the monotone coupling
argument (`DeterministicCoupling`), Theorem 4 (`DeterministicBergAchievability`), Theorems 5 and 7
(`DeterministicShubertAchievability`), and Theorem 6 (`DeterministicConverse`).

## Main declarations
* `DFSM`, `DFSM.toDetector`, `detAsymptoticErrorProb`, `detDetectorRisk`, `detMinimaxRisk`,
  `detErrorExponent`, `realDetErrorExponent`: deterministic FSM detectors, minimax risks, and
  error exponents.
* `berDist`, `berIntervalP0`, `berIntervalP1`, `detMinimaxRisk_pos_ber`: Bernoulli distributions
  and composite interval hypothesis sets, with positivity of `detMinimaxRisk` via Hellman–Cover.
* `IsMonotoneDFSM`, `IsMonotoneDFSM.trans_mono`: monotone transition and decision property.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`), Section VII
  (`\label{sec:deterministic}`, lines 619–727):
  - Lines 622–644: `DFSM`, `detAsymptoticErrorProb`, `detMinimaxRisk`, `detErrorExponent`.
  - Lines 648, 677: `berDist`, `berIntervalP0`, `berIntervalP1`.
  - Lines 707–711: `IsMonotoneDFSM`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Deterministic FSMs, Minimax Risk, and Error Exponent -/

/-- A deterministic time-invariant `S`-state finite-state machine (DFSM) `(T, Ĥ, R₀)` with input
alphabet `X`. -/
structure DFSM (S : ℕ) (X : Type*) where
  /-- Deterministic state transition map `T(s, x)`. -/
  trans : Fin S → X → Fin S
  /-- Binary decision rule `Ĥ : [S] → {0, 1}`. -/
  decide : Fin S → Fin 2
  /-- Initial state `R₀ ∈ [S]`. -/
  init : Fin S

/-- An `S`-state DFSM requires at least one state (`0 < S`), witnessed by `init`. -/
theorem DFSM.pos {S : ℕ} {X : Type*} (D : DFSM S X) : 0 < S := D.init.pos

/-- Embed a deterministic FSM `D` as a randomized `Detector S X` with point-mass transitions. -/
def DFSM.toDetector {S : ℕ} {X : Type*} (D : DFSM S X) : Detector S X where
  trans s x t := if D.trans s x = t then 1 else 0
  trans_nonneg _ _ _ := by split_ifs <;> norm_num
  trans_sum_eq_one _ _ := by simp
  decide := D.decide
  init := D.init

theorem DFSM.toDetector_def {S : ℕ} {X : Type*} (D : DFSM S X) :
    D.toDetector =
      ⟨fun s x t ↦ if D.trans s x = t then 1 else 0,
        fun _ _ _ ↦ by split_ifs <;> norm_num, fun _ _ ↦ by simp, D.decide, D.init⟩ := by rfl

@[simp]
theorem DFSM.toDetector_trans {S : ℕ} {X : Type*} (D : DFSM S X) (s : Fin S) (x : X)
    (t : Fin S) : D.toDetector.trans s x t = if D.trans s x = t then 1 else 0 := by rfl

@[simp]
theorem DFSM.toDetector_decide {S : ℕ} {X : Type*} (D : DFSM S X) :
    D.toDetector.decide = D.decide := by rfl

@[simp]
theorem DFSM.toDetector_init {S : ℕ} {X : Type*} (D : DFSM S X) :
    D.toDetector.init = D.init := by rfl

/-- Asymptotic error probability `P_{e,det}(T, Ĥ; 𝒜)` of a DFSM `D` against `(A₀, A₁)`. -/
noncomputable def detAsymptoticErrorProb {S : ℕ} {X : Type*} [Fintype X] (D : DFSM S X)
    {P0 P1 : Set (X → ℝ)} (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1) : ℝ :=
  asymptoticErrorProb D.toDetector A0 A1

theorem detAsymptoticErrorProb_def {S : ℕ} {X : Type*} [Fintype X] (D : DFSM S X)
    {P0 P1 : Set (X → ℝ)} (A0 : AdvStrategy S X P0) (A1 : AdvStrategy S X P1) :
    detAsymptoticErrorProb D A0 A1 = asymptoticErrorProb D.toDetector A0 A1 := by rfl

/-- Worst-case adversarial risk `sup_𝒜 P_{e,det}(T, Ĥ; 𝒜)` of a fixed `S`-state DFSM `D`. -/
noncomputable def detDetectorRisk {S : ℕ} {X : Type*} [Fintype X] (D : DFSM S X)
    (P0 P1 : Set (X → ℝ)) : ℝ :=
  detectorRisk D.toDetector P0 P1

theorem detDetectorRisk_def {S : ℕ} {X : Type*} [Fintype X] (D : DFSM S X)
    (P0 P1 : Set (X → ℝ)) :
    detDetectorRisk D P0 P1 = detectorRisk D.toDetector P0 P1 := by rfl

/-- Deterministic asymptotic minimax risk `P_{e,det}^*(S) = inf_{T, Ĥ} sup_𝒜 P_e(T, Ĥ; 𝒜)`. -/
noncomputable def detMinimaxRisk {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (S : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ D : DFSM S X, r = detectorRisk D.toDetector P0 P1}

theorem detMinimaxRisk_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) (S : ℕ) :
    detMinimaxRisk P0 P1 S =
      sInf {r : ℝ | ∃ D : DFSM S X, r = detectorRisk D.toDetector P0 P1} := by rfl

/-- When `S > 0`, the type of `S`-state DFSMs is non-empty. -/
theorem nonempty_dfsm_of_pos {S : ℕ} (X : Type*) (hS : 0 < S) : Nonempty (DFSM S X) :=
  ⟨⟨fun _ _ ↦ ⟨0, hS⟩, fun _ ↦ 0, ⟨0, hS⟩⟩⟩

/-- The set of DFSM detector risks is bounded below by `0`. -/
theorem bddBelow_detMinimaxRisk_set {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (S : ℕ) :
    BddBelow {r : ℝ | ∃ D : DFSM S X, r = detectorRisk D.toDetector P0 P1} :=
  ⟨0, fun _ ⟨D, hD⟩ ↦ hD ▸ detectorRisk_nonneg D.toDetector hP0_ne hP1_ne hP0 hP1⟩

/-- `detMinimaxRisk P0 P1 S ≤ detectorRisk D.toDetector P0 P1` for any `S`-state DFSM `D`. -/
theorem detMinimaxRisk_le {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (D : DFSM S X) :
    detMinimaxRisk P0 P1 S ≤ detectorRisk D.toDetector P0 P1 :=
  csInf_le (bddBelow_detMinimaxRisk_set hP0_ne hP1_ne hP0 hP1 S) ⟨D, rfl⟩

/-- Uniform lower bound over all `S`-state DFSMs (with `0 < S`) bounds `detMinimaxRisk`. -/
theorem le_detMinimaxRisk {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)} (hS : 0 < S)
    {a : ℝ} (ha : ∀ D : DFSM S X, a ≤ detectorRisk D.toDetector P0 P1) :
    a ≤ detMinimaxRisk P0 P1 S := by
  rcases nonempty_dfsm_of_pos X hS with ⟨D₀⟩
  refine le_csInf ⟨_, D₀, rfl⟩ ?_
  rintro _ ⟨D, rfl⟩
  exact ha D

/-- For `0 < S` and non-empty `P₀, P₁ ⊆ Δ(X)`, `0 ≤ detMinimaxRisk P0 P1 S`. -/
theorem detMinimaxRisk_nonneg {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (hS : 0 < S) :
    0 ≤ detMinimaxRisk P0 P1 S :=
  le_detMinimaxRisk hS fun D ↦ detectorRisk_nonneg D.toDetector hP0_ne hP1_ne hP0 hP1

/-- For `0 < S` and non-empty `P₀, P₁ ⊆ Δ(X)`, `detMinimaxRisk P0 P1 S ≤ 1`. -/
theorem detMinimaxRisk_le_one {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (hS : 0 < S) :
    detMinimaxRisk P0 P1 S ≤ 1 := by
  rcases nonempty_dfsm_of_pos X hS with ⟨D₀⟩
  exact (detMinimaxRisk_le hP0_ne hP1_ne hP0 hP1 D₀).trans
    (detectorRisk_le_one D₀.toDetector hP0_ne hP1_ne hP0 hP1)

/-- Randomized minimax risk is at most deterministic minimax risk: `P_e^*(S) ≤ P_{e,det}^*(S)`. -/
theorem minimaxRisk_le_detMinimaxRisk {S : ℕ} {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X) (hS : 0 < S) :
    minimaxRisk P0 P1 S ≤ detMinimaxRisk P0 P1 S :=
  le_detMinimaxRisk hS fun D ↦ minimaxRisk_le hP0_ne hP1_ne hP0 hP1 D.toDetector

private def padDFSM {S₀ S : ℕ} {X : Type*} (hS : S₀ ≤ S) (D : DFSM S₀ X) : DFSM S X where
  trans s x := if hs : s.1 < S₀ then Fin.castLE hS (D.trans ⟨s.1, hs⟩ x) else s
  decide s := if hs : s.1 < S₀ then D.decide ⟨s.1, hs⟩ else 0
  init := Fin.castLE hS D.init

private def liftHistory {S₀ S : ℕ} (hS : S₀ ≤ S) {X : Type*} :
    ∀ {n : ℕ}, History S₀ X n → History S X n
  | 0, h => (h.1, fun i ↦ Fin.castLE hS (h.2 i))
  | n + 1, h =>
      let p := (historySuccEquiv S₀ X n).symm h
      historySnoc (liftHistory hS p.1) p.2.1 (Fin.castLE hS p.2.2)

private lemma liftHistory_historySnoc {S₀ S : ℕ} (hS : S₀ ≤ S) {X : Type*} {n : ℕ}
    (h₀ : History S₀ X n) (x : X) (t : Fin S₀) :
    liftHistory hS (historySnoc h₀ x t) =
      historySnoc (liftHistory hS h₀) x (Fin.castLE hS t) := by
  have h1 : historySnoc h₀ x t = historySuccEquiv S₀ X n (h₀, x, t) :=
    (historySuccEquiv_apply S₀ X n (h₀, x, t)).symm
  change historySnoc (liftHistory hS ((historySuccEquiv S₀ X n).symm (historySnoc h₀ x t)).1)
      ((historySuccEquiv S₀ X n).symm (historySnoc h₀ x t)).2.1
      (Fin.castLE hS ((historySuccEquiv S₀ X n).symm (historySnoc h₀ x t)).2.2) = _
  rw [h1, Equiv.symm_apply_apply]

private lemma liftHistory_last {S₀ S : ℕ} (hS : S₀ ≤ S) {X : Type*} :
    ∀ {n : ℕ} (h : History S₀ X n),
      (liftHistory hS h).2 (Fin.last n) = Fin.castLE hS (h.2 (Fin.last n))
  | 0, _ => rfl
  | n + 1, h => by
      let p := (historySuccEquiv S₀ X n).symm h
      have hp : historySnoc p.1 p.2.1 p.2.2 = h := by
        rw [← historySuccEquiv_apply]
        exact (historySuccEquiv S₀ X n).apply_symm_apply h
      calc
        (liftHistory hS h).2 (Fin.last (n + 1))
          = (historySnoc (liftHistory hS p.1) p.2.1 (Fin.castLE hS p.2.2)).2
              (Fin.last (n + 1)) := rfl
        _ = Fin.castLE hS p.2.2 := historySnoc_snd_last _ _ _
        _ = Fin.castLE hS ((historySnoc p.1 p.2.1 p.2.2).2 (Fin.last (n + 1))) := by
              rw [historySnoc_snd_last]
        _ = Fin.castLE hS (h.2 (Fin.last (n + 1))) := by rw [hp]

private lemma liftHistory_injective {S₀ S : ℕ} (hS : S₀ ≤ S) {X : Type*} :
    ∀ {n : ℕ}, Function.Injective (liftHistory hS (X := X) (n := n))
  | 0 => fun h₁ h₂ heq ↦ by
      have heq' : (h₁.1, fun i ↦ Fin.castLE hS (h₁.2 i)) =
          (h₂.1, fun i ↦ Fin.castLE hS (h₂.2 i)) := heq
      ext i
      · exact congrFun (congrArg Prod.fst heq') i
      · exact congrArg Fin.val (Fin.castLE_injective hS (congrFun (congrArg Prod.snd heq') i))
  | n + 1 => fun h₁ h₂ heq ↦ by
      have h1 : h₁ = historySnoc ((historySuccEquiv S₀ X n).symm h₁).1
          ((historySuccEquiv S₀ X n).symm h₁).2.1
          ((historySuccEquiv S₀ X n).symm h₁).2.2 := by
        rw [← historySuccEquiv_apply]
        exact ((historySuccEquiv S₀ X n).apply_symm_apply h₁).symm
      have h2 : h₂ = historySnoc ((historySuccEquiv S₀ X n).symm h₂).1
          ((historySuccEquiv S₀ X n).symm h₂).2.1
          ((historySuccEquiv S₀ X n).symm h₂).2.2 := by
        rw [← historySuccEquiv_apply]
        exact ((historySuccEquiv S₀ X n).apply_symm_apply h₂).symm
      let q₁ : History S X n × X × Fin S :=
        (liftHistory hS ((historySuccEquiv S₀ X n).symm h₁).1,
          ((historySuccEquiv S₀ X n).symm h₁).2.1,
          Fin.castLE hS ((historySuccEquiv S₀ X n).symm h₁).2.2)
      let q₂ : History S X n × X × Fin S :=
        (liftHistory hS ((historySuccEquiv S₀ X n).symm h₂).1,
          ((historySuccEquiv S₀ X n).symm h₂).2.1,
          Fin.castLE hS ((historySuccEquiv S₀ X n).symm h₂).2.2)
      change historySnoc q₁.1 q₁.2.1 q₁.2.2 = historySnoc q₂.1 q₂.2.1 q₂.2.2 at heq
      rw [← historySuccEquiv_apply S X n q₁, ← historySuccEquiv_apply S X n q₂] at heq
      have hheq := (historySuccEquiv S X n).injective heq
      have hf1 : ((historySuccEquiv S₀ X n).symm h₁).1 =
          ((historySuccEquiv S₀ X n).symm h₂).1 :=
        liftHistory_injective hS (congrArg Prod.fst hheq)
      have hf2 : ((historySuccEquiv S₀ X n).symm h₁).2.1 =
          ((historySuccEquiv S₀ X n).symm h₂).2.1 :=
        congrArg (fun p ↦ p.2.1) hheq
      have hf3 : ((historySuccEquiv S₀ X n).symm h₁).2.2 =
          ((historySuccEquiv S₀ X n).symm h₂).2.2 :=
        Fin.castLE_injective hS (congrArg (fun p ↦ p.2.2) hheq)
      rw [h1, h2, hf1, hf2, hf3]

private def restrictAdv {S₀ S : ℕ} (hS : S₀ ≤ S) {X : Type*} {P : Set (X → ℝ)}
    (A' : AdvStrategy S X P) : AdvStrategy S₀ X P where
  chooseDist n h := A'.chooseDist n (liftHistory hS h)
  chooseDist_mem n h := A'.chooseDist_mem n (liftHistory hS h)

private lemma trajectoryProb_padDFSM_lift {S₀ S : ℕ} (hS : S₀ ≤ S) {X : Type*}
    (D : DFSM S₀ X) {P : Set (X → ℝ)} (A' : AdvStrategy S X P) :
    ∀ (n : ℕ) (h : History S₀ X n),
      trajectoryProb (padDFSM hS D).toDetector A' n (liftHistory hS h) =
        trajectoryProb D.toDetector (restrictAdv hS A') n h
  | 0, h => by
      simp only [trajectoryProb_zero, liftHistory, DFSM.toDetector_init, padDFSM]
      have hiff : Fin.castLE hS (h.2 0) = Fin.castLE hS D.init ↔ h.2 0 = D.init :=
        ⟨fun heq ↦ Fin.castLE_injective hS heq, fun heq ↦ congrArg (Fin.castLE hS) heq⟩
      simp [hiff]
  | n + 1, h => by
      let p := (historySuccEquiv S₀ X n).symm h
      have hp : historySnoc p.1 p.2.1 p.2.2 = h := by
        rw [← historySuccEquiv_apply]
        exact (historySuccEquiv S₀ X n).apply_symm_apply h
      conv_lhs => rw [← hp, liftHistory_historySnoc]
      conv_rhs => rw [← hp]
      rw [trajectoryProb_historySnoc, trajectoryProb_historySnoc,
        trajectoryProb_padDFSM_lift hS D A' n p.1, liftHistory_last]
      simp only [restrictAdv, DFSM.toDetector_trans, padDFSM]
      have hlt : (Fin.castLE hS (p.1.2 (Fin.last n))).1 < S₀ := (p.1.2 (Fin.last n)).2
      simp only [hlt, ↓reduceDIte]
      have hiff : Fin.castLE hS (D.trans (p.1.2 (Fin.last n)) p.2.1) = Fin.castLE hS p.2.2 ↔
          D.trans (p.1.2 (Fin.last n)) p.2.1 = p.2.2 :=
        ⟨fun heq ↦ Fin.castLE_injective hS heq, fun heq ↦ congrArg (Fin.castLE hS) heq⟩
      simp [hiff]

private lemma trajectoryProb_padDFSM_not_mem_range {S₀ S : ℕ} (hS : S₀ ≤ S) {X : Type*}
    (D : DFSM S₀ X) {P : Set (X → ℝ)} (A' : AdvStrategy S X P) :
    ∀ (n : ℕ) (h' : History S X n), h' ∉ Set.range (liftHistory hS (X := X) (n := n)) →
      trajectoryProb (padDFSM hS D).toDetector A' n h' = 0
  | 0, h', hnot => by
      rw [trajectoryProb_zero, DFSM.toDetector_init]
      by_cases hlt : (h'.2 0).1 < S₀
      · exfalso
        refine hnot ⟨(h'.1, fun _ ↦ ⟨(h'.2 0).1, hlt⟩), Prod.ext rfl (funext fun i ↦ ?_)⟩
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        rfl
      · have hne : h'.2 0 ≠ (padDFSM hS D).init := by
          intro heq
          have hv : (h'.2 0).1 = D.init.1 := congrArg Fin.val heq
          omega
        simp [hne]
  | n + 1, h', hnot => by
      let p := (historySuccEquiv S X n).symm h'
      have hp : historySnoc p.1 p.2.1 p.2.2 = h' := by
        rw [← historySuccEquiv_apply]
        exact (historySuccEquiv S X n).apply_symm_apply h'
      rw [← hp, trajectoryProb_historySnoc]
      by_cases hp1 : p.1 ∈ Set.range (liftHistory hS (X := X) (n := n))
      · rcases hp1 with ⟨h₀, hh₀⟩
        have hlt_not : ¬ (p.2.2).1 < S₀ := by
          intro hlt
          refine hnot ⟨historySnoc h₀ p.2.1 ⟨(p.2.2).1, hlt⟩, ?_⟩
          rw [liftHistory_historySnoc, hh₀]
          have hfin : Fin.castLE hS ⟨(p.2.2).1, hlt⟩ = p.2.2 := Fin.ext rfl
          rw [hfin, hp]
        rw [← hh₀, liftHistory_last, DFSM.toDetector_trans, padDFSM]
        have hlt_last : (Fin.castLE hS (h₀.2 (Fin.last n))).1 < S₀ := (h₀.2 (Fin.last n)).2
        simp only [hlt_last, ↓reduceDIte]
        have hne : Fin.castLE hS (D.trans (h₀.2 (Fin.last n)) p.2.1) ≠ p.2.2 := by
          intro heq
          have hv : (D.trans (h₀.2 (Fin.last n)) p.2.1).1 = (p.2.2).1 := congrArg Fin.val heq
          have hlt2 := (D.trans (h₀.2 (Fin.last n)) p.2.1).2
          omega
        simp [hne]
      · rw [trajectoryProb_padDFSM_not_mem_range hS D A' n p.1 hp1]
        simp

private lemma stepErrorProb_padDFSM {S₀ S : ℕ} (hS : S₀ ≤ S) {X : Type*} [Fintype X]
    (D : DFSM S₀ X) {P : Set (X → ℝ)} (A' : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    stepErrorProb (padDFSM hS D).toDetector A' hyp n =
      stepErrorProb D.toDetector (restrictAdv hS A') hyp n := by
  have hrewrite : ∀ {T : ℕ} (M : Detector T X) (A : AdvStrategy T X P),
      stepErrorProb M A hyp n =
        ∑ h : History T X n, if M.decide (h.2 (Fin.last n)) ≠ hyp then trajectoryProb M A n h
          else 0 := by
    intro T M A
    rw [stepErrorProb_def]
    simp_rw [stateProb_def]
    have hswap : ∀ s : Fin T,
        (if M.decide s ≠ hyp then
          ∑ h : History T X n, if h.2 (Fin.last n) = s then trajectoryProb M A n h else 0
        else 0) = ∑ h : History T X n,
          if h.2 (Fin.last n) = s then
            if M.decide s ≠ hyp then trajectoryProb M A n h else 0
          else 0 := fun s ↦ by by_cases hs : M.decide s ≠ hyp <;> simp [hs]
    simp_rw [hswap]
    rw [sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [hrewrite, hrewrite]
  let emb : History S₀ X n ↪ History S X n :=
    ⟨liftHistory hS, liftHistory_injective hS⟩
  let img : Finset (History S X n) := Finset.univ.map emb
  have hzero : ∀ h' ∈ (Finset.univ : Finset (History S X n)), h' ∉ img →
      (if (padDFSM hS D).toDetector.decide (h'.2 (Fin.last n)) ≠ hyp then
        trajectoryProb (padDFSM hS D).toDetector A' n h' else 0) = 0 := by
    intro h' _ hnot
    have hnot_range : h' ∉ Set.range (liftHistory hS (X := X) (n := n)) := by
      rintro ⟨h, rfl⟩
      exact hnot (Finset.mem_map.mpr ⟨h, mem_univ h, rfl⟩)
    rw [trajectoryProb_padDFSM_not_mem_range hS D A' n h' hnot_range]
    split_ifs <;> rfl
  rw [← Finset.sum_subset (Finset.subset_univ img) hzero, Finset.sum_map]
  refine sum_congr rfl fun h _ ↦ ?_
  have hdec : (padDFSM hS D).toDetector.decide ((liftHistory hS h).2 (Fin.last n)) =
      D.toDetector.decide (h.2 (Fin.last n)) := by
    rw [liftHistory_last]
    simp only [DFSM.toDetector_decide, padDFSM]
    have hlt : (Fin.castLE hS (h.2 (Fin.last n))).1 < S₀ := (h.2 (Fin.last n)).2
    simp only [hlt, ↓reduceDIte]
    rfl
  change (if (padDFSM hS D).toDetector.decide ((liftHistory hS h).2 (Fin.last n)) ≠ hyp then
      trajectoryProb (padDFSM hS D).toDetector A' n (liftHistory hS h) else 0) = _
  rw [hdec, trajectoryProb_padDFSM_lift]

/-- Deterministic minimax risk is non-increasing in the number of states `S`: for `0 < S₀ ≤ S`,
`detMinimaxRisk P0 P1 S ≤ detMinimaxRisk P0 P1 S₀`. -/
theorem detMinimaxRisk_antitone {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty)
    (hP0 : P0 ⊆ probSimplex X) (hP1 : P1 ⊆ probSimplex X)
    {S₀ S : ℕ} (hS₀ : 0 < S₀) (hle : S₀ ≤ S) :
    detMinimaxRisk P0 P1 S ≤ detMinimaxRisk P0 P1 S₀ := by
  refine le_detMinimaxRisk hS₀ fun D ↦ ?_
  refine (detMinimaxRisk_le hP0_ne hP1_ne hP0 hP1 (padDFSM hle D)).trans ?_
  refine detectorRisk_le (padDFSM hle D).toDetector hP0_ne hP1_ne fun A0 A1 ↦ ?_
  have hces0 : (fun n ↦ cesaroErrorProb (padDFSM hle D).toDetector A0 0 n) =
      fun n ↦ cesaroErrorProb D.toDetector (restrictAdv hle A0) 0 n := by
    ext n; simp [cesaroErrorProb_def, stepErrorProb_padDFSM]
  have hces1 : (fun n ↦ cesaroErrorProb (padDFSM hle D).toDetector A1 1 n) =
      fun n ↦ cesaroErrorProb D.toDetector (restrictAdv hle A1) 1 n := by
    ext n; simp [cesaroErrorProb_def, stepErrorProb_padDFSM]
  have h_eq : asymptoticErrorProb (padDFSM hle D).toDetector A0 A1 =
      asymptoticErrorProb D.toDetector (restrictAdv hle A0) (restrictAdv hle A1) := by
    simp only [asymptoticErrorProb_def, branchAsymptoticError_def, hces0, hces1]
  rw [h_eq]
  exact le_detectorRisk D.toDetector hP0 hP1 (restrictAdv hle A0) (restrictAdv hle A1)

private def liftAdv {S : ℕ} {X : Type*} {P Q : Set (X → ℝ)} (hPQ : P ⊆ Q)
    (A : AdvStrategy S X P) : AdvStrategy S X Q where
  chooseDist n h := A.chooseDist n h
  chooseDist_mem n h := hPQ (A.chooseDist_mem n h)

private lemma trajectoryProb_liftAdv {S : ℕ} {X : Type*} (D : Detector S X) {P Q : Set (X → ℝ)}
    (hPQ : P ⊆ Q) (A : AdvStrategy S X P) :
    ∀ (n : ℕ) (h : History S X n),
      trajectoryProb D (liftAdv hPQ A) n h = trajectoryProb D A n h
  | 0, _ => by simp [trajectoryProb_zero]
  | n + 1, h => by
      rw [trajectoryProb_succ, trajectoryProb_succ,
        trajectoryProb_liftAdv D hPQ A n (historyInit h)]
      rfl

/-- Deterministic minimax risk is monotone in hypothesis sets: enlarging `P₀ ⊆ Q₀` and `P₁ ⊆ Q₁`
can only increase `detMinimaxRisk`. -/
theorem detMinimaxRisk_mono_sets {X : Type*} [Fintype X] {P0 P1 Q0 Q1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty) (hP0Q0 : P0 ⊆ Q0) (hP1Q1 : P1 ⊆ Q1)
    (hQ0 : Q0 ⊆ probSimplex X) (hQ1 : Q1 ⊆ probSimplex X) {S : ℕ} (hS : 0 < S) :
    detMinimaxRisk P0 P1 S ≤ detMinimaxRisk Q0 Q1 S := by
  refine le_detMinimaxRisk hS fun D ↦ ?_
  refine (detMinimaxRisk_le hP0_ne hP1_ne (hP0Q0.trans hQ0) (hP1Q1.trans hQ1) D).trans ?_
  refine detectorRisk_le D.toDetector hP0_ne hP1_ne fun A0 A1 ↦ ?_
  have hces0 : (fun n ↦ cesaroErrorProb D.toDetector A0 0 n) =
      fun n ↦ cesaroErrorProb D.toDetector (liftAdv hP0Q0 A0) 0 n := by
    ext n; simp [cesaroErrorProb_def, stepErrorProb_def, stateProb_def, trajectoryProb_liftAdv]
  have hces1 : (fun n ↦ cesaroErrorProb D.toDetector A1 1 n) =
      fun n ↦ cesaroErrorProb D.toDetector (liftAdv hP1Q1 A1) 1 n := by
    ext n; simp [cesaroErrorProb_def, stepErrorProb_def, stateProb_def, trajectoryProb_liftAdv]
  have h_eq : asymptoticErrorProb D.toDetector A0 A1 =
      asymptoticErrorProb D.toDetector (liftAdv hP0Q0 A0) (liftAdv hP1Q1 A1) := by
    simp only [asymptoticErrorProb_def, branchAsymptoticError_def, hces0, hces1]
  rw [h_eq]
  exact le_detectorRisk D.toDetector hQ0 hQ1 (liftAdv hP0Q0 A0) (liftAdv hP1Q1 A1)

/-- Extended-real deterministic error exponent
`Γ_det(P₀, P₁) = liminf_{S → ∞} -(1 / S) log P_{e,det}^*(S)` in `EReal`. -/
noncomputable def detErrorExponent {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) : EReal :=
  Filter.liminf (fun S : ℕ ↦
    -(((S : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (detMinimaxRisk P0 P1 S))) atTop

theorem detErrorExponent_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) :
    detErrorExponent P0 P1 =
      Filter.liminf (fun S : ℕ ↦
        -(((S : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (detMinimaxRisk P0 P1 S)))
        atTop := by rfl

/-- Real-valued deterministic error exponent
`liminf_{S → ∞} -(1 / S) log P_{e,det}^*(S)`. -/
noncomputable def realDetErrorExponent {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) : ℝ :=
  Filter.liminf (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S)) atTop

theorem realDetErrorExponent_def {X : Type*} [Fintype X] (P0 P1 : Set (X → ℝ)) :
    realDetErrorExponent P0 P1 =
      Filter.liminf (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S)) atTop := by
  rfl

/-- An eventual upper bound on `-(1 / S) * Real.log (detMinimaxRisk P0 P1 S)` in `ℝ` yields an
`EReal` upper bound on `detErrorExponent P0 P1` whenever `0 < detMinimaxRisk P0 P1 S` eventually. -/
theorem detErrorExponent_le_of_eventually_le {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {L : ℝ} (hpos : ∀ᶠ S : ℕ in atTop, 0 < detMinimaxRisk P0 P1 S)
    (hle : ∀ᶠ S : ℕ in atTop, -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S) ≤ L) :
    detErrorExponent P0 P1 ≤ (L : EReal) := by
  rw [detErrorExponent_def]
  have hev : ∀ᶠ S : ℕ in atTop,
      -(((S : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (detMinimaxRisk P0 P1 S)) ≤
        (L : EReal) := by
    filter_upwards [hpos, hle] with S hS_pos hS_le
    rw [ENNReal.log_ofReal_of_pos hS_pos, ← EReal.coe_neg, ← EReal.coe_mul, ← one_div]
    exact EReal.coe_le_coe_iff.mpr hS_le
  exact Filter.liminf_le_of_frequently_le hev.frequently

/-- Deterministic error exponent is antitone with respect to enlarging hypothesis sets. -/
theorem detErrorExponent_anti_sets {X : Type*} [Fintype X] {P0 P1 Q0 Q1 : Set (X → ℝ)}
    (hP0_ne : P0.Nonempty) (hP1_ne : P1.Nonempty) (hP0Q0 : P0 ⊆ Q0) (hP1Q1 : P1 ⊆ Q1)
    (hQ0 : Q0 ⊆ probSimplex X) (hQ1 : Q1 ⊆ probSimplex X) :
    detErrorExponent Q0 Q1 ≤ detErrorExponent P0 P1 := by
  rw [detErrorExponent_def, detErrorExponent_def]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with S hS
  have hrisk_le := detMinimaxRisk_mono_sets hP0_ne hP1_ne hP0Q0 hP1Q1 hQ0 hQ1 hS
  have hlog : ENNReal.log (ENNReal.ofReal (detMinimaxRisk P0 P1 S)) ≤
      ENNReal.log (ENNReal.ofReal (detMinimaxRisk Q0 Q1 S)) :=
    ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hrisk_le)
  have hinv_nn : (0 : EReal) ≤ (((S : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by positivity)
  rw [EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hlog hinv_nn

/-! ### Section 2: Bernoulli Distributions and Composite Interval Hypothesis Sets -/

/-- The Bernoulli(`r`) probability mass function on `Fin 2`: `0 ↦ 1 - r`, `1 ↦ r`. -/
def berDist (r : ℝ) : Fin 2 → ℝ := ![1 - r, r]

theorem berDist_def (r : ℝ) : berDist r = ![1 - r, r] := by rfl

@[simp]
theorem berDist_apply_zero (r : ℝ) : berDist r 0 = 1 - r := by rfl

@[simp]
theorem berDist_apply_one (r : ℝ) : berDist r 1 = r := by rfl

/-- `berDist r` is a probability distribution whenever `r ∈ [0, 1]`. -/
theorem isProbDist_berDist {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : IsProbDist (berDist r) :=
  isProbDist_iff.mpr
    ⟨fun x ↦ by fin_cases x <;> simp <;> linarith, by rw [Fin.sum_univ_two]; simp⟩

/-- Every singleton `{berDist r}` with `r ∈ [0, 1]` is a valid hypothesis set. -/
theorem isHypothesisSet_singleton_berDist {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsHypothesisSet ({berDist r} : Set (Fin 2 → ℝ)) :=
  isHypothesisSet_singleton (isProbDist_berDist hr0 hr1)

/-- Composite null Bernoulli interval `𝒫₀ = {Ber(p') : 0 ≤ p' ≤ p}`. -/
def berIntervalP0 (p : ℝ) : Set (Fin 2 → ℝ) := berDist '' Set.Icc 0 p

theorem berIntervalP0_def (p : ℝ) : berIntervalP0 p = berDist '' Set.Icc 0 p := by rfl

/-- Composite alternative Bernoulli interval `𝒫₁ = {Ber(q') : q ≤ q' ≤ 1}`. -/
def berIntervalP1 (q : ℝ) : Set (Fin 2 → ℝ) := berDist '' Set.Icc q 1

theorem berIntervalP1_def (q : ℝ) : berIntervalP1 q = berDist '' Set.Icc q 1 := by rfl

/-- `berDist p ∈ berIntervalP0 p` whenever `0 ≤ p`. -/
theorem berDist_mem_berIntervalP0 {p : ℝ} (hp : 0 ≤ p) : berDist p ∈ berIntervalP0 p :=
  ⟨p, ⟨hp, le_rfl⟩, rfl⟩

/-- `berDist q ∈ berIntervalP1 q` whenever `q ≤ 1`. -/
theorem berDist_mem_berIntervalP1 {q : ℝ} (hq : q ≤ 1) : berDist q ∈ berIntervalP1 q :=
  ⟨q, ⟨le_rfl, hq⟩, rfl⟩

private lemma continuous_berDist : Continuous berDist := by
  refine continuous_pi fun x ↦ ?_
  fin_cases x
  · exact (continuous_const.sub continuous_id : Continuous fun r : ℝ ↦ 1 - r)
  · exact continuous_id

private lemma berDist_add_smul (a b r₁ r₂ : ℝ) (hab : a + b = 1) :
    a • berDist r₁ + b • berDist r₂ = berDist (a * r₁ + b * r₂) := by
  ext x
  fin_cases x
  · simp [berDist]; linarith
  · simp [berDist]

/-- `berIntervalP0 p` is a valid hypothesis set whenever `p ∈ [0, 1]`. -/
theorem isHypothesisSet_berIntervalP0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsHypothesisSet (berIntervalP0 p) := by
  rw [isHypothesisSet_iff]
  refine ⟨⟨berDist p, berDist_mem_berIntervalP0 hp0⟩,
    (isCompact_Icc.image continuous_berDist).isClosed, ?_, ?_⟩
  · rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ a b ha hb hab
    refine ⟨a * r₁ + b * r₂, ⟨by nlinarith [hr₁.1, hr₂.1], by nlinarith [hr₁.2, hr₂.2]⟩, ?_⟩
    exact (berDist_add_smul a b r₁ r₂ hab).symm
  · rintro _ ⟨r, hr, rfl⟩
    exact isProbDist_berDist hr.1 (hr.2.trans hp1)

/-- `berIntervalP1 q` is a valid hypothesis set whenever `q ∈ [0, 1]`. -/
theorem isHypothesisSet_berIntervalP1 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsHypothesisSet (berIntervalP1 q) := by
  rw [isHypothesisSet_iff]
  refine ⟨⟨berDist q, berDist_mem_berIntervalP1 hq1⟩,
    (isCompact_Icc.image continuous_berDist).isClosed, ?_, ?_⟩
  · rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ a b ha hb hab
    refine ⟨a * r₁ + b * r₂, ⟨by nlinarith [hr₁.1, hr₂.1], by nlinarith [hr₁.2, hr₂.2]⟩, ?_⟩
    exact (berDist_add_smul a b r₁ r₂ hab).symm
  · rintro _ ⟨r, hr, rfl⟩
    exact isProbDist_berDist (hq0.trans hr.1) hr.2

/-- When `0 < p < 1`, `0 < q < 1`, `berDist p ∈ P₀`, `berDist q ∈ P₁`, and `P₀, P₁ ⊆ Δ(Fin 2)`,
the deterministic minimax risk `detMinimaxRisk P0 P1 S` is strictly positive for every `S > 0`. -/
theorem detMinimaxRisk_pos_ber {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {P0 P1 : Set (Fin 2 → ℝ)} (hp_mem : berDist p ∈ P0) (hq_mem : berDist q ∈ P1)
    (hP0 : P0 ⊆ probSimplex (Fin 2)) (hP1 : P1 ⊆ probSimplex (Fin 2)) {S : ℕ} (hS : 0 < S) :
    0 < detMinimaxRisk P0 P1 S := by
  have hfin : gammaHC (berDist p) (berDist q) ≠ ⊤ := by
    have hsup1 : (⨆ x : Fin 2, extLikelihoodRatio (berDist p) (berDist q) x) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max (q / p) ((1 - q) / (1 - p))))
        ENNReal.ofReal_ne_top (iSup_le fun x ↦ ?_)
      fin_cases x
      · rw [extLikelihoodRatio_eq_ofReal_div (by simp; linarith)]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      · rw [extLikelihoodRatio_eq_ofReal_div (by simp; linarith)]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hsup2 : (⨆ x : Fin 2, extLikelihoodRatio (berDist q) (berDist p) x) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max (p / q) ((1 - p) / (1 - q))))
        ENNReal.ofReal_ne_top (iSup_le fun x ↦ ?_)
      fin_cases x
      · rw [extLikelihoodRatio_eq_ofReal_div (by simp; linarith)]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      · rw [extLikelihoodRatio_eq_ofReal_div (by simp; linarith)]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    rw [gammaHC_def]
    exact ENNReal.mul_ne_top hsup1 hsup2
  have hc_pos :
      0 < ((1 + (gammaHC (berDist p) (berDist q)) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal := by
    rw [inv_one_add_rpow_toReal_eq_sqrt hfin S]
    positivity
  refine lt_of_lt_of_le hc_pos ?_
  refine le_detMinimaxRisk hS fun D ↦ ?_
  exact hellmanCover_converse_detectorRisk D.toDetector hP0 hP1 hp_mem hq_mem

/-! ### Section 3: Monotone Deterministic FSMs -/

/-- A deterministic FSM `D : DFSM S (Fin 2)` is monotone if `D.trans s x` is non-decreasing in
both the state `s : Fin S` and the observation `x : Fin 2`, and `D.decide : Fin S → Fin 2` is
non-decreasing in `s`. -/
structure IsMonotoneDFSM {S : ℕ} (D : DFSM S (Fin 2)) : Prop where
  /-- Transitions are non-decreasing in the current state `s`. -/
  trans_mono_state : ∀ {s s' : Fin S}, s ≤ s' → ∀ x : Fin 2, D.trans s x ≤ D.trans s' x
  /-- Transitions are non-decreasing in the binary observation (`0 ≤ 1`). -/
  trans_mono_input : ∀ s : Fin S, D.trans s 0 ≤ D.trans s 1
  /-- Decision rule `Ĥ` is non-decreasing in the state `s`. -/
  decide_mono : ∀ {s s' : Fin S}, s ≤ s' → D.decide s ≤ D.decide s'

/-- Joint monotonicity of transitions (`s ≤ s' → x ≤ y → D.trans s x ≤ D.trans s' y`). -/
theorem IsMonotoneDFSM.trans_mono {S : ℕ} {D : DFSM S (Fin 2)} (hD : IsMonotoneDFSM D)
    {s s' : Fin S} {x y : Fin 2} (hs : s ≤ s') (hxy : x ≤ y) : D.trans s x ≤ D.trans s' y := by
  fin_cases x <;> fin_cases y
  · exact hD.trans_mono_state hs 0
  · exact (hD.trans_mono_state hs 0).trans (hD.trans_mono_input s')
  · exact absurd hxy (by decide)
  · exact hD.trans_mono_state hs 1

end Papers.arxiv_2605_12063

end

