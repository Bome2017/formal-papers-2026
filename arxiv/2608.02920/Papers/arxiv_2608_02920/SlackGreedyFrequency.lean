module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02920.SlackGreedy
public import Papers.arxiv_2608_02920.ProbTools
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Procedure `Slack_Greedy`: Proposal Filtration, Frequency Cap, and Expected Load (Section 4.3)

This module formalizes Section 4.3 of Amit Nir and David Peleg, *"Diameter-Free Distributed
Frequency Control for Graph Coloring in the CONGEST Model"* (`arXiv:2608.02920`):

* The lexicographic `nT`-trial `seqProcess` exposing individual vertex proposals in Algorithm 2
  and its exact distributional equivalence with `slackGreedyChain`.
* **Lemma 4.3 (`lem:slack-greedy-frequency`)**: simultaneous upper cap `Ψ_{p, χ}` on every color
  frequency with probability at least `1 - n^{-(λ + 3)}`, proved via Fact 2.3
  (`seqProcess_adaptive_bernoulli_bernstein`).
* **Remark 4.4 (`rem:budget`)**: exact expectation bound `E[Z_i] ≤ 2 n / (χ - Δ)` on total
  proposals of any fixed color `i`, independent of `T`.

## Main definitions

* `Papers.arxiv_2608_02920.slackHistoryState`: partial coloring after `t` completed iterations
  reconstructed from a lexicographic proposal history.
* `Papers.arxiv_2608_02920.slackSeqStep`: one trial step of the lexicographic `nT`-trial
  proposal process.
* `Papers.arxiv_2608_02920.slackProposalCount`: total proposal count `Z_i(h)` of color `i`.

## Main results

* `Papers.arxiv_2608_02920.seqProcess_slackSeq_map_state_eq`: law equivalence between `t * n`
  steps of `seqProcess (slackSeqStep ...)` and `t` iterations of `slackGreedyChain`.
* `Papers.arxiv_2608_02920.partialColorFreq_le_slackProposalCount`: deterministic dominance
  `freq(i) ≤ Z_i`.
* `Papers.arxiv_2608_02920.slack_greedy_frequency`: **Lemma 4.3** (`lem:slack-greedy-frequency`).
* `Papers.arxiv_2608_02920.slack_greedy_expected_proposals_le`: **Remark 4.4** (`rem:budget`).
-/

public section

namespace Papers.arxiv_2608_02920

open scoped ENNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

/-! ### Lexicographic `nT`-Trial `seqProcess` Equivalence -/

/-- Partial coloring reconstructed after `t` completed iterations from a lexicographic proposal
history `h : Fin N → Option (Fin χ)` of length `N ≥ t * n`. -/
def slackHistoryState {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin (Fintype.card V) ≃ V) :
    (t : ℕ) → {N : ℕ} → (t * Fintype.card V ≤ N) → (Fin N → Option (Fin χ)) →
      (V → Option (Fin χ))
  | 0, _, _, _ => fun _ => none
  | t + 1, _, hle, h =>
    let φ := slackHistoryState G e t (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ t)) hle) h
    let prop : V → Option (Fin χ) := fun v =>
      h ⟨t * Fintype.card V + (e.symm v).val,
        lt_of_lt_of_le (by
          have hv := (e.symm v).isLt
          have hmul : (t + 1) * Fintype.card V = t * Fintype.card V + Fintype.card V :=
            Nat.succ_mul t (Fintype.card V)
          omega) hle⟩
    slackGreedyAccept G φ prop

/-- `slackHistoryState` depends only on the prefix of length `t * n`. -/
theorem slackHistoryState_congr {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Fin (Fintype.card V) ≃ V) :
    ∀ (t : ℕ) {N₁ N₂ : ℕ} (h₁ : t * Fintype.card V ≤ N₁) (h₂ : t * Fintype.card V ≤ N₂)
      (f₁ : Fin N₁ → Option (Fin χ)) (f₂ : Fin N₂ → Option (Fin χ)),
      (∀ (j : ℕ) (hj₁ : j < N₁) (hj₂ : j < N₂),
        j < t * Fintype.card V → f₁ ⟨j, hj₁⟩ = f₂ ⟨j, hj₂⟩) →
      slackHistoryState G e t h₁ f₁ = slackHistoryState G e t h₂ f₂ := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ t ih =>
    intro N₁ N₂ h₁ h₂ f₁ f₂ heq
    simp only [slackHistoryState]
    have hmul : (t + 1) * Fintype.card V = t * Fintype.card V + Fintype.card V :=
      Nat.succ_mul t (Fintype.card V)
    have hprev : slackHistoryState G e t
          (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ t)) h₁) f₁ =
        slackHistoryState G e t
          (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ t)) h₂) f₂ :=
      ih _ _ f₁ f₂ fun j hj₁ hj₂ hlt => heq j hj₁ hj₂ (by omega)
    have hprop : (fun v : V => f₁ ⟨t * Fintype.card V + (e.symm v).val,
          lt_of_lt_of_le (by have hv := (e.symm v).isLt; omega) h₁⟩) =
        (fun v : V => f₂ ⟨t * Fintype.card V + (e.symm v).val,
          lt_of_lt_of_le (by have hv := (e.symm v).isLt; omega) h₂⟩) := by
      funext v
      exact heq (t * Fintype.card V + (e.symm v).val) _ _ (by have hv := (e.symm v).isLt; omega)
    rw [hprev, hprop]

/-- One trial step of the lexicographic `n * T`-trial `seqProcess` (proof of Lemma 4.3):
at trial index `j`, letting `t = j / n` and `k = j % n`, expose vertex `e ⟨k, _⟩`'s fresh
proposal drawn from `slackVertexProp` under the partial coloring `φ_t` at the start of
iteration `t`. -/
noncomputable def slackSeqStep {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : ℕ) (hχ : G.maxDegree < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 0 < Fintype.card V) (e : Fin (Fintype.card V) ≃ V)
    (j : ℕ) (h : Fin j → Option (Fin χ)) : PMF (Option (Fin χ)) :=
  let φ := slackHistoryState G e (j / Fintype.card V) (Nat.div_mul_le_self j (Fintype.card V)) h
  slackVertexProp G χ hχ p hp0 hp1 φ (e ⟨j % Fintype.card V, Nat.mod_lt j hn⟩)

/-- Index partition `Fin (t * n) ⊕ V ≃ Fin ((t + 1) * n)` separating the first `t` iterations
from iteration `t`. -/
private def slackIdxEquiv {V : Type*} [Fintype V] (e : Fin (Fintype.card V) ≃ V) (t : ℕ) :
    Fin (t * Fintype.card V) ⊕ V ≃ Fin ((t + 1) * Fintype.card V) where
  toFun s := match s with
    | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right _ (Nat.le_succ t))⟩
    | Sum.inr v => ⟨t * Fintype.card V + (e.symm v).val, by
        have hv := (e.symm v).isLt
        have hmul : (t + 1) * Fintype.card V = t * Fintype.card V + Fintype.card V :=
          Nat.succ_mul t (Fintype.card V)
        omega⟩
  invFun i :=
    if hi : i.val < t * Fintype.card V then Sum.inl ⟨i.val, hi⟩
    else Sum.inr (e ⟨i.val - t * Fintype.card V, by
      have hi_lt := i.isLt
      have hmul : (t + 1) * Fintype.card V = t * Fintype.card V + Fintype.card V :=
        Nat.succ_mul t (Fintype.card V)
      omega⟩)
  left_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr v =>
      have hnot : ¬ (t * Fintype.card V + (e.symm v).val < t * Fintype.card V) := by omega
      simp [hnot]
  right_inv i := by
    by_cases hi : i.val < t * Fintype.card V
    · simp [hi]
    · simp only [dite_eq_right hi, Equiv.symm_apply_apply]
      ext; dsimp only; omega

/-- Trajectory split `(Fin ((t + 1) * n) → Option (Fin χ)) ≃ (Fin (t * n) → _) × (V → _)`
separating the prefix of `t` iterations from iteration `t`'s proposal vector. -/
private def slackSplitEquiv {V : Type*} [Fintype V] {χ : ℕ} (e : Fin (Fintype.card V) ≃ V)
    (t : ℕ) :
    (Fin ((t + 1) * Fintype.card V) → Option (Fin χ)) ≃
      (Fin (t * Fintype.card V) → Option (Fin χ)) × (V → Option (Fin χ)) where
  toFun h :=
    (fun i => h (slackIdxEquiv e t (Sum.inl i)),
     fun v => h (slackIdxEquiv e t (Sum.inr v)))
  invFun pair i :=
    match slackIdxEquiv e t |>.symm i with
    | Sum.inl j => pair.1 j
    | Sum.inr v => pair.2 v
  left_inv h := by
    funext i
    dsimp only
    cases hs : (slackIdxEquiv e t).symm i with
    | inl j =>
      have hi : slackIdxEquiv e t (Sum.inl j) = i := by rw [← hs, Equiv.apply_symm_apply]
      dsimp only; rw [hi]
    | inr v =>
      have hi : slackIdxEquiv e t (Sum.inr v) = i := by rw [← hs, Equiv.apply_symm_apply]
      dsimp only; rw [hi]
  right_inv := fun ⟨h1, prop⟩ => by
    apply Prod.ext
    · funext i; simp
    · funext v; simp

/-- One-iteration distributional factorization of `seqProcess (slackSeqStep ...)`: splitting
length `(t + 1) * n` into the length-`t * n` prefix and iteration `t`'s proposals produces the
prefix law followed by independent vertex proposals from `slackVertexProp`. -/
private theorem seqProcess_slackSeq_split {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 0 < Fintype.card V) (e : Fin (Fintype.card V) ≃ V) (t : ℕ) :
    let step := slackSeqStep G χ hχ p hp0 hp1 hn e
    (seqProcess step ((t + 1) * Fintype.card V)).map (slackSplitEquiv e t) =
      (seqProcess step (t * Fintype.card V)).bind fun h1 =>
        (pi fun v : V => slackVertexProp G χ hχ p hp0 hp1
          (slackHistoryState G e t le_rfl h1) v).map (h1, ·) := by
  classical
  intro step
  ext ⟨h1, prop⟩
  rw [PMF.map_apply, tsum_eq_single ((slackSplitEquiv e t).symm (h1, prop))]
  · rw [Equiv.apply_symm_apply, ite_eq_left rfl, PMF.bind_apply, tsum_eq_single h1]
    · rw [PMF.map_apply, tsum_eq_single prop]
      · rw [ite_eq_left rfl, seqProcess_apply, seqProcess_apply, pi_apply]
        set h := (slackSplitEquiv e t).symm (h1, prop)
        rw [← Fintype.prod_equiv (slackIdxEquiv e t) _ _ (fun _ => rfl), Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hval : h (slackIdxEquiv e t (Sum.inl i)) = h1 i := by
            simp [h, slackSplitEquiv]
          have hpref : (fun j : Fin i.val =>
                h (Fin.castLT j (lt_trans j.isLt (slackIdxEquiv e t (Sum.inl i)).isLt))) =
              (fun j : Fin i.val => h1 (Fin.castLT j (lt_trans j.isLt i.isLt))) := by
            funext j
            have hlt : j.val < t * Fintype.card V := lt_trans j.isLt i.isLt
            have hcast : Fin.castLT j (lt_trans j.isLt (slackIdxEquiv e t (Sum.inl i)).isLt) =
                slackIdxEquiv e t (Sum.inl (Fin.castLT j hlt)) := by
              ext; rfl
            rw [hcast]
            simp [h, slackSplitEquiv]
          have hval_idx : (slackIdxEquiv e t (Sum.inl i)).val = i.val := rfl
          rw [hval]
          change step i.val (fun j : Fin i.val =>
              h (Fin.castLT j (lt_trans j.isLt (slackIdxEquiv e t (Sum.inl i)).isLt))) (h1 i) =
            step i.val (fun j : Fin i.val => h1 (Fin.castLT j (lt_trans j.isLt i.isLt))) (h1 i)
          rw [hpref]
        · refine Finset.prod_congr rfl fun v _ => ?_
          have hval : h (slackIdxEquiv e t (Sum.inr v)) = prop v := by
            simp [h, slackSplitEquiv]
          have hdiv : (t * Fintype.card V + (e.symm v).val) / Fintype.card V = t := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn,
              Nat.div_eq_of_lt (e.symm v).isLt, zero_add]
          have hmod : (t * Fintype.card V + (e.symm v).val) % Fintype.card V = (e.symm v).val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e.symm v).isLt]
          rw [hval]
          have hlt_idx : t * Fintype.card V + (e.symm v).val < (t + 1) * Fintype.card V := by
            have hv := (e.symm v).isLt
            have hmul : (t + 1) * Fintype.card V = t * Fintype.card V + Fintype.card V :=
              Nat.succ_mul t (Fintype.card V)
            omega
          change slackVertexProp G χ hχ p hp0 hp1
              (slackHistoryState G e
                ((t * Fintype.card V + (e.symm v).val) / Fintype.card V)
                (Nat.div_mul_le_self _ (Fintype.card V))
                (fun j : Fin (t * Fintype.card V + (e.symm v).val) =>
                  h (Fin.castLT j (lt_trans j.isLt hlt_idx))))
              (e ⟨(t * Fintype.card V + (e.symm v).val) % Fintype.card V, Nat.mod_lt _ hn⟩)
              (prop v) = _
          have hstate_eq : slackHistoryState G e
                ((t * Fintype.card V + (e.symm v).val) / Fintype.card V)
                (Nat.div_mul_le_self _ (Fintype.card V))
                (fun j : Fin (t * Fintype.card V + (e.symm v).val) =>
                  h (Fin.castLT j (lt_trans j.isLt hlt_idx))) =
              slackHistoryState G e t le_rfl h1 := by
            have hcast : ∀ (m : ℕ) (hm : m = t)
                (hle : m * Fintype.card V ≤ t * Fintype.card V + (e.symm v).val),
                slackHistoryState G e m hle
                  (fun j : Fin (t * Fintype.card V + (e.symm v).val) =>
                    h (Fin.castLT j (lt_trans j.isLt hlt_idx))) =
                slackHistoryState G e t le_rfl h1 := by
              intro m hm hle
              subst hm
              refine slackHistoryState_congr G e m hle le_rfl _ h1 fun j hj₁ hj₂ hlt => ?_
              have heq_idx : Fin.castLT (⟨j, hj₁⟩ : Fin _) (lt_trans hj₁ hlt_idx) =
                  slackIdxEquiv e m (Sum.inl ⟨j, hlt⟩) := by
                ext; rfl
              rw [heq_idx]
              simp [h, slackSplitEquiv]
            exact hcast _ hdiv _
          have hv_eq : e ⟨(t * Fintype.card V + (e.symm v).val) % Fintype.card V,
              Nat.mod_lt _ hn⟩ = v := by
            have hfin : (⟨(t * Fintype.card V + (e.symm v).val) % Fintype.card V,
                Nat.mod_lt _ hn⟩ : Fin (Fintype.card V)) = e.symm v := Fin.ext hmod
            rw [hfin, Equiv.apply_symm_apply]
          rw [hstate_eq, hv_eq]
      · intro prop' hne; simp [hne.symm]
    · intro h1' hne
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro prop'; simp [hne.symm]
  · intro h' hne
    rw [ite_eq_right]
    intro heq
    apply hne
    have hsymm := congrArg (slackSplitEquiv e t).symm heq
    simpa using hsymm.symm

/-- Exact law equivalence between `t` iterations of `slackGreedyChain` and the final state
extracted from `t * n` steps of `seqProcess (slackSeqStep ...)`. -/
theorem seqProcess_slackSeq_map_state_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 0 < Fintype.card V) (e : Fin (Fintype.card V) ≃ V) (t : ℕ) :
    (seqProcess (slackSeqStep G χ hχ p hp0 hp1 hn e) (t * Fintype.card V)).map
        (slackHistoryState G e t le_rfl) =
      ((slackGreedyChain G χ hχ p hp0 hp1 ^ t) (fun _ => none)) := by
  classical
  induction t with
  | zero =>
    rw [pow_zero]
    have hconst : @slackHistoryState V _ χ G _ e 0 (0 * Fintype.card V) le_rfl =
        fun _ => fun _ => none := rfl
    rw [hconst]
    exact PMF.map_const _ _
  | succ t ih =>
    rw [pow_succ_apply, ← ih, PMF.bind_map]
    have hcomp_eq : slackHistoryState G e (t + 1) le_rfl =
        (fun pair : (Fin (t * Fintype.card V) → Option (Fin χ)) × (V → Option (Fin χ)) =>
          slackGreedyAccept G (slackHistoryState G e t le_rfl pair.1) pair.2) ∘
          slackSplitEquiv e t := by
      funext h
      simp only [Function.comp_def, slackHistoryState, slackSplitEquiv, slackIdxEquiv]
      congr 1
      exact slackHistoryState_congr G e t _ le_rfl h _ fun j _ _ _ => rfl
    rw [hcomp_eq, ← PMF.map_comp, seqProcess_slackSeq_split G χ hχ p hp0 hp1 hn e t, PMF.map_bind]
    congr 1
    funext h1
    dsimp only [Function.comp_def]
    rw [slackGreedyChain_step_eq, PMF.map_comp]
    rfl

/-! ### Proposal Count, Lemma 4.3 (`lem:slack-greedy-frequency`), and Remark 4.4 (`rem:budget`) -/

/-- Total number `Z_i(h)` of proposals of color `i` (including rejected proposals) across all
`N` trials of the lexicographic `seqProcess`. -/
noncomputable def slackProposalCount {χ : ℕ} (N : ℕ) (i : Fin χ)
    (h : Fin N → Option (Fin χ)) : ℝ :=
  seqEventCount (fun _ _ => {some i}) N h

/-- Finite-sum formula for `slackProposalCount N i h`. -/
theorem slackProposalCount_eq_sum {χ : ℕ} (N : ℕ) (i : Fin χ)
    (h : Fin N → Option (Fin χ)) :
    slackProposalCount N i h = ∑ j : Fin N, if h j = some i then (1 : ℝ) else 0 := by
  classical
  rw [slackProposalCount, seqEventCount_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : h j = some i
  · rw [Set.indicator_of_mem (by simpa using hj), ite_eq_left hj]
  · rw [Set.indicator_of_notMem (by simpa using hj), ite_eq_right hj]

/-- Deterministic dominance: in any lexicographic history `h` of `t * n` trials, the final
frequency of color `i` is at most the total number `Z_i(h)` of proposals of color `i`
(Section 4.3). -/
theorem partialColorFreq_le_slackProposalCount {V : Type*} [Fintype V] {χ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (Fintype.card V) ≃ V)
    (t : ℕ) (h : Fin (t * Fintype.card V) → Option (Fin χ)) (i : Fin χ) :
    (partialColorFreq (slackHistoryState G e t le_rfl h) i : ℝ) ≤
      slackProposalCount (t * Fintype.card V) i h := by
  classical
  -- Every vertex `v` colored `some i` at iteration `t` had some trial `s * n + e⁻¹(v)` with
  -- `h j = some i`; distinct vertices have distinct residues mod `n`, yielding an injection.
  have hex : ∀ v : V, slackHistoryState G e t le_rfl h v = some i →
      ∃ s : Fin t, h ⟨s.val * Fintype.card V + (e.symm v).val, by
        have hs := s.isLt
        have hv := (e.symm v).isLt
        have hmul : (s.val + 1) * Fintype.card V ≤ t * Fintype.card V :=
          Nat.mul_le_mul_right (Fintype.card V) hs
        rw [Nat.add_mul, one_mul] at hmul
        omega⟩ = some i := by
    suffices ∀ (k : ℕ) (hk : k * Fintype.card V ≤ t * Fintype.card V) (v : V),
        slackHistoryState G e k hk h v = some i →
        ∃ s : ℕ, ∃ hs : s < k, h ⟨s * Fintype.card V + (e.symm v).val, by
          have hv := (e.symm v).isLt
          have hmul : (s + 1) * Fintype.card V ≤ k * Fintype.card V :=
            Nat.mul_le_mul_right (Fintype.card V) hs
          rw [Nat.add_mul, one_mul] at hmul
          omega⟩ = some i by
      intro v hv
      obtain ⟨s, hs, hEq⟩ := this t le_rfl v hv
      exact ⟨⟨s, hs⟩, hEq⟩
    intro k
    induction k with
    | zero => intro hk v hv; cases hv
    | succ k ih =>
      intro hk v hv
      simp only [slackHistoryState] at hv
      cases hprev : slackHistoryState G e k
          (Nat.le_trans (Nat.mul_le_mul_right (Fintype.card V) (Nat.le_succ k)) hk) h v with
      | some c =>
        rw [slackGreedyAccept_of_some hprev] at hv
        have hc : c = i := Option.some.inj hv
        subst hc
        obtain ⟨s, hs, hEq⟩ := ih _ v hprev
        exact ⟨s, Nat.lt_succ_of_lt hs, hEq⟩
      | none =>
        rw [slackGreedyAccept_of_none hprev] at hv
        have hmul_k : (k + 1) * Fintype.card V = k * Fintype.card V + Fintype.card V :=
          Nat.succ_mul k (Fintype.card V)
        set idx : Fin (t * Fintype.card V) :=
          ⟨k * Fintype.card V + (e.symm v).val,
            lt_of_lt_of_le (by have hv_lt := (e.symm v).isLt; omega) hk⟩
        cases hcur : h idx with
        | none =>
          change (match h idx with | none => none | some c => _) = some i at hv
          rw [hcur] at hv; cases hv
        | some c =>
          change (match h idx with | none => none | some c => _) = some i at hv
          rw [hcur] at hv
          dsimp only at hv
          by_cases hok : ∀ u : V, G.Adj v u →
              h ⟨k * Fintype.card V + (e.symm u).val,
                lt_of_lt_of_le (by have hu_lt := (e.symm u).isLt; omega) hk⟩ ≠ some c
          · rw [ite_eq_left hok] at hv
            have hc : c = i := Option.some.inj hv
            subst hc
            exact ⟨k, Nat.lt_succ_self k, hcur⟩
          · rw [ite_eq_right hok] at hv; cases hv
  set S_v := Finset.univ.filter fun v : V => slackHistoryState G e t le_rfl h v = some i
  set S_j := Finset.univ.filter fun j : Fin (t * Fintype.card V) => h j = some i
  have hcard_le : S_v.card ≤ S_j.card := by
    by_cases htn : t * Fintype.card V = 0
    · have hemp : S_v = ∅ := by
        ext v
        simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hcol
        obtain ⟨s, _⟩ := hex v hcol
        have hs0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 s)
        have hn0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        have hpos : 0 < t * Fintype.card V := Nat.mul_pos hs0 hn0
        omega
      rw [hemp]; simp
    · have hinj : ∀ v ∈ S_v, ∃ j ∈ S_j, j.val % Fintype.card V = (e.symm v).val := by
        intro v hv
        have hcol : slackHistoryState G e t le_rfl h v = some i := (Finset.mem_filter.mp hv).2
        obtain ⟨s, hs⟩ := hex v hcol
        refine ⟨⟨s.val * Fintype.card V + (e.symm v).val, _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, ?_⟩
        dsimp only
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e.symm v).isLt]
      choose f hf using hinj
      refine Finset.card_le_card_of_injOn
        (fun v => if hv : v ∈ S_v then f v hv else ⟨0, Nat.pos_of_ne_zero htn⟩) ?_ ?_
      · intro v hv
        have hv' : v ∈ S_v := Finset.mem_coe.mp hv
        dsimp only
        rw [dite_eq_left hv']
        exact Finset.mem_coe.mpr (hf v hv').1
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hv₁' : v₁ ∈ S_v := Finset.mem_coe.mp hv₁
        have hv₂' : v₂ ∈ S_v := Finset.mem_coe.mp hv₂
        dsimp only at hEq
        rw [dite_eq_left hv₁', dite_eq_left hv₂'] at hEq
        have hmod := congrArg (fun j : Fin (t * Fintype.card V) => j.val % Fintype.card V) hEq
        rw [(hf v₁ hv₁').2, (hf v₂ hv₂').2] at hmod
        exact e.symm.injective (Fin.ext hmod)
  have hcount : slackProposalCount (t * Fintype.card V) i h = (S_j.card : ℝ) := by
    rw [slackProposalCount_eq_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [partialColorFreq_eq_card_filter, hcount]
  exact_mod_cast hcard_le

/-- **Lemma 4.3 (`lem:slack-greedy-frequency`)**: With probability at least `1 - n^{-(λ + 3)}`,
every color `i ∈ [χ]` has final frequency at most `Ψ_{p, χ}` in Algorithm 2. -/
theorem slack_greedy_frequency {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {χ : ℕ} {lam : ℝ} (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ) (hlam : 1 ≤ lam) :
    let outPMF := (slackGreedyProtocol G χ hΔ hχ lam).run (slackInitState χ)
    let Ψ := slackPsi (Fintype.card V) G.maxDegree χ lam
    1 - (Fintype.card V : ℝ) ^ (-(lam + 3)) ≤
      (outPMF.toOuterMeasure
        {φ : V → Option (Fin χ) | ∀ i : Fin χ, partialColorFreq φ i ≤ Ψ}).toReal := by
  classical
  intro outPMF Ψ
  let p := slackP G.maxDegree χ
  let T := slackT (Fintype.card V) G.maxDegree χ lam
  have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hn_pos_nat : 0 < Fintype.card V := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn_pos_nat
  have hχ_pos : 0 < χ := Nat.zero_lt_of_lt hχ
  have hχ_posR : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ_pos
  have hs_pos : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := by
    have : (G.maxDegree : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    linarith
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let step := slackSeqStep G χ hχ p (slackP_nonneg hΔ hχ) (slackP_le_one G.maxDegree χ)
    hn_pos_nat e
  let ν_seq := seqProcess step (T * Fintype.card V)
  have hout : outPMF = ν_seq.map (slackHistoryState G e T le_rfl) := by
    dsimp only [outPMF, ν_seq, step, T, p]
    rw [slackGreedyProtocol_run_eq G χ hΔ hχ lam,
      ← seqProcess_slackSeq_map_state_eq G χ hχ (slackP G.maxDegree χ) (slackP_nonneg hΔ hχ)
        (slackP_le_one G.maxDegree χ) hn_pos_nat e]
  have hRprop0 : 0 ≤ slackRprop (Fintype.card V) χ lam :=
    slackRprop_nonneg (by omega) hχ_pos hlam
  let q_const : ℝ := p / ((χ : ℝ) - (G.maxDegree : ℝ))
  have hq0 : 0 ≤ q_const := div_nonneg (slackP_nonneg hΔ hχ) hs_pos.le
  have hsum_q : ∑ _j ∈ Finset.range (T * Fintype.card V), q_const =
      slackMu (Fintype.card V) G.maxDegree χ lam := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, slackMu_eq]
    dsimp only [q_const, p, T]
    ring
  have htail_i : ∀ i : Fin χ,
      (ν_seq.toOuterMeasure
          {h | Ψ < partialColorFreq (slackHistoryState G e T le_rfl h) i}).toReal ≤
        Real.exp (-slackRprop (Fintype.card V) χ lam) := by
    intro i
    have hbern := seqProcess_adaptive_bernoulli_bernstein step
      (fun _ _ => {some i}) (fun _ => q_const) (T * Fintype.card V)
      (fun _ _ => hq0)
      (fun j _ h _ => by
        dsimp only [step, slackSeqStep, q_const]
        rw [PMF.toOuterMeasure_apply_singleton]
        exact slackVertexProp_some_toReal_le G hχ (slackP_nonneg hΔ hχ)
          (slackP_le_one G.maxDegree χ) _ _ i)
      hRprop0
    dsimp only at hbern
    rw [hsum_q] at hbern
    have hsub : {h : Fin (T * Fintype.card V) → Option (Fin χ) |
          Ψ < partialColorFreq (slackHistoryState G e T le_rfl h) i} ⊆
        {h | slackMu (Fintype.card V) G.maxDegree χ lam +
            Real.sqrt (2 * slackMu (Fintype.card V) G.maxDegree χ lam *
              slackRprop (Fintype.card V) χ lam) +
            2 * slackRprop (Fintype.card V) χ lam / 3 <
              seqEventCount (fun _ _ => {some i}) (T * Fintype.card V) h} := by
      intro h hh
      simp only [Set.mem_ofPred_eq] at hh ⊢
      have hle_n : partialColorFreq (slackHistoryState G e T le_rfl h) i ≤ Fintype.card V :=
        partialColorFreq_le_card _ i
      have hmin : Ψ = min (Fintype.card V)
          ⌈slackMu (Fintype.card V) G.maxDegree χ lam +
            Real.sqrt (2 * slackMu (Fintype.card V) G.maxDegree χ lam *
              slackRprop (Fintype.card V) χ lam) +
            2 * slackRprop (Fintype.card V) χ lam / 3⌉₊ := slackPsi_eq _ _ _ _
      have hgt_ceil : ⌈slackMu (Fintype.card V) G.maxDegree χ lam +
            Real.sqrt (2 * slackMu (Fintype.card V) G.maxDegree χ lam *
              slackRprop (Fintype.card V) χ lam) +
            2 * slackRprop (Fintype.card V) χ lam / 3⌉₊ <
          partialColorFreq (slackHistoryState G e T le_rfl h) i := by
        omega
      have hceil_ge : slackMu (Fintype.card V) G.maxDegree χ lam +
            Real.sqrt (2 * slackMu (Fintype.card V) G.maxDegree χ lam *
              slackRprop (Fintype.card V) χ lam) +
            2 * slackRprop (Fintype.card V) χ lam / 3 ≤
          (⌈slackMu (Fintype.card V) G.maxDegree χ lam +
            Real.sqrt (2 * slackMu (Fintype.card V) G.maxDegree χ lam *
              slackRprop (Fintype.card V) χ lam) +
            2 * slackRprop (Fintype.card V) χ lam / 3⌉₊ : ℝ) := Nat.le_ceil _
      have hltR : (⌈slackMu (Fintype.card V) G.maxDegree χ lam +
            Real.sqrt (2 * slackMu (Fintype.card V) G.maxDegree χ lam *
              slackRprop (Fintype.card V) χ lam) +
            2 * slackRprop (Fintype.card V) χ lam / 3⌉₊ : ℝ) <
          (partialColorFreq (slackHistoryState G e T le_rfl h) i : ℝ) := by
        exact_mod_cast hgt_ceil
      have hdom := partialColorFreq_le_slackProposalCount G e T h i
      rw [slackProposalCount] at hdom
      linarith
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top ν_seq _)
      (ν_seq.toOuterMeasure.mono hsub)).trans hbern
  have hχ_exp : (χ : ℝ) * Real.exp (-slackRprop (Fintype.card V) χ lam) =
      (Fintype.card V : ℝ) ^ (-(lam + 3)) := by
    rw [slackRprop_eq, neg_add, Real.exp_add, Real.exp_neg (Real.log (χ : ℝ)),
      Real.exp_log hχ_posR, mul_comm (Real.exp _) _, ← mul_assoc, mul_inv_cancel₀ hχ_posR.ne',
      one_mul, Real.rpow_def_of_pos hn_pos]
    congr 1; ring
  set E_good : Set (V → Option (Fin χ)) := {φ | ∀ i : Fin χ, partialColorFreq φ i ≤ Ψ}
  set E_pre : Set (Fin (T * Fintype.card V) → Option (Fin χ)) :=
    (slackHistoryState G e T le_rfl) ⁻¹' E_good
  have hpre_bad : (ν_seq.toOuterMeasure E_preᶜ).toReal ≤ (Fintype.card V : ℝ) ^ (-(lam + 3)) := by
    have h1 : (ν_seq.toOuterMeasure E_preᶜ).toReal ≤
        ∑ i : Fin χ, (ν_seq.toOuterMeasure
          {h | Ψ < partialColorFreq (slackHistoryState G e T le_rfl h) i}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      simp_rw [toOuterMeasure_toReal_eq_sum_ite]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun h _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hc : h ∈ E_preᶜ
      · rw [ite_eq_left hc]
        simp only [Set.mem_compl_iff, E_pre, Set.mem_preimage, E_good, Set.mem_ofPred_eq,
          not_forall, not_le] at hc
        obtain ⟨i, hi⟩ := hc
        have hge := Finset.single_le_sum
          (f := fun j : Fin χ =>
            if Ψ < partialColorFreq (slackHistoryState G e T le_rfl h) j then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
        rwa [ite_eq_left hi] at hge
      · rw [ite_eq_right hc]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc (ν_seq.toOuterMeasure E_preᶜ).toReal
        ≤ ∑ i : Fin χ, (ν_seq.toOuterMeasure
            {h | Ψ < partialColorFreq (slackHistoryState G e T le_rfl h) i}).toReal := h1
      _ ≤ ∑ _i : Fin χ, Real.exp (-slackRprop (Fintype.card V) χ lam) :=
          Finset.sum_le_sum fun i _ => htail_i i
      _ = (χ : ℝ) * Real.exp (-slackRprop (Fintype.card V) χ lam) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) ^ (-(lam + 3)) := hχ_exp
  have hsum1 : (ν_seq.toOuterMeasure E_pre).toReal + (ν_seq.toOuterMeasure E_preᶜ).toReal = 1 := by
    have h1 : ν_seq.toOuterMeasure E_pre + ν_seq.toOuterMeasure E_preᶜ = 1 := by
      simp only [PMF.toOuterMeasure_apply, tsum_fintype, ← Finset.sum_add_distrib]
      have hpt : ∀ h, E_pre.indicator (⇑ν_seq) h + E_preᶜ.indicator (⇑ν_seq) h = ν_seq h :=
        fun h => by
          by_cases hh : h ∈ E_pre
          · rw [Set.indicator_of_mem hh, Set.indicator_of_notMem (by simpa using hh), add_zero]
          · rw [Set.indicator_of_notMem hh, Set.indicator_of_mem hh, zero_add]
      simp_rw [hpt]
      have htsum := ν_seq.tsum_coe
      rwa [tsum_fintype] at htsum
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (toOuterMeasure_ne_top ν_seq _) (toOuterMeasure_ne_top ν_seq _),
      ENNReal.toReal_one] at h2
  have hmap_eq : (outPMF.toOuterMeasure E_good).toReal = (ν_seq.toOuterMeasure E_pre).toReal := by
    rw [hout, toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite, sum_map_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h ∈ E_pre
    · have hg : slackHistoryState G e T le_rfl h ∈ E_good := hh
      rw [ite_eq_left hg, ite_eq_left hh]
    · have hg : slackHistoryState G e T le_rfl h ∉ E_good := hh
      rw [ite_eq_right hg, ite_eq_right hh]
  rw [hmap_eq]
  linarith

/-- **Remark 4.4 (`rem:budget`)**: In expectation, the total number `Z_i` of proposals of any
fixed color `i` across `T` iterations of Algorithm 2 satisfies
`E[Z_i] ≤ p n / ((χ - Δ) (1 - θ)) ≤ 2 n / (χ - Δ)`, independently of `T`. -/
theorem slack_greedy_expected_proposals_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {χ : ℕ} (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ)
    (T : ℕ) (e : Fin (Fintype.card V) ≃ V) (i : Fin χ) :
    let p := slackP G.maxDegree χ
    let hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr (nonempty_of_maxDegree_pos G hΔ)
    let step := slackSeqStep G χ hχ p (slackP_nonneg hΔ hχ) (slackP_le_one G.maxDegree χ) hn e
    pmfExpect (seqProcess step (T * Fintype.card V))
        (slackProposalCount (T * Fintype.card V) i) ≤
      2 * (Fintype.card V : ℝ) / ((χ : ℝ) - (G.maxDegree : ℝ)) := by
  classical
  intro p hn step
  have hp_pos : 0 < p := slackP_pos hΔ hχ
  have hs_pos : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := by
    have : (G.maxDegree : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    linarith
  obtain ⟨hθ0, hθ34⟩ := slackTheta_bounds hΔ hχ
  have hθ1 : slackTheta G.maxDegree χ < 1 := hθ34.trans (by norm_num)
  have h1mθ_pos : 0 < 1 - slackTheta G.maxDegree χ := by linarith
  have hgeom : ∀ t : ℕ,
      pmfExpect (seqProcess step (t * Fintype.card V))
          (slackProposalCount (t * Fintype.card V) i) ≤
        (p / ((χ : ℝ) - (G.maxDegree : ℝ))) * (Fintype.card V : ℝ) *
          ∑ s ∈ Finset.range t, slackTheta G.maxDegree χ ^ s := by
    intro t
    induction t with
    | zero =>
      rw [Finset.sum_range_zero, mul_zero, pmfExpect_eq_sum]
      refine le_of_eq (Finset.sum_eq_zero fun h _ => ?_)
      rw [slackProposalCount_eq_sum]
      have h0 : ∑ j : Fin (0 * Fintype.card V), (if h j = some i then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => Fin.elim0 (j.cast (Nat.zero_mul _))
      rw [h0, mul_zero]
    | succ t ih =>
      have hsplit_count : ∀ h : Fin ((t + 1) * Fintype.card V) → Option (Fin χ),
          slackProposalCount ((t + 1) * Fintype.card V) i h =
            slackProposalCount (t * Fintype.card V) i (slackSplitEquiv e t h).1 +
              ∑ v : V, if (slackSplitEquiv e t h).2 v = some i then (1 : ℝ) else 0 := by
        intro h
        rw [slackProposalCount_eq_sum, slackProposalCount_eq_sum,
          ← Fintype.sum_equiv (slackIdxEquiv e t) _ _ (fun _ => rfl), Fintype.sum_sum_type]
        rfl
      have hexp_split :
          pmfExpect (seqProcess step ((t + 1) * Fintype.card V))
              (slackProposalCount ((t + 1) * Fintype.card V) i) =
            pmfExpect (seqProcess step (t * Fintype.card V))
                (slackProposalCount (t * Fintype.card V) i) +
              ∑ h1 : Fin (t * Fintype.card V) → Option (Fin χ),
                (seqProcess step (t * Fintype.card V) h1).toReal *
                  ∑ v : V, (slackVertexProp G χ hχ p (slackP_nonneg hΔ hχ)
                    (slackP_le_one G.maxDegree χ)
                    (slackHistoryState G e t le_rfl h1) v (some i)).toReal := by
        rw [pmfExpect_eq_sum]
        have hrew : ∑ h : Fin ((t + 1) * Fintype.card V) → Option (Fin χ),
              (seqProcess step ((t + 1) * Fintype.card V) h).toReal *
                slackProposalCount ((t + 1) * Fintype.card V) i h =
            ∑ pair : (Fin (t * Fintype.card V) → Option (Fin χ)) × (V → Option (Fin χ)),
              ((seqProcess step ((t + 1) * Fintype.card V)).map (slackSplitEquiv e t) pair).toReal *
                (slackProposalCount (t * Fintype.card V) i pair.1 +
                  ∑ v : V, if pair.2 v = some i then (1 : ℝ) else 0) := by
          rw [sum_map_mul]
          exact Finset.sum_congr rfl fun h _ => by rw [hsplit_count h]
        rw [hrew, seqProcess_slackSeq_split G χ hχ p (slackP_nonneg hΔ hχ)
          (slackP_le_one G.maxDegree χ) hn e t, sum_bind_mul]
        have hinner : ∀ h1 : Fin (t * Fintype.card V) → Option (Fin χ),
            ∑ pair : (Fin (t * Fintype.card V) → Option (Fin χ)) × (V → Option (Fin χ)),
                (((pi fun v : V => slackVertexProp G χ hχ p (slackP_nonneg hΔ hχ)
                    (slackP_le_one G.maxDegree χ)
                    (slackHistoryState G e t le_rfl h1) v).map (h1, ·)) pair).toReal *
                  (slackProposalCount (t * Fintype.card V) i pair.1 +
                    ∑ v : V, if pair.2 v = some i then (1 : ℝ) else 0) =
              slackProposalCount (t * Fintype.card V) i h1 +
                ∑ v : V, (slackVertexProp G χ hχ p (slackP_nonneg hΔ hχ)
                  (slackP_le_one G.maxDegree χ)
                  (slackHistoryState G e t le_rfl h1) v (some i)).toReal := by
          intro h1
          rw [sum_map_mul]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [sum_pi_mul_eval
            (fun w : V => slackVertexProp G χ hχ p (slackP_nonneg hΔ hχ)
              (slackP_le_one G.maxDegree χ) (slackHistoryState G e t le_rfl h1) w)
            v (fun o : Option (Fin χ) => if o = some i then (1 : ℝ) else 0)]
          rw [Finset.sum_eq_single (some i)]
          · simp
          · intro b _ hb; simp [hb]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [hinner, mul_add, Finset.sum_add_distrib]
        rw [pmfExpect_eq_sum]
      rw [hexp_split, Finset.sum_range_succ, mul_add]
      refine add_le_add ih ?_
      -- Bound the iteration-`t` term using `slack_greedy_uncolored_prob_le`.
      have hstep_pt : ∀ (φ : V → Option (Fin χ)) (v : V),
          (slackVertexProp G χ hχ p (slackP_nonneg hΔ hχ)
              (slackP_le_one G.maxDegree χ) φ v (some i)).toReal ≤
            (p / ((χ : ℝ) - (G.maxDegree : ℝ))) * (if φ v = none then (1 : ℝ) else 0) := by
        intro φ v
        by_cases hφ : φ v = none
        · rw [ite_eq_left hφ, mul_one]
          exact slackVertexProp_some_toReal_le G hχ (slackP_nonneg hΔ hχ)
            (slackP_le_one G.maxDegree χ) φ v i
        · rw [ite_eq_right hφ, mul_zero, slackVertexProp_some,
            ite_eq_right (fun h => hφ h.1), ENNReal.toReal_zero]
      have hterm : ∑ h1 : Fin (t * Fintype.card V) → Option (Fin χ),
            (seqProcess step (t * Fintype.card V) h1).toReal *
              ∑ v : V, (slackVertexProp G χ hχ p (slackP_nonneg hΔ hχ)
                (slackP_le_one G.maxDegree χ)
                (slackHistoryState G e t le_rfl h1) v (some i)).toReal ≤
          (p / ((χ : ℝ) - (G.maxDegree : ℝ))) * (Fintype.card V : ℝ) *
            slackTheta G.maxDegree χ ^ t := by
        calc _ ≤ ∑ h1 : Fin (t * Fintype.card V) → Option (Fin χ),
                (seqProcess step (t * Fintype.card V) h1).toReal *
                  ∑ v : V, (p / ((χ : ℝ) - (G.maxDegree : ℝ))) *
                    (if slackHistoryState G e t le_rfl h1 v = none then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun h1 _ =>
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun v _ => hstep_pt _ v) ENNReal.toReal_nonneg
          _ = (p / ((χ : ℝ) - (G.maxDegree : ℝ))) *
                ∑ v : V, ∑ h1 : Fin (t * Fintype.card V) → Option (Fin χ),
                  (seqProcess step (t * Fintype.card V) h1).toReal *
                    (if slackHistoryState G e t le_rfl h1 v = none then (1 : ℝ) else 0) := by
              simp_rw [← Finset.mul_sum]
              have hcomm : ∑ h1 : Fin (t * Fintype.card V) → Option (Fin χ),
                    (seqProcess step (t * Fintype.card V) h1).toReal *
                      ((p / ((χ : ℝ) - (G.maxDegree : ℝ))) *
                        ∑ v : V,
                          if slackHistoryState G e t le_rfl h1 v = none then (1 : ℝ) else 0) =
                  (p / ((χ : ℝ) - (G.maxDegree : ℝ))) *
                    ∑ h1 : Fin (t * Fintype.card V) → Option (Fin χ),
                      (seqProcess step (t * Fintype.card V) h1).toReal *
                        ∑ v : V,
                          if slackHistoryState G e t le_rfl h1 v = none then (1 : ℝ) else 0 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun h1 _ => by ring
              rw [hcomm]
              congr 1
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
          _ = (p / ((χ : ℝ) - (G.maxDegree : ℝ))) *
                ∑ v : V, (((slackGreedyChain G χ hχ p (slackP_nonneg hΔ hχ)
                    (slackP_le_one G.maxDegree χ) ^ t) (fun _ => none)).toOuterMeasure
                  {φ | φ v = none}).toReal := by
              congr 1
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← seqProcess_slackSeq_map_state_eq G χ hχ p (slackP_nonneg hΔ hχ)
                (slackP_le_one G.maxDegree χ) hn e t, toOuterMeasure_toReal_eq_sum_ite, sum_map_mul]
              exact Finset.sum_congr rfl fun h1 _ => by
                dsimp only [step]
                simp only [Set.mem_ofPred_eq]
          _ ≤ (p / ((χ : ℝ) - (G.maxDegree : ℝ))) *
                ∑ _v : V, slackTheta G.maxDegree χ ^ t :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun v _ => slack_greedy_uncolored_prob_le G hΔ hχ t v)
                (div_nonneg hp_pos.le hs_pos.le)
          _ = (p / ((χ : ℝ) - (G.maxDegree : ℝ))) * (Fintype.card V : ℝ) *
                slackTheta G.maxDegree χ ^ t := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      exact hterm
  have hsum_le : ∑ s ∈ Finset.range T, slackTheta G.maxDegree χ ^ s ≤
      (1 - slackTheta G.maxDegree χ)⁻¹ := by
    rw [geom_sum_eq hθ1.ne, inv_eq_one_div]
    have hrew : (slackTheta G.maxDegree χ ^ T - 1) / (slackTheta G.maxDegree χ - 1) =
        (1 - slackTheta G.maxDegree χ ^ T) / (1 - slackTheta G.maxDegree χ) := by
      have hne : slackTheta G.maxDegree χ - 1 ≠ 0 := sub_ne_zero.mpr hθ1.ne
      have hne' : 1 - slackTheta G.maxDegree χ ≠ 0 := h1mθ_pos.ne'
      field_simp
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ0.le T]) h1mθ_pos.le
  have hinv_le : (1 - slackTheta G.maxDegree χ)⁻¹ ≤ 2 / p := by
    have hhalf := one_sub_slackTheta_ge_half_p hΔ hχ
    rw [inv_le_iff_one_le_mul₀ h1mθ_pos]
    have hmul : (p / 2) * (2 / p) = 1 := by field_simp
    have hle : (p / 2) * (2 / p) ≤ (1 - slackTheta G.maxDegree χ) * (2 / p) :=
      mul_le_mul_of_nonneg_right hhalf (by positivity)
    linarith
  calc pmfExpect (seqProcess step (T * Fintype.card V))
          (slackProposalCount (T * Fintype.card V) i)
      ≤ (p / ((χ : ℝ) - (G.maxDegree : ℝ))) * (Fintype.card V : ℝ) *
          ∑ s ∈ Finset.range T, slackTheta G.maxDegree χ ^ s := hgeom T
    _ ≤ (p / ((χ : ℝ) - (G.maxDegree : ℝ))) * (Fintype.card V : ℝ) * (2 / p) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans hinv_le)
          (mul_nonneg (div_nonneg hp_pos.le hs_pos.le) (Nat.cast_nonneg _))
    _ = 2 * (Fintype.card V : ℝ) / ((χ : ℝ) - (G.maxDegree : ℝ)) := by
        field_simp

end Papers.arxiv_2608_02920
