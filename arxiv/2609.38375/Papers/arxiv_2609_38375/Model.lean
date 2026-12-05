module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Monoid

/-!
# Linear-Oracle Online Learning Model, Observed-Hull Feasibility, and Fixed Schedules

This module formalizes Section `\ref{sec-model}` and the fixed-schedule specification
`\eqref{eq-model}` from `arXiv:2609.38375v1` (`main.tex`),
including:

1. Admissible compact convex domains with bounded diameter, exact linear minimization oracles
   (`IsExactLMO`), and gradient sequences bounded in Euclidean norm.
2. Deterministic learners with budget `b` sequential oracle calls between consecutive decisions
   (`DeterministicLearner`), their full execution traces, observed convex hulls `observedHull`,
   and Lemma `\ref{lem-hull}` (`DeterministicLearner.played_mem_observedHull`): every feasible
   deterministic learner plays `x_t ∈ observedHull_t`.
3. Regret definition `\eqref{eq-regret}` and comparison with comparator loss.
4. Fixed-coefficient one-call schedules `\eqref{eq-model}` (`FixedSchedule`) and the tuned
   online Frank--Wolfe schedule of Section `\ref{sec-strict}` (`tunedSchedule`).

## Main declarations

- `Papers.«arxiv-2609.38375».IsAdmissibleDomain`
- `Papers.«arxiv-2609.38375».IsExactLMO`
- `Papers.«arxiv-2609.38375».IsAdmissibleGradientSeq`
- `Papers.«arxiv-2609.38375».regret`
- `Papers.«arxiv-2609.38375».DeterministicLearner`
- `Papers.«arxiv-2609.38375».DeterministicLearner.played_mem_observedHull`
- `Papers.«arxiv-2609.38375».FixedSchedule`
- `Papers.«arxiv-2609.38375».tunedSchedule`

## Source correspondence

- `main.tex`, Section `\ref{sec-model}` (`\eqref{eq-regret}`, Lemma `\ref{lem-hull}`):
  `IsAdmissibleDomain`, `IsExactLMO`, `IsAdmissibleGradientSeq`, `regret`,
  `DeterministicLearner`, `DeterministicLearner.played_mem_observedHull`.
- `main.tex`, Section `\ref{sec-strict}` (`\eqref{eq-model}` and tuned schedule):
  `FixedSchedule`, `FixedSchedule.runOutputs`, `FixedSchedule.runDecision`, `tunedSchedule`.

-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_38375

section DomainAndOracle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An unknown domain `C : Set E` is admissible with diameter bound `D` if it is nonempty,
compact, convex, and has metric diameter at most `D`. -/
def IsAdmissibleDomain (D : ℝ) (C : Set E) : Prop :=
  C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ Metric.diam C ≤ D

/-- Definitional equality for `IsAdmissibleDomain`. -/
lemma isAdmissibleDomain_def (D : ℝ) (C : Set E) :
    IsAdmissibleDomain D C = (C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ Metric.diam C ≤ D) :=
  rfl

@[simp, grind =]
lemma isAdmissibleDomain_iff {D : ℝ} {C : Set E} :
    IsAdmissibleDomain D C ↔ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ Metric.diam C ≤ D :=
  .rfl

omit [NormedSpace ℝ E] in
/-- A linear loss gradient sequence `g : Fin T → E` is `L`-bounded if `‖g t‖ ≤ L` for all `t`. -/
def IsAdmissibleGradientSeq {T : ℕ} (L : ℝ) (g : Fin T → E) : Prop :=
  ∀ t : Fin T, ‖g t‖ ≤ L

omit [NormedSpace ℝ E] in
/-- Definitional equality for `IsAdmissibleGradientSeq`. -/
lemma isAdmissibleGradientSeq_def {T : ℕ} (L : ℝ) (g : Fin T → E) :
    IsAdmissibleGradientSeq L g = ∀ t : Fin T, ‖g t‖ ≤ L :=
  rfl

omit [NormedSpace ℝ E] in
@[simp, grind =]
lemma isAdmissibleGradientSeq_iff {T : ℕ} {L : ℝ} {g : Fin T → E} :
    IsAdmissibleGradientSeq L g ↔ ∀ t : Fin T, ‖g t‖ ≤ L :=
  .rfl

end DomainAndOracle

section InnerDomainAndOracle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An exact linear minimization oracle (LMO) on `C` is a map `oracle : E → E` returning for every
query `q` a point `oracle q ∈ C` minimizing `v ↦ ⟪q, v⟫_ℝ` over `C`. -/
def IsExactLMO (C : Set E) (oracle : E → E) : Prop :=
  ∀ q : E, oracle q ∈ C ∧ ∀ v ∈ C, inner ℝ q (oracle q) ≤ inner ℝ q v

/-- Definitional equality for `IsExactLMO`. -/
lemma isExactLMO_def (C : Set E) (oracle : E → E) :
    IsExactLMO C oracle =
      ∀ q : E, oracle q ∈ C ∧ ∀ v ∈ C, inner ℝ q (oracle q) ≤ inner ℝ q v :=
  rfl

@[simp, grind =]
lemma isExactLMO_iff {C : Set E} {oracle : E → E} :
    IsExactLMO C oracle ↔
      ∀ q : E, oracle q ∈ C ∧ ∀ v ∈ C, inner ℝ q (oracle q) ≤ inner ℝ q v :=
  .rfl

/-- Output of an exact LMO lies in `C`. -/
lemma IsExactLMO.mem {C : Set E} {oracle : E → E} (h : IsExactLMO C oracle) (q : E) :
    oracle q ∈ C :=
  (h q).1

/-- Output of an exact LMO minimizes `v ↦ ⟪q, v⟫_ℝ` over `C`. -/
lemma IsExactLMO.le {C : Set E} {oracle : E → E} (h : IsExactLMO C oracle) (q : E)
    {v : E} (hv : v ∈ C) : inner ℝ q (oracle q) ≤ inner ℝ q v :=
  (h q).2 v hv

/-- Regret `R_T` of decisions `x` against gradients `g` over domain `C`:
`∑ t, inner ℝ (g t) (x t) - sInf ((fun u ↦ ∑ t, inner ℝ (g t) u) '' C)`. -/
def regret {T : ℕ} (g x : Fin T → E) (C : Set E) : ℝ :=
  (∑ t : Fin T, inner ℝ (g t) (x t)) - sInf ((fun u : E ↦ ∑ t : Fin T, inner ℝ (g t) u) '' C)

/-- Definitional formula for `regret`. -/
lemma regret_def {T : ℕ} (g x : Fin T → E) (C : Set E) :
    regret g x C =
      (∑ t : Fin T, inner ℝ (g t) (x t)) -
        sInf ((fun u : E ↦ ∑ t : Fin T, inner ℝ (g t) u) '' C) :=
  rfl

/-- Total loss against a designated comparator `u`. -/
def regretAgainst {T : ℕ} (g x : Fin T → E) (u : E) : ℝ :=
  ∑ t : Fin T, inner ℝ (g t) (x t - u)

/-- Definitional formula for `regretAgainst`. -/
lemma regretAgainst_def {T : ℕ} (g x : Fin T → E) (u : E) :
    regretAgainst g x u = ∑ t : Fin T, inner ℝ (g t) (x t - u) :=
  rfl

/-- Expansion of `regretAgainst` as difference of player and comparator total losses. -/
lemma regretAgainst_eq_sum_sub {T : ℕ} (g x : Fin T → E) (u : E) :
    regretAgainst g x u =
      (∑ t : Fin T, inner ℝ (g t) (x t)) - (∑ t : Fin T, inner ℝ (g t) u) := by
  simp [regretAgainst_def, inner_sub_right, Finset.sum_sub_distrib]

/-- Regret against any comparator `u ∈ C` lower-bounds `regret g x C` when `C` is compact. -/
theorem regretAgainst_le_regret {T : ℕ} (g x : Fin T → E) {C : Set E}
    (hC_comp : IsCompact C) {u : E} (hu : u ∈ C) :
    regretAgainst g x u ≤ regret g x C := by
  have hcont : Continuous fun v : E ↦ ∑ t : Fin T, inner ℝ (g t) v :=
    continuous_finsetSum _ fun t _ ↦ Continuous.inner continuous_const continuous_id
  have hbdd : BddBelow ((fun v : E ↦ ∑ t : Fin T, inner ℝ (g t) v) '' C) :=
    (hC_comp.image hcont).bddBelow
  have hle :
      sInf ((fun v : E ↦ ∑ t : Fin T, inner ℝ (g t) v) '' C) ≤ ∑ t : Fin T, inner ℝ (g t) u :=
    csInf_le hbdd ⟨u, hu, rfl⟩
  rw [regretAgainst_eq_sum_sub, regret_def]
  linarith

/-- If `u ∈ C` minimizes the total linear loss over compact nonempty `C`, then `regret g x C`
equals `regretAgainst g x u`. -/
theorem regret_eq_of_isMinOn {T : ℕ} (g x : Fin T → E) {C : Set E}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) {u : E} (hu : u ∈ C)
    (hmin : ∀ v ∈ C, ∑ t : Fin T, inner ℝ (g t) u ≤ ∑ t : Fin T, inner ℝ (g t) v) :
    regret g x C = regretAgainst g x u := by
  have hinf :
      sInf ((fun v : E ↦ ∑ t : Fin T, inner ℝ (g t) v) '' C) =
        ∑ t : Fin T, inner ℝ (g t) u := by
    refine le_antisymm ?_ (le_csInf (hC_ne.image _) ?_)
    · have hcont : Continuous fun v : E ↦ ∑ t : Fin T, inner ℝ (g t) v :=
        continuous_finsetSum _ fun t _ ↦ Continuous.inner continuous_const continuous_id
      exact csInf_le (hC_comp.image hcont).bddBelow ⟨u, hu, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩; exact hmin v hv
  rw [regret_def, hinf, regretAgainst_eq_sum_sub]

end InnerDomainAndOracle

section DeterministicLearnerModel

/-- A deterministic learner interacting over `T` rounds with at most `b` sequential oracle calls
between consecutive decisions in `E = EuclideanSpace ℝ (Fin d)`.
Between round `t` and round `t + 1` (`t : Fin (T - 1)`), the learner issues `b` optional queries
`query t j x₁ gHist replyHist` (returning `none` when no oracle call is made at step `j`), and
then chooses decision `decide t x₁ gHist replyHist`. On round `0`, it plays `x₁`. -/
structure DeterministicLearner (T b d : ℕ) where
  /-- Sequential query rule at call index `j : Fin b` after round `t : Fin (T - 1)`. -/
  query :
    (t : Fin (T - 1)) → (j : Fin b) →
    EuclideanSpace ℝ (Fin d) →
    (Fin (t.1 + 1) → EuclideanSpace ℝ (Fin d)) →
    (Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d))) →
    Option (EuclideanSpace ℝ (Fin d))
  /-- Decision rule for `x_{t+1}` after the calls in round `t : Fin (T - 1)`. -/
  decide :
    (t : Fin (T - 1)) →
    EuclideanSpace ℝ (Fin d) →
    (Fin (t.1 + 1) → EuclideanSpace ℝ (Fin d)) →
    (Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d))) →
    EuclideanSpace ℝ (Fin d)
  /-- Causality of `query`: it depends only on replies from rounds `s < t` or round `t`, call
  `k < j`. -/
  query_causal :
    ∀ (t : Fin (T - 1)) (j : Fin b) (x₁ : EuclideanSpace ℝ (Fin d))
      (gHist : Fin (t.1 + 1) → EuclideanSpace ℝ (Fin d))
      (r₁ r₂ : Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d))),
      (∀ s : Fin (T - 1), ∀ k : Fin b,
        (s.1 < t.1 ∨ (s = t ∧ k.1 < j.1)) → r₁ s k = r₂ s k) →
      query t j x₁ gHist r₁ = query t j x₁ gHist r₂
  /-- Causality of `decide`: it depends only on replies from rounds `s ≤ t`. -/
  decide_causal :
    ∀ (t : Fin (T - 1)) (x₁ : EuclideanSpace ℝ (Fin d))
      (gHist : Fin (t.1 + 1) → EuclideanSpace ℝ (Fin d))
      (r₁ r₂ : Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d))),
      (∀ s : Fin (T - 1), s.1 ≤ t.1 → r₁ s = r₂ s) →
      decide t x₁ gHist r₁ = decide t x₁ gHist r₂

namespace DeterministicLearner

variable {T b d : ℕ}

/-- Prefix of observed gradients `g_0, ..., g_t` up to round `t`. -/
def roundPrefixGrad (g : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin (T - 1))
    (s : Fin (t.1 + 1)) : EuclideanSpace ℝ (Fin d) :=
  g ⟨s.1, by omega⟩

/-- Definitional evaluation of `roundPrefixGrad`. -/
@[simp, grind =]
lemma roundPrefixGrad_apply (g : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin (T - 1))
    (s : Fin (t.1 + 1)) :
    roundPrefixGrad g t s = g ⟨s.1, by omega⟩ :=
  rfl

/-- Sequentially update the reply table across calls `0, ..., k - 1` of round `t`. -/
def runRoundAux (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin (T - 1)) :
    (k : ℕ) → k ≤ b →
    (Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d))) →
    (Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d)))
  | 0, _, hist => hist
  | k + 1, hk, hist =>
      let prev := runRoundAux L x₁ g oracle t k (Nat.le_of_succ_le hk) hist
      let j : Fin b := ⟨k, hk⟩
      let qOpt := L.query t j x₁ (roundPrefixGrad g t) prev
      let rOpt := qOpt.map oracle
      fun s l ↦ if s = t ∧ l = j then rOpt else prev s l

/-- Chronological execution of all `(t, j)` oracle calls up to `m` rounds. -/
def runRepliesUpTo (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d)))
  | 0 => fun _ _ ↦ none
  | m + 1 =>
      let prev := runRepliesUpTo L x₁ g oracle m
      if hm : m < T - 1 then
        runRoundAux L x₁ g oracle ⟨m, hm⟩ b le_rfl prev
      else prev

/-- Full reply table generated by `L` against `oracle`, starting at `x₁` under gradients `g`. -/
def runReplies (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d)) :=
  runRepliesUpTo L x₁ g oracle (T - 1)

/-- Definitional formula for `runReplies`. -/
lemma runReplies_def (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    L.runReplies x₁ g oracle = L.runRepliesUpTo x₁ g oracle (T - 1) :=
  rfl

private lemma runRoundAux_eq_of_lt (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin (T - 1)) :
    ∀ (k : ℕ) (hk : k ≤ b) (hist : Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d)))
      (s : Fin (T - 1)) (l : Fin b),
      (s ≠ t ∨ k ≤ l.1) →
      runRoundAux L x₁ g oracle t k hk hist s l = hist s l
  | 0, _, _, _, _, _ => rfl
  | k + 1, hk, hist, s, l, hsl => by
      simp only [runRoundAux]
      have hne : ¬ (s = t ∧ l = ⟨k, hk⟩) := by
        rintro ⟨rfl, rfl⟩
        rcases hsl with h | h
        · exact h rfl
        · change k + 1 ≤ k at h; omega
      simp only [hne, ↓reduceIte]
      refine runRoundAux_eq_of_lt L x₁ g oracle t k (Nat.le_of_succ_le hk) hist s l ?_
      rcases hsl with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_of_succ_le h)

private lemma runRoundAux_at_lt (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin (T - 1)) :
    ∀ (k : ℕ) (hk : k ≤ b) (hist : Fin (T - 1) → Fin b → Option (EuclideanSpace ℝ (Fin d)))
      (l : Fin b), l.1 < k →
      runRoundAux L x₁ g oracle t k hk hist t l =
        (L.query t l x₁ (roundPrefixGrad g t)
          (runRoundAux L x₁ g oracle t l.1 l.2.le hist)).map oracle
  | 0, _, _, _, hl => by omega
  | k + 1, hk, hist, l, _hl => by
      simp only [runRoundAux]
      by_cases hlk : l = ⟨k, hk⟩
      · subst hlk
        simp only [and_self, ↓reduceIte]
      · split_ifs with hcur
        · exfalso; exact hlk hcur.2
        · have hl' : l.1 < k := by
            have : l.1 ≠ k := fun h ↦ hlk (Fin.ext h)
            omega
          exact runRoundAux_at_lt L x₁ g oracle t k (Nat.le_of_succ_le hk) hist l hl'

private lemma runRepliesUpTo_mono (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ (m n : ℕ), m ≤ n → ∀ (s : Fin (T - 1)), s.1 < m →
      runRepliesUpTo L x₁ g oracle n s = runRepliesUpTo L x₁ g oracle m s
  | m, n, hmn => by
      induction hmn with
      | refl => intro _ _; rfl
      | step hle ih =>
          rename_i k
          intro s hsm
          simp only [runRepliesUpTo]
          split_ifs with hk
          · funext l
            have hneq : s ≠ ⟨k, hk⟩ := fun heq ↦ by
              have hval : s.1 = k := congrArg Fin.val heq
              exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hsm hle) hval
            rw [runRoundAux_eq_of_lt L x₁ g oracle ⟨k, hk⟩ b le_rfl _ s l (Or.inl hneq)]
            exact congrFun (ih s hsm) l
          · exact ih s hsm

/-- Replies in rounds `s < m` are already settled in `runRepliesUpTo ... m`. -/
lemma runReplies_eq_runRepliesUpTo (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {m : ℕ} (s : Fin (T - 1)) (hs : s.1 < m) (hm : m ≤ T - 1) :
    L.runReplies x₁ g oracle s = runRepliesUpTo L x₁ g oracle m s :=
  runRepliesUpTo_mono L x₁ g oracle m (T - 1) hm s hs

/-- Issued query at call `(t, j)` during execution of `L`. -/
def issuedQuery (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin (T - 1)) (j : Fin b) : Option (EuclideanSpace ℝ (Fin d)) :=
  let hist := runRoundAux L x₁ g oracle t j.1 j.2.le (runRepliesUpTo L x₁ g oracle t.1)
  L.query t j x₁ (roundPrefixGrad g t) hist

/-- Each entry of `runReplies` is the oracle reply to the corresponding `issuedQuery`. -/
lemma runReplies_apply (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin (T - 1)) (j : Fin b) :
    L.runReplies x₁ g oracle t j = (L.issuedQuery x₁ g oracle t j).map oracle := by
  rw [runReplies_eq_runRepliesUpTo L x₁ g oracle t (Nat.lt_succ_self t.1) t.2]
  simp only [runRepliesUpTo, t.2, ↓reduceDIte]
  exact runRoundAux_at_lt L x₁ g oracle t b le_rfl _ j j.2

/-- Causality rewrite: `issuedQuery` equals `L.query` evaluated on the full `runReplies` table. -/
lemma issuedQuery_eq_query_runReplies (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin (T - 1)) (j : Fin b) :
    L.issuedQuery x₁ g oracle t j =
      L.query t j x₁ (roundPrefixGrad g t) (L.runReplies x₁ g oracle) := by
  unfold issuedQuery
  refine L.query_causal t j x₁ (roundPrefixGrad g t) _ _ fun s k hsk ↦ ?_
  rcases hsk with hst | ⟨rfl, hkj⟩
  · rw [runRoundAux_eq_of_lt L x₁ g oracle t j.1 j.2.le _ s k
      (Or.inl (fun heq ↦ by have := congrArg Fin.val heq; omega))]
    exact (congrFun (L.runReplies_eq_runRepliesUpTo x₁ g oracle s hst t.2.le) k).symm
  · have hstep := runRoundAux_at_lt L x₁ g oracle s j.1 j.2.le
      (runRepliesUpTo L x₁ g oracle s.1) k hkj
    rw [hstep, L.runReplies_apply x₁ g oracle s k]
    rfl

/-- Sequence of played decisions `x_0, ..., x_{T-1}` of `L` (with `x_0 = x₁`). -/
def runDecisions (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Fin T → EuclideanSpace ℝ (Fin d)
  | ⟨0, _⟩ => x₁
  | ⟨t + 1, ht⟩ =>
      let t' : Fin (T - 1) := ⟨t, by omega⟩
      L.decide t' x₁ (roundPrefixGrad g t') (L.runReplies x₁ g oracle)

/-- Evaluation of `runDecisions` at round `0`. -/
@[simp]
lemma runDecisions_zero (L : DeterministicLearner T b d) [NeZero T]
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    L.runDecisions x₁ g oracle 0 = x₁ :=
  rfl

/-- Evaluation of `runDecisions` on successor rounds `t + 1 < T`. -/
@[simp]
lemma runDecisions_succ (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : t + 1 < T) :
    L.runDecisions x₁ g oracle ⟨t + 1, ht⟩ =
      L.decide ⟨t, by omega⟩ x₁ (roundPrefixGrad g ⟨t, by omega⟩) (L.runReplies x₁ g oracle) :=
  rfl

/-- Set of points observed by the learner prior to round `t : Fin T`:
`x₁` together with all oracle replies received in rounds `s < t`. -/
def observedPoints (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x₁} ∪ {v | ∃ (s : Fin (T - 1)) (j : Fin b),
    s.1 < t.1 ∧ L.runReplies x₁ g oracle s j = some v}

/-- Definitional formula for `observedPoints`. -/
lemma observedPoints_def (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) :
    L.observedPoints x₁ g oracle t =
      {x₁} ∪ {v | ∃ (s : Fin (T - 1)) (j : Fin b),
        s.1 < t.1 ∧ L.runReplies x₁ g oracle s j = some v} :=
  rfl

/-- `x₁` belongs to `observedPoints` at every round. -/
lemma mem_observedPoints_self (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : x₁ ∈ L.observedPoints x₁ g oracle t :=
  Or.inl rfl

/-- Membership characterization for `observedPoints`. -/
@[simp, grind =]
lemma mem_observedPoints_iff (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ L.observedPoints x₁ g oracle t ↔
      v = x₁ ∨ ∃ (s : Fin (T - 1)) (j : Fin b),
        s.1 < t.1 ∧ L.runReplies x₁ g oracle s j = some v :=
  .rfl

/-- `observedPoints` is finite at every round. -/
lemma observedPoints_finite (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : (L.observedPoints x₁ g oracle t).Finite := by
  refine (Set.finite_singleton x₁).union ?_
  let f : Fin (T - 1) × Fin b → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦
    if p.1.1 < t.1 then
      match L.runReplies x₁ g oracle p.1 p.2 with
      | some v => {v}
      | none => ∅
    else ∅
  have hsub : {v | ∃ (s : Fin (T - 1)) (j : Fin b),
      s.1 < t.1 ∧ L.runReplies x₁ g oracle s j = some v} ⊆
      ⋃ p : Fin (T - 1) × Fin b, f p := by
    rintro v ⟨s, j, hst, hsj⟩
    refine Set.mem_iUnion.mpr ⟨(s, j), ?_⟩
    simp [f, hst, hsj]
  refine (Set.finite_iUnion fun p ↦ ?_).subset hsub
  dsimp [f]
  split_ifs
  · cases L.runReplies x₁ g oracle p.1 p.2 <;> simp
  · exact Set.finite_empty

/-- Convex hull `ℋ_t` of `x₁` and all oracle replies observed before round `t`. -/
def observedHull (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (L.observedPoints x₁ g oracle t)

/-- Definitional formula for `observedHull`. -/
lemma observedHull_def (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) :
    L.observedHull x₁ g oracle t = convexHull ℝ (L.observedPoints x₁ g oracle t) :=
  rfl

/-- A deterministic learner is *uniformly feasible* for `(L_grad, D)` if for every admissible
domain `C` of diameter at most `D`, every exact LMO `oracle` on `C`, every initial point `x₁ ∈ C`,
and every `L_grad`-bounded gradient sequence `g`, all played points lie in `C`. -/
def IsUniformlyFeasible (L_learn : DeterministicLearner T b d) (L_grad D : ℝ) : Prop :=
  ∀ (C : Set (EuclideanSpace ℝ (Fin d)))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d)),
    IsAdmissibleDomain D C → IsExactLMO C oracle → x₁ ∈ C → IsAdmissibleGradientSeq L_grad g →
    ∀ t : Fin T, L_learn.runDecisions x₁ g oracle t ∈ C

/-- Definitional equality for `IsUniformlyFeasible`. -/
lemma isUniformlyFeasible_def (L_learn : DeterministicLearner T b d) (L_grad D : ℝ) :
    L_learn.IsUniformlyFeasible L_grad D =
      ∀ (C : Set (EuclideanSpace ℝ (Fin d)))
        (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d)),
        IsAdmissibleDomain D C → IsExactLMO C oracle → x₁ ∈ C → IsAdmissibleGradientSeq L_grad g →
        ∀ t : Fin T, L_learn.runDecisions x₁ g oracle t ∈ C :=
  rfl

private lemma runReplies_agree_of_oracle_agree (L : DeterministicLearner T b d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : Fin T → EuclideanSpace ℝ (Fin d))
    (oracle oracle' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ)
    (hagree : ∀ (s : Fin (T - 1)) (j : Fin b) (q : EuclideanSpace ℝ (Fin d)),
      s.1 < k → L.issuedQuery x₁ g oracle s j = some q → oracle' q = oracle q) :
    ∀ (s : Fin (T - 1)), s.1 < k →
      runRepliesUpTo L x₁ g oracle' k s = runRepliesUpTo L x₁ g oracle k s := by
  have hprefix : ∀ (m : ℕ), m ≤ k →
      ∀ (s : Fin (T - 1)), s.1 < m →
        runRepliesUpTo L x₁ g oracle' m s = runRepliesUpTo L x₁ g oracle m s := by
    intro m
    induction m with
    | zero => intro _ s hs; omega
    | succ m ih =>
        intro hm s hs
        simp only [runRepliesUpTo]
        split_ifs with hm_lt
        · have hround : ∀ (r : ℕ) (hr : r ≤ b),
              ∀ (s' : Fin (T - 1)) (l : Fin b),
                (s'.1 < m ∨ (s' = ⟨m, hm_lt⟩ ∧ l.1 < r)) →
                runRoundAux L x₁ g oracle' ⟨m, hm_lt⟩ r hr
                  (runRepliesUpTo L x₁ g oracle' m) s' l =
                runRoundAux L x₁ g oracle ⟨m, hm_lt⟩ r hr
                  (runRepliesUpTo L x₁ g oracle m) s' l := by
            intro r
            induction r with
            | zero =>
                intro _ s' l hsl
                rcases hsl with hs' | ⟨_, hl⟩
                · exact congrFun (ih (Nat.le_of_succ_le hm) s' hs') l
                · omega
            | succ r ihr =>
                intro hr s' l hsl
                simp only [runRoundAux]
                by_cases hcur : s' = ⟨m, hm_lt⟩ ∧ l = ⟨r, hr⟩
                · rcases hcur with ⟨rfl, rfl⟩
                  simp only [true_and, ↓reduceIte]
                  have hq_eq :
                      L.query ⟨m, hm_lt⟩ ⟨r, hr⟩ x₁ (roundPrefixGrad g ⟨m, hm_lt⟩)
                        (runRoundAux L x₁ g oracle' ⟨m, hm_lt⟩ r (Nat.le_of_succ_le hr)
                          (runRepliesUpTo L x₁ g oracle' m)) =
                      L.query ⟨m, hm_lt⟩ ⟨r, hr⟩ x₁ (roundPrefixGrad g ⟨m, hm_lt⟩)
                        (runRoundAux L x₁ g oracle ⟨m, hm_lt⟩ r (Nat.le_of_succ_le hr)
                          (runRepliesUpTo L x₁ g oracle m)) :=
                    L.query_causal ⟨m, hm_lt⟩ ⟨r, hr⟩ x₁ (roundPrefixGrad g ⟨m, hm_lt⟩) _ _
                      fun s₀ k₀ hsk₀ ↦ ihr (Nat.le_of_succ_le hr) s₀ k₀ (by
                        rcases hsk₀ with h | ⟨rfl, hk₀⟩
                        · exact Or.inl h
                        · exact Or.inr ⟨rfl, hk₀⟩)
                  have hq_orig :
                      L.query ⟨m, hm_lt⟩ ⟨r, hr⟩ x₁ (roundPrefixGrad g ⟨m, hm_lt⟩)
                        (runRoundAux L x₁ g oracle ⟨m, hm_lt⟩ r (Nat.le_of_succ_le hr)
                          (runRepliesUpTo L x₁ g oracle m)) =
                        L.issuedQuery x₁ g oracle ⟨m, hm_lt⟩ ⟨r, hr⟩ := rfl
                  rw [hq_eq, hq_orig]
                  cases hq : L.issuedQuery x₁ g oracle ⟨m, hm_lt⟩ ⟨r, hr⟩ with
                  | none => simp
                  | some q =>
                      simp only [Option.map_some]
                      exact congrArg some (hagree ⟨m, hm_lt⟩ ⟨r, hr⟩ q (Nat.lt_of_succ_le hm) hq)
                · simp only [hcur, ↓reduceIte]
                  refine ihr (Nat.le_of_succ_le hr) s' l ?_
                  rcases hsl with h | ⟨rfl, hl⟩
                  · exact Or.inl h
                  · refine Or.inr ⟨rfl, ?_⟩
                    have hne : l.1 ≠ r := fun h ↦ hcur ⟨rfl, Fin.ext h⟩
                    omega
          by_cases hsm : s.1 < m
          · funext l; exact hround b le_rfl s l (Or.inl hsm)
          · have hseq : s.1 = m := by omega
            funext l; exact hround b le_rfl s l (Or.inr ⟨Fin.ext hseq, l.2⟩)
        · exact ih (Nat.le_of_succ_le hm) s (by omega)
  exact hprefix k le_rfl

/-- **Lemma 1 (Feasibility from the observed points, `lem-hull`)**:
Every uniformly feasible deterministic learner plays `x_t ∈ observedHull_t` for every `t`. -/
theorem played_mem_observedHull {L_learn : DeterministicLearner T b d} {L_grad D : ℝ}
    (hfeas : L_learn.IsUniformlyFeasible L_grad D)
    {C : Set (EuclideanSpace ℝ (Fin d))}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₁ : EuclideanSpace ℝ (Fin d)} {g : Fin T → EuclideanSpace ℝ (Fin d)}
    (hC : IsAdmissibleDomain D C) (hor : IsExactLMO C oracle) (hx₁ : x₁ ∈ C)
    (hg : IsAdmissibleGradientSeq L_grad g) (t : Fin T) :
    L_learn.runDecisions x₁ g oracle t ∈ L_learn.observedHull x₁ g oracle t := by
  classical
  let Ht := L_learn.observedHull x₁ g oracle t
  have hobs_sub : L_learn.observedPoints x₁ g oracle t ⊆ C := by
    rintro v (rfl | ⟨s, j, _, hsj⟩)
    · exact hx₁
    · rw [L_learn.runReplies_apply] at hsj
      cases hq : L_learn.issuedQuery x₁ g oracle s j with
      | none => simp [hq] at hsj
      | some q =>
          simp only [hq, Option.map_some, Option.some.injEq] at hsj
          rw [← hsj]
          exact hor.mem q
  have hHt_sub : Ht ⊆ C := convexHull_min hobs_sub hC.2.2.1
  have hHt_ne : Ht.Nonempty :=
    ⟨x₁, subset_convexHull ℝ _ (L_learn.mem_observedPoints_self x₁ g oracle t)⟩
  have hHt_comp : IsCompact Ht :=
    (L_learn.observedPoints_finite x₁ g oracle t).isCompact_convexHull ℝ
  have hHt_conv : Convex ℝ Ht := convex_convexHull ℝ _
  have hHt_diam : Metric.diam Ht ≤ D := by
    calc Metric.diam Ht ≤ Metric.diam C := Metric.diam_mono hHt_sub hC.2.1.isBounded
      _ ≤ D := hC.2.2.2
  have hHt_adm : IsAdmissibleDomain D Ht := ⟨hHt_ne, hHt_comp, hHt_conv, hHt_diam⟩
  have hx₁_Ht : x₁ ∈ Ht := subset_convexHull ℝ _ (L_learn.mem_observedPoints_self x₁ g oracle t)
  have hmin_exists : ∀ q : EuclideanSpace ℝ (Fin d),
      ∃ v ∈ Ht, IsMinOn (fun y ↦ inner ℝ q y) Ht v := fun q ↦
    hHt_comp.exists_isMinOn hHt_ne
      (Continuous.inner continuous_const continuous_id).continuousOn
  let seenQuery : EuclideanSpace ℝ (Fin d) → Prop := fun q ↦
    ∃ (s : Fin (T - 1)) (j : Fin b), s.1 < t.1 ∧ L_learn.issuedQuery x₁ g oracle s j = some q
  let oracle' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun q ↦
    if seenQuery q then oracle q else (hmin_exists q).choose
  have hor' : IsExactLMO Ht oracle' := by
    intro q
    by_cases hq : seenQuery q
    · simp only [oracle', hq, ↓reduceIte]
      rcases hq with ⟨s, j, hst, hsq⟩
      have hmem_obs : oracle q ∈ L_learn.observedPoints x₁ g oracle t := by
        refine Or.inr ⟨s, j, hst, ?_⟩
        rw [L_learn.runReplies_apply, hsq]
        rfl
      refine ⟨subset_convexHull ℝ _ hmem_obs, fun v hv ↦ hor.le q (hHt_sub hv)⟩
    · simp only [oracle', hq, ↓reduceIte]
      exact ⟨(hmin_exists q).choose_spec.1, fun v hv ↦ (hmin_exists q).choose_spec.2 hv⟩
  have hagree : ∀ (s : Fin (T - 1)) (j : Fin b) (q : EuclideanSpace ℝ (Fin d)),
      s.1 < t.1 → L_learn.issuedQuery x₁ g oracle s j = some q → oracle' q = oracle q := by
    intro s j q hst hsq
    have hq : seenQuery q := ⟨s, j, hst, hsq⟩
    simp [oracle', hq]
  have hrep_eq : ∀ s : Fin (T - 1), s.1 < t.1 →
      L_learn.runReplies x₁ g oracle' s = L_learn.runReplies x₁ g oracle s := by
    intro s hst
    have htle : t.1 ≤ T - 1 := by omega
    rw [L_learn.runReplies_eq_runRepliesUpTo x₁ g oracle' s hst htle,
      L_learn.runReplies_eq_runRepliesUpTo x₁ g oracle s hst htle]
    exact runReplies_agree_of_oracle_agree L_learn x₁ g oracle oracle' t.1 hagree s hst
  have hdec_eq : L_learn.runDecisions x₁ g oracle' t = L_learn.runDecisions x₁ g oracle t := by
    cases ht0 : t.1 with
    | zero =>
        have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
        rw [ht_eq]
        rfl
    | succ m =>
        have ht_eq : t = ⟨m + 1, by omega⟩ := Fin.ext ht0
        rw [ht_eq, runDecisions_succ, runDecisions_succ]
        exact L_learn.decide_causal ⟨m, by omega⟩ x₁ _ _ _ fun s hs ↦
          hrep_eq s (by
            have hle : s.1 ≤ m := hs
            omega)
  rw [← hdec_eq]
  exact hfeas Ht oracle' x₁ g hHt_adm hor' hx₁_Ht hg t

end DeterministicLearner

end DeterministicLearnerModel

section FixedSchedules

/-- A deterministic one-call fixed-coefficient schedule (`\eqref{eq-model}`) over horizon `T`,
with arrays `η, β, γ` satisfying `γ t s ≥ 0` and `∑ s, γ t s ≤ 1`. -/
@[ext]
structure FixedSchedule (T : ℕ) where
  /-- Gradient coefficients `η_{ts}` for query `q_t` (`0 ≤ t < T - 1`, nonzero only for `s ≤ t`). -/
  eta : Fin (T - 1) → Fin T → ℝ
  /-- Previous-output coefficients `β_{ts}` for query `q_t` (`0 ≤ t < T - 1`, `s < t`). -/
  beta : Fin (T - 1) → Fin (T - 1) → ℝ
  /-- Decision convex-combination weights `γ_{ts}` for iterate `x_t` (`0 ≤ t < T`, `s < t`). -/
  gamma : Fin T → Fin (T - 1) → ℝ
  /-- Causal support of `η`: `η_{ts} = 0` whenever `t < s`. -/
  eta_causal : ∀ t : Fin (T - 1), ∀ s : Fin T, t.1 < s.1 → eta t s = 0
  /-- Causal support of `β`: `β_{ts} = 0` whenever `t ≤ s`. -/
  beta_causal : ∀ t : Fin (T - 1), ∀ s : Fin (T - 1), t.1 ≤ s.1 → beta t s = 0
  /-- Causal support of `γ`: `γ_{ts} = 0` whenever `t ≤ s`. -/
  gamma_causal : ∀ t : Fin T, ∀ s : Fin (T - 1), t.1 ≤ s.1 → gamma t s = 0
  /-- Nonnegativity of decision weights `γ_{ts} ≥ 0`. -/
  gamma_nonneg : ∀ t : Fin T, ∀ s : Fin (T - 1), 0 ≤ gamma t s
  /-- Sub-convex-combination condition `∑ s, γ_{ts} ≤ 1`. -/
  gamma_sum_le_one : ∀ t : Fin T, ∑ s : Fin (T - 1), gamma t s ≤ 1

namespace FixedSchedule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Chronological output transcript `v_0, ..., v_{T-2}` of a `FixedSchedule` on initial point
`x₁`, gradients `g`, and oracle `oracle`. -/
def runOutputsAux {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E)
    (oracle : E → E) : (k : ℕ) → k ≤ T - 1 → Fin (T - 1) → E
  | 0, _ => fun _ ↦ x₁
  | k + 1, hk =>
      let prev := runOutputsAux S x₁ g oracle k (Nat.le_of_succ_le hk)
      let t : Fin (T - 1) := ⟨k, hk⟩
      let q : E := (∑ s : Fin T, S.eta t s • g s) + ∑ s : Fin (T - 1), S.beta t s • (prev s - x₁)
      let vt := oracle q
      fun r ↦ if r = t then vt else prev r

/-- Sequence of oracle outputs `v_t` produced by `S` against `(x₁, g, oracle)`. -/
def runOutputs {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E) (oracle : E → E) :
    Fin (T - 1) → E :=
  S.runOutputsAux x₁ g oracle (T - 1) le_rfl

/-- Definitional formula for `FixedSchedule.runOutputs`. -/
lemma runOutputs_def {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E) (oracle : E → E) :
    S.runOutputs x₁ g oracle = S.runOutputsAux x₁ g oracle (T - 1) le_rfl :=
  rfl

private lemma runOutputsAux_eq_of_lt {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E)
    (oracle : E → E) :
    ∀ (k : ℕ) (hk : k ≤ T - 1) (r : Fin (T - 1)), r.1 < k →
      S.runOutputsAux x₁ g oracle (T - 1) le_rfl r = S.runOutputsAux x₁ g oracle k hk r := by
  have hmono : ∀ (m n : ℕ) (hmn : m ≤ n) (hn : n ≤ T - 1) (r : Fin (T - 1)), r.1 < m →
      S.runOutputsAux x₁ g oracle n hn r =
        S.runOutputsAux x₁ g oracle m (hmn.trans hn) r := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _ _; rfl
    | step hle ih =>
        rename_i k
        intro hk r hr
        simp only [runOutputsAux]
        have hne : r ≠ ⟨k, hk⟩ := fun heq ↦ by
          have hval : r.1 = k := congrArg Fin.val heq
          exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hr hle) hval
        simp only [hne, ↓reduceIte]
        exact ih (Nat.le_of_succ_le hk) r hr
  intro k hk r hr
  exact hmono k (T - 1) hk le_rfl r hr

/-- Query `q_t` issued by `S` at round `t : Fin (T - 1)`. -/
def runQuery {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (t : Fin (T - 1)) : E :=
  (∑ s : Fin T, S.eta t s • g s) +
    ∑ s : Fin (T - 1), S.beta t s • (S.runOutputs x₁ g oracle s - x₁)

/-- Definitional formula for `FixedSchedule.runQuery`. -/
lemma runQuery_def {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (t : Fin (T - 1)) :
    S.runQuery x₁ g oracle t =
      (∑ s : Fin T, S.eta t s • g s) +
        ∑ s : Fin (T - 1), S.beta t s • (S.runOutputs x₁ g oracle s - x₁) :=
  rfl

/-- Each oracle output `runOutputs t` equals `oracle (runQuery t)`. -/
lemma runOutputs_apply {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (t : Fin (T - 1)) :
    S.runOutputs x₁ g oracle t = oracle (S.runQuery x₁ g oracle t) := by
  rw [runOutputs_def, S.runOutputsAux_eq_of_lt x₁ g oracle (t.1 + 1) t.2 t (Nat.lt_succ_self t.1)]
  simp only [runOutputsAux, ↓reduceIte]
  congr 1
  rw [runQuery_def]
  have ht_eq : (⟨t.1, t.2⟩ : Fin (T - 1)) = t := rfl
  rw [ht_eq]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hst : s.1 < t.1
  · rw [S.runOutputs_def, S.runOutputsAux_eq_of_lt x₁ g oracle t.1 t.2.le s hst]
  · rw [S.beta_causal t s (by omega), zero_smul, zero_smul]

/-- Decision `x_t` played by `S` at round `t : Fin T`. -/
def runDecision {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (t : Fin T) : E :=
  x₁ + ∑ s : Fin (T - 1), S.gamma t s • (S.runOutputs x₁ g oracle s - x₁)

/-- Definitional formula for `FixedSchedule.runDecision`. -/
lemma runDecision_def {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E) (oracle : E → E)
    (t : Fin T) :
    S.runDecision x₁ g oracle t =
      x₁ + ∑ s : Fin (T - 1), S.gamma t s • (S.runOutputs x₁ g oracle s - x₁) :=
  rfl

/-- Every decision of a `FixedSchedule` lies in any convex set containing `x₁` and the replies. -/
lemma runDecision_mem_convex {T : ℕ} (S : FixedSchedule T) (x₁ : E) (g : Fin T → E)
    (oracle : E → E) (C : Set E) (hC : Convex ℝ C) (hx₁ : x₁ ∈ C)
    (hv : ∀ s : Fin (T - 1), S.runOutputs x₁ g oracle s ∈ C) (t : Fin T) :
    S.runDecision x₁ g oracle t ∈ C := by
  let w₀ : ℝ := 1 - ∑ s : Fin (T - 1), S.gamma t s
  have hw₀ : 0 ≤ w₀ := sub_nonneg.mpr (S.gamma_sum_le_one t)
  have hsum : w₀ + ∑ s : Fin (T - 1), S.gamma t s = 1 := by simp [w₀]
  have heq : S.runDecision x₁ g oracle t =
      w₀ • x₁ + ∑ s : Fin (T - 1), S.gamma t s • S.runOutputs x₁ g oracle s := by
    simp only [runDecision_def, w₀, sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul]
    abel
  rw [heq]
  let idx := Option (Fin (T - 1))
  let w : idx → ℝ := fun
    | none => w₀
    | some s => S.gamma t s
  let z : idx → E := fun
    | none => x₁
    | some s => S.runOutputs x₁ g oracle s
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset idx), 0 ≤ w i := by
    rintro (_ | s) _
    · exact hw₀
    · exact S.gamma_nonneg t s
  have hw_sum : ∑ i ∈ (Finset.univ : Finset idx), w i = 1 := by
    rw [Fintype.sum_option]
    exact hsum
  have hz_mem : ∀ i ∈ (Finset.univ : Finset idx), z i ∈ C := by
    rintro (_ | s) _
    · exact hx₁
    · exact hv s
  have hmem := hC.sum_mem hw_nonneg hw_sum hz_mem
  have hsum_eq :
      (∑ i : idx, w i • z i) =
        w₀ • x₁ + ∑ s : Fin (T - 1), S.gamma t s • S.runOutputs x₁ g oracle s := by
    rw [Fintype.sum_option]
  rwa [hsum_eq] at hmem

/-- Rescaled fixed schedule `((L/D) η, β, γ)` used when restoring general `(L, D)` from `L=D=1`. -/
def rescaleEta {T : ℕ} (S : FixedSchedule T) (c : ℝ) : FixedSchedule T where
  eta t s := c * S.eta t s
  beta := S.beta
  gamma := S.gamma
  eta_causal t s hts := by rw [S.eta_causal t s hts, mul_zero]
  beta_causal := S.beta_causal
  gamma_causal := S.gamma_causal
  gamma_nonneg := S.gamma_nonneg
  gamma_sum_le_one := S.gamma_sum_le_one

@[simp]
lemma rescaleEta_eta {T : ℕ} (S : FixedSchedule T) (c : ℝ) (t : Fin (T - 1)) (s : Fin T) :
    (S.rescaleEta c).eta t s = c * S.eta t s := rfl

@[simp]
lemma rescaleEta_beta {T : ℕ} (S : FixedSchedule T) (c : ℝ) : (S.rescaleEta c).beta = S.beta := rfl

@[simp]
lemma rescaleEta_gamma {T : ℕ} (S : FixedSchedule T) (c : ℝ) :
    (S.rescaleEta c).gamma = S.gamma := rfl

end FixedSchedule

/-- Step-size parameter `θ` for the tuned online Frank--Wolfe schedule
(`Section \ref{sec-strict}`). -/
def tunedTheta (T : ℕ) (L D : ℝ) : ℝ :=
  (3 : ℝ) ^ ((3 : ℝ) / 4) * D / (2 * L * (T : ℝ) ^ ((3 : ℝ) / 4))

/-- Definitional formula for `tunedTheta`. -/
lemma tunedTheta_def (T : ℕ) (L D : ℝ) :
    tunedTheta T L D = (3 : ℝ) ^ ((3 : ℝ) / 4) * D / (2 * L * (T : ℝ) ^ ((3 : ℝ) / 4)) := rfl

/-- Step-size parameter `σ` for the tuned online Frank--Wolfe schedule
(`Section \ref{sec-strict}`). -/
def tunedSigma (T : ℕ) : ℝ :=
  min 1 (Real.sqrt (3 / (T : ℝ)))

/-- Definitional formula for `tunedSigma`. -/
lemma tunedSigma_def (T : ℕ) : tunedSigma T = min 1 (Real.sqrt (3 / (T : ℝ))) := rfl

private lemma sum_geom_prefix_eq (σ : ℝ) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, σ * (1 - σ) ^ (k - 1 - i)) = 1 - (1 - σ) ^ k
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ]
      have hsub : k + 1 - 1 - k = 0 := by omega
      rw [hsub, pow_zero, mul_one]
      have hterm : ∀ i ∈ Finset.range k,
          σ * (1 - σ) ^ (k + 1 - 1 - i) = (1 - σ) * (σ * (1 - σ) ^ (k - 1 - i)) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have heq : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
        rw [heq, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_geom_prefix_eq σ k]
      ring

/-- The tuned online Frank--Wolfe schedule of Weibel et al. (`Section \ref{sec-strict}`):
`η_{ts} = θ` for `s ≤ t`, `β_{ts} = γ_{ts} = σ (1 - σ)^{t - 1 - s}` for `s < t`. -/
def tunedSchedule (T : ℕ) (L D : ℝ) : FixedSchedule T where
  eta t s := if s.1 ≤ t.1 then tunedTheta T L D else 0
  beta t s := if s.1 < t.1 then tunedSigma T * (1 - tunedSigma T) ^ (t.1 - 1 - s.1) else 0
  gamma t s := if s.1 < t.1 then tunedSigma T * (1 - tunedSigma T) ^ (t.1 - 1 - s.1) else 0
  eta_causal t s hts := by simp [show ¬ s.1 ≤ t.1 by omega]
  beta_causal t s hts := by simp [show ¬ s.1 < t.1 by omega]
  gamma_causal t s hts := by simp [show ¬ s.1 < t.1 by omega]
  gamma_nonneg t s := by
    split_ifs
    · have hσ0 : 0 ≤ tunedSigma T := le_min zero_le_one (Real.sqrt_nonneg _)
      have hσ1 : tunedSigma T ≤ 1 := min_le_left _ _
      exact mul_nonneg hσ0 (pow_nonneg (sub_nonneg.mpr hσ1) _)
    · exact le_rfl
  gamma_sum_le_one t := by
    have hσ0 : 0 ≤ tunedSigma T := le_min zero_le_one (Real.sqrt_nonneg _)
    have hσ1 : tunedSigma T ≤ 1 := min_le_left _ _
    let σ := tunedSigma T
    have hsum_eq :
        (∑ s : Fin (T - 1), if s.1 < t.1 then σ * (1 - σ) ^ (t.1 - 1 - s.1) else 0) =
          ∑ i ∈ Finset.range t.1, σ * (1 - σ) ^ (t.1 - 1 - i) := by
      have hfin : (∑ s : Fin (T - 1),
          if s.1 < t.1 then σ * (1 - σ) ^ (t.1 - 1 - s.1) else 0) =
          ∑ i ∈ Finset.range (T - 1),
            if i < t.1 then σ * (1 - σ) ^ (t.1 - 1 - i) else 0 :=
        Fin.sum_univ_eq_sum_range (fun i ↦ if i < t.1 then σ * (1 - σ) ^ (t.1 - 1 - i) else 0)
          (T - 1)
      rw [hfin, ← Finset.sum_filter]
      have hflt : Finset.filter (fun i ↦ i < t.1) (Finset.range (T - 1)) = Finset.range t.1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hi⟩; exact hi
        · intro hi; exact ⟨by omega, hi⟩
      rw [hflt]
    change (∑ s : Fin (T - 1), if s.1 < t.1 then σ * (1 - σ) ^ (t.1 - 1 - s.1) else 0) ≤ 1
    rw [hsum_eq, sum_geom_prefix_eq σ t.1]
    have hpow : 0 ≤ (1 - σ) ^ t.1 := pow_nonneg (sub_nonneg.mpr hσ1) t.1
    linarith

/-- Evaluation of `tunedSchedule.eta` on `t, s`. -/
@[simp]
lemma tunedSchedule_eta (T : ℕ) (L D : ℝ) (t : Fin (T - 1)) (s : Fin T) :
    (tunedSchedule T L D).eta t s = if s.1 ≤ t.1 then tunedTheta T L D else 0 := rfl

/-- Evaluation of `tunedSchedule.beta` on `t, s`. -/
@[simp]
lemma tunedSchedule_beta (T : ℕ) (L D : ℝ) (t s : Fin (T - 1)) :
    (tunedSchedule T L D).beta t s =
      if s.1 < t.1 then tunedSigma T * (1 - tunedSigma T) ^ (t.1 - 1 - s.1) else 0 := rfl

/-- Evaluation of `tunedSchedule.gamma` on `t, s`. -/
@[simp]
lemma tunedSchedule_gamma (T : ℕ) (L D : ℝ) (t : Fin T) (s : Fin (T - 1)) :
    (tunedSchedule T L D).gamma t s =
      if s.1 < t.1 then tunedSigma T * (1 - tunedSigma T) ^ (t.1 - 1 - s.1) else 0 := rfl

/-- Diagonal gradient coefficient `η_{t,t}` of `tunedSchedule` is strictly positive for
`T ≥ 1, L > 0, D > 0`. -/
lemma tunedTheta_pos {T : ℕ} (hT : 1 ≤ T) {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    0 < tunedTheta T L D := by
  rw [tunedTheta_def]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  positivity

/-- Diagonal gradient coefficient `(tunedSchedule T L D).eta t ⟨t.1, _⟩ ≠ 0` when `L > 0, D > 0`. -/
lemma tunedSchedule_eta_diag_ne_zero {T : ℕ} (hT : 1 ≤ T) {L D : ℝ} (hL : 0 < L) (hD : 0 < D)
    (t : Fin (T - 1)) :
    (tunedSchedule T L D).eta t ⟨t.1, by omega⟩ ≠ 0 := by
  simp only [tunedSchedule_eta, le_refl, ↓reduceIte]
  exact (tunedTheta_pos hT hL hD).ne'

end FixedSchedules

end Papers.arxiv_2609_38375
