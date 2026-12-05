module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Song, Haotian Xu, Xikun Zhang,
   Lidong Bing, "Bellman Policy Optimization", arXiv:2609.15987 (v1),
   https://arxiv.org/abs/2609.15987v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15987.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preliminaries: Episodic Autoregressive MDP, Bellman Equations, and Trajectory Residuals

This module formalizes the episodic autoregressive MDP, canonical completion `PMF`, Bellman
equations with terminal rewards, and token- and trajectory-level Policy Mirror Descent (PMD)
residuals for *Bellman Policy Optimization* (`arXiv:2609.15987v1`) on top of
`Papers.arxiv_2609_15987.Defs`.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_15987

variable {V : Type*}

/-! ### Termination and Valid Completions -/

/-- A response prefix `pref` is terminal if it contains `eos` or has length at least `T_max`. -/
def isTerminalPrefix (eos : V) (T_max : ℕ) (pref : List V) : Prop :=
  eos ∈ pref ∨ T_max ≤ pref.length
/-- Unfolding lemma for `isTerminalPrefix`. -/
theorem isTerminalPrefix_def (eos : V) (T_max : ℕ) (pref : List V) :
    isTerminalPrefix eos T_max pref ↔ eos ∈ pref ∨ T_max ≤ pref.length := Iff.rfl

/-- An episodic state `s = (x, y_{< t})` is terminal when its response prefix is terminal. -/
def State.isTerminal (s : State V) (eos : V) (T_max : ℕ) : Prop :=
  isTerminalPrefix eos T_max s.prefixTokens
/-- Unfolding lemma for `State.isTerminal`. -/
theorem State.isTerminal_def (s : State V) (eos : V) (T_max : ℕ) :
    s.isTerminal eos T_max ↔ isTerminalPrefix eos T_max s.prefixTokens := Iff.rfl

private theorem pairwiseDisjoint_map_cons [Fintype V] (f : V → Finset (List V)) :
    (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint
      (fun a : V ↦ (f a).map ⟨List.cons a, List.cons_injective⟩) := by
  intro a₁ _ a₂ _ hne
  exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    rw [Finset.mem_map] at hw₁ hw₂; rcases hw₁ with ⟨_, _, rfl⟩; rcases hw₂ with ⟨_, _, hc⟩
    exact hne (List.cons.inj hc).1.symm

private noncomputable def validCompletionsAux [Fintype V] (eos : V) (T_max : ℕ) :
    ℕ → List V → Finset (List V)
  | 0, _ => {[]}
  | k + 1, pref => by
      classical
      exact if isTerminalPrefix eos T_max pref then {[]}
        else Finset.univ.disjiUnion
          (fun a : V ↦
            (validCompletionsAux eos T_max k (pref ++ [a])).map ⟨List.cons a, List.cons_injective⟩)
          (pairwiseDisjoint_map_cons fun a ↦ validCompletionsAux eos T_max k (pref ++ [a]))

/-- The finite set of valid completion token sequences `z` from a response prefix `pref`. -/
noncomputable def validCompletions [Fintype V] (eos : V) (T_max : ℕ) (pref : List V) :
    Finset (List V) :=
  validCompletionsAux eos T_max (T_max - pref.length) pref

/-- The finite set of complete valid responses `y` generated from the empty prefix. -/
noncomputable def validResponses [Fintype V] (eos : V) (T_max : ℕ) : Finset (List V) :=
  validCompletions eos T_max []
/-- Unfolding lemma for `validResponses`. -/
theorem validResponses_def [Fintype V] (eos : V) (T_max : ℕ) :
    validResponses eos T_max = validCompletions eos T_max [] := by rw [validResponses]

/-- From any terminal prefix, the only valid completion is the empty suffix `[]`. -/
theorem validCompletions_of_isTerminal [Fintype V] {eos : V} {T_max : ℕ} {pref : List V}
    (h : isTerminalPrefix eos T_max pref) : validCompletions eos T_max pref = {[]} := by
  rw [validCompletions]; rcases T_max - pref.length with _ | k <;> simp [validCompletionsAux, h]

private theorem validCompletions_eq_disjiUnion [Fintype V] {eos : V} {T_max : ℕ} {pref : List V}
    (h : ¬ isTerminalPrefix eos T_max pref) :
    validCompletions eos T_max pref =
      Finset.univ.disjiUnion
        (fun a : V ↦
          (validCompletions eos T_max (pref ++ [a])).map ⟨List.cons a, List.cons_injective⟩)
        (pairwiseDisjoint_map_cons fun a ↦ validCompletions eos T_max (pref ++ [a])) := by
  have hlen : pref.length < T_max := by rw [isTerminalPrefix_def, not_or, not_le] at h; exact h.2
  have hfuel : T_max - pref.length = (T_max - (pref.length + 1)) + 1 := by omega
  rw [validCompletions, hfuel, validCompletionsAux]; simp only [h, ↓reduceIte]
  ext z; simp [validCompletions]

/-- Membership characterization of `validCompletions` at a non-terminal prefix. -/
theorem mem_validCompletions_of_not_isTerminal [Fintype V] {eos : V} {T_max : ℕ} {pref z : List V}
    (h : ¬ isTerminalPrefix eos T_max pref) :
    z ∈ validCompletions eos T_max pref ↔
      ∃ a w, w ∈ validCompletions eos T_max (pref ++ [a]) ∧ z = a :: w := by
  rw [validCompletions_eq_disjiUnion h]
  simp [eq_comm]

/-- Summing over `validCompletions` at a non-terminal prefix splits by the first token. -/
theorem sum_validCompletions_of_not_isTerminal {β : Type*} [Fintype V] [AddCommMonoid β]
    {eos : V} {T_max : ℕ} {pref : List V} (h : ¬ isTerminalPrefix eos T_max pref)
    (g : List V → β) :
    ∑ w ∈ validCompletions eos T_max pref, g w =
      ∑ a : V, ∑ z ∈ validCompletions eos T_max (pref ++ [a]), g (a :: z) := by
  rw [validCompletions_eq_disjiUnion h, Finset.sum_disjiUnion]; simp

private theorem length_le_of_mem_validCompletionsAux [Fintype V] {eos : V} {T_max : ℕ} :
    ∀ {k : ℕ} {pref z : List V}, z ∈ validCompletionsAux eos T_max k pref → z.length ≤ k
  | 0, _, z, hz => by rw [validCompletionsAux, Finset.mem_singleton] at hz; subst hz; simp
  | k + 1, pref, z, hz => by
    rw [validCompletionsAux] at hz; split_ifs at hz with hterm
    · rw [Finset.mem_singleton] at hz; subst hz; simp
    · rw [Finset.mem_disjiUnion] at hz; rcases hz with ⟨a, _, hz⟩
      rw [Finset.mem_map] at hz; rcases hz with ⟨w, hw, rfl⟩
      simpa using Nat.succ_le_succ (length_le_of_mem_validCompletionsAux hw)

/-- Every valid completion from `pref` has length at most `T_max - pref.length`. -/
theorem length_le_of_mem_validCompletions [Fintype V] {eos : V} {T_max : ℕ} {pref z : List V}
    (hz : z ∈ validCompletions eos T_max pref) : z.length ≤ T_max - pref.length :=
  length_le_of_mem_validCompletionsAux hz

/-- Every valid response has length at most `T_max`. -/
theorem length_le_of_mem_validResponses [Fintype V] {eos : V} {T_max : ℕ} {y : List V}
    (hy : y ∈ validResponses eos T_max) : y.length ≤ T_max := by
  rw [validResponses_def] at hy; simpa using length_le_of_mem_validCompletions hy

private theorem isTerminalPrefix_append_of_mem_validCompletionsAux [Fintype V]
    {eos : V} {T_max : ℕ} :
    ∀ {k : ℕ} {pref z : List V},
      T_max ≤ pref.length + k → z ∈ validCompletionsAux eos T_max k pref →
      isTerminalPrefix eos T_max (pref ++ z)
  | 0, pref, z, hlen, hz => by
    rw [validCompletionsAux, Finset.mem_singleton] at hz; subst hz
    rw [List.append_nil]; right; omega
  | k + 1, pref, z, hlen, hz => by
    rw [validCompletionsAux] at hz; split_ifs at hz with hterm
    · rw [Finset.mem_singleton] at hz; subst hz; simpa using hterm
    · rw [Finset.mem_disjiUnion] at hz; rcases hz with ⟨a, _, hz⟩
      rw [Finset.mem_map] at hz; rcases hz with ⟨z', hz', rfl⟩
      have hlen' : T_max ≤ (pref ++ [a]).length + k := by simp; omega
      simpa [List.append_assoc] using isTerminalPrefix_append_of_mem_validCompletionsAux hlen' hz'

/-- Appending any valid completion from `pref` produces a terminal prefix. -/
theorem isTerminalPrefix_append_of_mem_validCompletions [Fintype V] {eos : V} {T_max : ℕ}
    {pref z : List V} (hz : z ∈ validCompletions eos T_max pref) :
    isTerminalPrefix eos T_max (pref ++ z) :=
  isTerminalPrefix_append_of_mem_validCompletionsAux (by omega) hz

/-- Every proper prefix `pref ++ z.take t` (`t < z.length`) along a valid completion is
non-terminal. -/
theorem not_isTerminalPrefix_take_of_mem_validCompletions [Fintype V] {eos : V} {T_max : ℕ}
    {pref z : List V} (hz : z ∈ validCompletions eos T_max pref) {t : ℕ} (ht : t < z.length) :
    ¬ isTerminalPrefix eos T_max (pref ++ z.take t) := by
  induction z generalizing pref t with
  | nil => simp at ht
  | cons a z' ih =>
    have hnot : ¬ isTerminalPrefix eos T_max pref := fun hterm ↦ by
      rw [validCompletions_of_isTerminal hterm, Finset.mem_singleton] at hz; nomatch hz
    rcases (mem_validCompletions_of_not_isTerminal hnot).mp hz with ⟨b, w, hw, hc⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj hc
    rcases t with _ | t'
    · simpa using hnot
    · simpa [List.append_assoc] using ih hw (Nat.lt_of_succ_lt_succ ht)

/-- Along any valid completion `z` from `pref`, `z.drop t` is a valid completion from
`pref ++ z.take t`. -/
theorem drop_mem_validCompletions_take_of_mem_validCompletions [Fintype V] {eos : V} {T_max : ℕ}
    {pref z : List V} (hz : z ∈ validCompletions eos T_max pref) (t : ℕ) :
    z.drop t ∈ validCompletions eos T_max (pref ++ z.take t) := by
  induction z generalizing pref t with
  | nil => simpa using hz
  | cons a z' ih =>
    rcases t with _ | t'
    · simpa using hz
    · have hnot : ¬ isTerminalPrefix eos T_max pref := fun hterm ↦ by
        rw [validCompletions_of_isTerminal hterm, Finset.mem_singleton] at hz; nomatch hz
      rcases (mem_validCompletions_of_not_isTerminal hnot).mp hz with ⟨b, w, hw, hc⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj hc
      simpa [List.append_assoc] using ih hw t'

/-- For any valid response `y` and step `t`, `y.drop t` is a valid completion from `y.take t`. -/
theorem drop_mem_validCompletions_take_of_mem_validResponses [Fintype V] {eos : V} {T_max : ℕ}
    {y : List V} (hy : y ∈ validResponses eos T_max) (t : ℕ) :
    y.drop t ∈ validCompletions eos T_max (y.take t) := by
  rw [validResponses_def] at hy
  simpa using drop_mem_validCompletions_take_of_mem_validCompletions hy t

/-- Every intermediate state `State.atStep x y t` (`t < y.length`) along a valid response is
non-terminal. -/
theorem not_isTerminal_atStep_of_mem_validResponses [Fintype V] {eos : V} {T_max : ℕ} {y : List V}
    (hy : y ∈ validResponses eos T_max) (x : List V) {t : ℕ} (ht : t < y.length) :
    ¬ (State.atStep x y t).isTerminal eos T_max := by
  rw [validResponses_def] at hy; rw [State.isTerminal_def, State.atStep_prefixTokens, prefixLt_def]
  simpa using not_isTerminalPrefix_take_of_mem_validCompletions hy ht

/-- When `0 < T_max`, every valid response has positive length. -/
theorem length_pos_of_mem_validResponses [Fintype V] {eos : V} {T_max : ℕ} {y : List V}
    (hy : y ∈ validResponses eos T_max) (hT : 0 < T_max) : 0 < y.length := by
  rcases y with _ | ⟨a, z⟩
  · exfalso
    have hnot : ¬ isTerminalPrefix eos T_max [] := by rw [isTerminalPrefix_def]; simpa using hT.ne'
    rcases (mem_validCompletions_of_not_isTerminal hnot).mp (validResponses_def eos T_max ▸ hy) with
      ⟨_, _, _, hc⟩; nomatch hc
  · simp

/-- At the end of any valid response `y`, `State.atStep x y y.length` is terminal. -/
theorem isTerminal_atStep_length_of_mem_validResponses [Fintype V] {eos : V} {T_max : ℕ}
    {y : List V} (hy : y ∈ validResponses eos T_max) (x : List V) :
    (State.atStep x y y.length).isTerminal eos T_max := by
  rw [validResponses_def] at hy; rw [State.atStep_length, State.isTerminal_def]
  simpa using isTerminalPrefix_append_of_mem_validCompletions hy

/-- Prepending `a` to a valid completion from `pref ++ [a]` yields a valid completion from a
non-terminal `pref`. -/
theorem cons_mem_validCompletions_of_not_isTerminalPrefix [Fintype V] {eos : V} {T_max : ℕ}
    {pref z : List V} {a : V} (h : ¬ isTerminalPrefix eos T_max pref)
    (hz : z ∈ validCompletions eos T_max (pref ++ [a])) :
    a :: z ∈ validCompletions eos T_max pref :=
  (mem_validCompletions_of_not_isTerminal h).mpr ⟨a, z, hz, rfl⟩

/-- If every proper prefix along `u` from `pref` is non-terminal and `w` is a valid completion
from `pref ++ u`, then `u ++ w` is a valid completion from `pref`. -/
theorem append_mem_validCompletions_of_not_isTerminalPrefix [Fintype V] {eos : V} {T_max : ℕ}
    {pref u w : List V} (hu : ∀ i < u.length, ¬ isTerminalPrefix eos T_max (pref ++ u.take i))
    (hw : w ∈ validCompletions eos T_max (pref ++ u)) :
    u ++ w ∈ validCompletions eos T_max pref := by
  induction u generalizing pref with
  | nil => simpa using hw
  | cons a u' ih =>
    have hnot : ¬ isTerminalPrefix eos T_max pref := by simpa using hu 0 (by simp)
    have hu' : ∀ i < u'.length, ¬ isTerminalPrefix eos T_max ((pref ++ [a]) ++ u'.take i) :=
      fun i hi ↦ by simpa [List.append_assoc] using hu (i + 1) (Nat.succ_lt_succ hi)
    exact cons_mem_validCompletions_of_not_isTerminalPrefix hnot
      (ih hu' (by simpa [List.append_assoc] using hw))

/-! ### Completion Probabilities, Canonical `completionPMF`, Support, and Reachable States -/

/-- Autoregressive completion probability of a token suffix `z` from state `s` under policy `π`. -/
noncomputable def completionProb (π : Policy V) : State V → List V → ℝ
  | _, [] => 1
  | s, a :: z => (π s a).toReal * completionProb π (s.step a) z
/-- The empty completion has probability `1`. -/
@[simp] theorem completionProb_nil (π : Policy V) (s : State V) :
    completionProb π s [] = 1 := by rw [completionProb]
/-- One-step recursion for `completionProb`. -/
@[simp] theorem completionProb_cons (π : Policy V) (s : State V) (a : V) (z : List V) :
    completionProb π s (a :: z) = (π s a).toReal * completionProb π (s.step a) z := by
  rw [completionProb]

/-- Multiplicativity of `completionProb` under sequence concatenation. -/
theorem completionProb_append (π : Policy V) (s : State V) (z₁ z₂ : List V) :
    completionProb π s (z₁ ++ z₂) =
      completionProb π s z₁ * completionProb π ⟨s.prompt, s.prefixTokens ++ z₁⟩ z₂ := by
  induction z₁ generalizing s with
  | nil => simp
  | cons a z₁' ih =>
    simp only [List.cons_append, completionProb_cons]; rw [ih (s.step a)]
    simp [List.append_assoc, mul_assoc]

/-- Product formula for the response completion probability from an initial prompt state. -/
theorem completionProb_initial_eq_prod (π : Policy V) (x y : List V) :
    completionProb π (State.initial x) y =
      ∏ t : Fin y.length, (π (State.atStep x y t.1) (y[t.1]'t.2)).toReal := by
  induction y using List.reverseRecOn with
  | nil => simp
  | append_singleton z a ih =>
    rw [completionProb_append]
    simp only [State.initial_prompt, State.initial_prefixTokens, List.nil_append,
      completionProb_cons, completionProb_nil, mul_one]
    let e : Fin (z.length + 1) ≃ Fin (z ++ [a]).length := finCongr (by simp)
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]; congr 1
    · rw [ih]; refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp [e, State.atStep_append_left x z [a] t.1 (le_of_lt t.2), List.getElem_append_left t.2]
    · have hst : State.atStep x (z ++ [a]) z.length = ⟨x, z⟩ := by
        simpa using State.atStep_append_right x z [a] 0
      simp [e, hst]

/-- Every completion probability is nonnegative. -/
theorem completionProb_nonneg (π : Policy V) (s : State V) (z : List V) :
    0 ≤ completionProb π s z := by
  induction z generalizing s with
  | nil => simp
  | cons a z' ih => rw [completionProb_cons]; exact mul_nonneg (pmf_toReal_nonneg _ _) (ih _)

/-- Every completion probability is at most `1`. -/
theorem completionProb_le_one (π : Policy V) (s : State V) (z : List V) :
    completionProb π s z ≤ 1 := by
  induction z generalizing s with
  | nil => simp
  | cons a z' ih =>
    rw [completionProb_cons, ← one_mul (1 : ℝ)]
    exact mul_le_mul (pmf_toReal_le_one _ _) (ih _) (completionProb_nonneg _ _ _) zero_le_one

/-- Under `π.AbsContinuous μ`, zero completion probability under `μ` implies zero under `π`. -/
theorem completionProb_eq_zero_of_absContinuous {π μ : Policy V} (hac : π.AbsContinuous μ)
    (s : State V) (z : List V) (hμ : completionProb μ s z = 0) : completionProb π s z = 0 := by
  induction z generalizing s with
  | nil => simp at hμ
  | cons a z' ih =>
    simp only [completionProb_cons, mul_eq_zero] at hμ ⊢
    exact hμ.elim (fun ha ↦ Or.inl ((Policy.absContinuous_iff_toReal π μ).mp hac s a ha))
      (fun hz' ↦ Or.inr (ih (s.step a) hz'))

/-- Under `π.AbsContinuous μ`, positive completion probability under `π` implies positive under
`μ`. -/
theorem completionProb_pos_of_absContinuous_inv {π μ : Policy V} (hac : π.AbsContinuous μ)
    (s : State V) (z : List V) (hπ : 0 < completionProb π s z) : 0 < completionProb μ s z :=
  (eq_or_lt_of_le (completionProb_nonneg μ s z)).elim
    (fun h0 ↦ (ne_of_gt hπ (completionProb_eq_zero_of_absContinuous hac s z h0.symm)).elim) id

/-- Positivity of initial completion probability is equivalent to positivity of every step token
probability along `y`. -/
theorem completionProb_initial_pos_iff (π : Policy V) (x y : List V) :
    0 < completionProb π (State.initial x) y ↔
      ∀ t : Fin y.length, 0 < (π (State.atStep x y t.1) (y[t.1]'t.2)).toReal := by
  rw [completionProb_initial_eq_prod]
  refine ⟨fun hpos t ↦ ?_, fun h ↦ Finset.prod_pos fun t _ ↦ h t⟩
  rcases eq_or_lt_of_le (pmf_toReal_nonneg (π (State.atStep x y t.1)) (y[t.1]'t.2)) with h0 | h
  · rw [Finset.prod_eq_zero (Finset.mem_univ t) h0.symm] at hpos; exact (lt_irrefl 0 hpos).elim
  · exact h

private theorem sum_completionProb_validCompletionsAux [Fintype V]
    (π : Policy V) (eos : V) (T_max : ℕ) :
    ∀ (k : ℕ) (s : State V),
      ∑ z ∈ validCompletionsAux eos T_max k s.prefixTokens, completionProb π s z = 1
  | 0, s => by simp [validCompletionsAux]
  | k + 1, s => by
    rw [validCompletionsAux]; split_ifs with hterm
    · simp
    · simp only [Finset.sum_disjiUnion, Finset.sum_map, Function.Embedding.coeFn_mk,
        completionProb_cons, ← Finset.mul_sum]
      have hstep : ∀ a : V, ∑ z ∈ validCompletionsAux eos T_max k (s.prefixTokens ++ [a]),
          completionProb π (s.step a) z = 1 := fun a ↦ by
        simpa only [State.step_prefixTokens] using
          sum_completionProb_validCompletionsAux π eos T_max k (s.step a)
      simp [hstep, PMF.sum_toReal_eq_one]

/-- Completion probabilities from any state `s` sum to `1` over `validCompletions`. -/
@[simp] theorem sum_completionProb_validCompletions [Fintype V] (π : Policy V) (eos : V)
    (T_max : ℕ) (s : State V) :
    ∑ z ∈ validCompletions eos T_max s.prefixTokens, completionProb π s z = 1 :=
  sum_completionProb_validCompletionsAux π eos T_max (T_max - s.prefixTokens.length) s

/-- Completion probabilities from any initial prompt `x` sum to `1` over `validResponses`. -/
@[simp] theorem sum_completionProb_validResponses [Fintype V] (π : Policy V) (eos : V)
    (T_max : ℕ) (x : List V) :
    ∑ y ∈ validResponses eos T_max, completionProb π (State.initial x) y = 1 := by
  rw [validResponses_def]
  simpa using sum_completionProb_validCompletions π eos T_max (State.initial x)

/-- From any state `s`, there exists a valid completion with strictly positive probability. -/
theorem exists_mem_validCompletions_completionProb_pos [Fintype V] (μ : Policy V) (eos : V)
    (T_max : ℕ) (s : State V) :
    ∃ z ∈ validCompletions eos T_max s.prefixTokens, 0 < completionProb μ s z := by
  by_contra! h
  have hzero : ∑ z ∈ validCompletions eos T_max s.prefixTokens, completionProb μ s z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ le_antisymm (h z hz) (completionProb_nonneg μ s z)
  rw [sum_completionProb_validCompletions] at hzero; norm_num at hzero

/-- The canonical `PMF (List V)` of valid completions from state `s` under policy `π`. -/
noncomputable def completionPMF [Fintype V] (π : Policy V) (eos : V) (T_max : ℕ) (s : State V) :
    PMF (List V) := by
  classical
  refine ⟨fun z ↦ if z ∈ validCompletions eos T_max s.prefixTokens
    then ENNReal.ofReal (completionProb π s z) else 0, ?_⟩
  have hsum : ∑ z ∈ validCompletions eos T_max s.prefixTokens,
      (if z ∈ validCompletions eos T_max s.prefixTokens
        then ENNReal.ofReal (completionProb π s z) else 0) = 1 := by
    have hcongr : ∑ z ∈ validCompletions eos T_max s.prefixTokens,
        (if z ∈ validCompletions eos T_max s.prefixTokens
          then ENNReal.ofReal (completionProb π s z) else 0) =
        ∑ z ∈ validCompletions eos T_max s.prefixTokens, ENNReal.ofReal (completionProb π s z) :=
      Finset.sum_congr rfl fun z hz ↦ by simp [hz]
    rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ completionProb_nonneg π s z,
      sum_completionProb_validCompletions, ENNReal.ofReal_one]
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero fun z hz ↦ by simp [hz]

/-- Evaluation of `completionPMF` on a valid completion. -/
theorem completionPMF_apply_of_mem [Fintype V] (π : Policy V) (eos : V) (T_max : ℕ) (s : State V)
    {z : List V} (hz : z ∈ validCompletions eos T_max s.prefixTokens) :
    completionPMF π eos T_max s z = ENNReal.ofReal (completionProb π s z) := by
  classical
  rw [completionPMF]
  change (if z ∈ validCompletions eos T_max s.prefixTokens
    then ENNReal.ofReal (completionProb π s z) else 0) = _
  simp [hz]

/-- Evaluation of `completionPMF` outside `validCompletions`. -/
theorem completionPMF_apply_of_not_mem [Fintype V] (π : Policy V) (eos : V) (T_max : ℕ)
    (s : State V) {z : List V} (hz : z ∉ validCompletions eos T_max s.prefixTokens) :
    completionPMF π eos T_max s z = 0 := by
  classical
  rw [completionPMF]
  change (if z ∈ validCompletions eos T_max s.prefixTokens
    then ENNReal.ofReal (completionProb π s z) else 0) = 0
  simp [hz]

/-- Real-valued mass of `completionPMF` on a valid completion equals `completionProb`. -/
theorem completionPMF_toReal_of_mem [Fintype V] (π : Policy V) (eos : V) (T_max : ℕ) (s : State V)
    {z : List V} (hz : z ∈ validCompletions eos T_max s.prefixTokens) :
    (completionPMF π eos T_max s z).toReal = completionProb π s z := by
  rw [completionPMF_apply_of_mem π eos T_max s hz,
    ENNReal.toReal_ofReal (completionProb_nonneg π s z)]

/-- Two policies induce the same `completionPMF` from `s` iff their completion probabilities
agree on all valid completions. -/
theorem completionPMF_eq_iff [Fintype V] (π₁ π₂ : Policy V) (eos : V) (T_max : ℕ) (s : State V) :
    completionPMF π₁ eos T_max s = completionPMF π₂ eos T_max s ↔
      ∀ z ∈ validCompletions eos T_max s.prefixTokens,
        completionProb π₁ s z = completionProb π₂ s z := by
  refine ⟨fun h z hz ↦ by rw [← completionPMF_toReal_of_mem π₁ eos T_max s hz,
    ← completionPMF_toReal_of_mem π₂ eos T_max s hz, h], fun h ↦ ?_⟩
  ext z; by_cases hz : z ∈ validCompletions eos T_max s.prefixTokens
  · rw [completionPMF_apply_of_mem π₁ eos T_max s hz,
      completionPMF_apply_of_mem π₂ eos T_max s hz, h z hz]
  · rw [completionPMF_apply_of_not_mem π₁ eos T_max s hz,
      completionPMF_apply_of_not_mem π₂ eos T_max s hz]

/-- The support of valid responses with positive probability under `μ` from prompt `x`. -/
noncomputable def suppResponses [Fintype V] (μ : Policy V) (eos : V) (T_max : ℕ) (x : List V) :
    Finset (List V) := by
  classical
  exact (validResponses eos T_max).filter (fun y ↦ 0 < completionProb μ (State.initial x) y)
/-- Membership characterization of `suppResponses`. -/
@[simp] theorem mem_suppResponses_iff [Fintype V] (μ : Policy V) (eos : V) (T_max : ℕ)
    (x y : List V) :
    y ∈ suppResponses μ eos T_max x ↔
      y ∈ validResponses eos T_max ∧ 0 < completionProb μ (State.initial x) y := by
  classical rw [suppResponses, Finset.mem_filter]

/-- The support of the initial `completionPMF` coincides with `suppResponses`. -/
theorem mem_support_completionPMF_initial_iff [Fintype V] (π : Policy V) (eos : V) (T_max : ℕ)
    (x y : List V) :
    y ∈ (completionPMF π eos T_max (State.initial x)).support ↔
      y ∈ suppResponses π eos T_max x := by
  rw [mem_suppResponses_iff, validResponses_def, pmf_mem_support_iff_toReal_pos]
  by_cases hy : y ∈ validCompletions eos T_max []
  · rw [completionPMF_toReal_of_mem π eos T_max (State.initial x) (by simpa using hy)]; simp [hy]
  · rw [completionPMF_apply_of_not_mem π eos T_max (State.initial x) (by simpa using hy)]; simp [hy]

/-- A state `s` is reachable from prompt `x` under policy `μ` if it is visited along some
response in `suppResponses μ eos T_max x` at a step `t < y.length`. -/
def IsReachableState [Fintype V] (μ : Policy V) (eos : V) (T_max : ℕ) (x : List V) (s : State V) :
    Prop :=
  ∃ y ∈ suppResponses μ eos T_max x, ∃ t : Fin y.length, s = State.atStep x y t.1
/-- Unfolding lemma for `IsReachableState`. -/
theorem isReachableState_def [Fintype V] (μ : Policy V) (eos : V) (T_max : ℕ) (x : List V)
    (s : State V) :
    IsReachableState μ eos T_max x s ↔
      ∃ y ∈ suppResponses μ eos T_max x, ∃ t : Fin y.length, s = State.atStep x y t.1 := Iff.rfl

/-- Every state reachable from prompt `x` has prompt equal to `x`. -/
theorem IsReachableState.prompt_eq [Fintype V] {μ : Policy V} {eos : V} {T_max : ℕ} {x : List V}
    {s : State V} (hs : IsReachableState μ eos T_max x s) : s.prompt = x := by
  rcases hs with ⟨_, _, _, rfl⟩; simp

/-- Every reachable state is non-terminal. -/
theorem IsReachableState.not_isTerminal [Fintype V] {μ : Policy V} {eos : V} {T_max : ℕ}
    {x : List V} {s : State V} (hs : IsReachableState μ eos T_max x s) :
    ¬ s.isTerminal eos T_max := by
  rcases hs with ⟨y, hy, t, rfl⟩; rw [mem_suppResponses_iff] at hy
  exact not_isTerminal_atStep_of_mem_validResponses hy.1 x t.2

/-- Every reachable state has strictly positive prefix generation probability under `μ`. -/
theorem IsReachableState.completionProb_prefixTokens_pos [Fintype V] {μ : Policy V} {eos : V}
    {T_max : ℕ} {x : List V} {s : State V} (hs : IsReachableState μ eos T_max x s) :
    0 < completionProb μ (State.initial x) s.prefixTokens := by
  rcases hs with ⟨y, hy, t, rfl⟩; rw [mem_suppResponses_iff] at hy
  have hprob : completionProb μ (State.initial x) y =
      completionProb μ (State.initial x) (y.take t.1) *
        completionProb μ (State.atStep x y t.1) (y.drop t.1) := by
    conv_lhs => rw [(List.take_append_drop t.1 y).symm]
    rw [show State.atStep x y t.1 = ⟨(State.initial x).prompt,
        (State.initial x).prefixTokens ++ y.take t.1⟩ from
      State.ext (by simp) (by simp [prefixLt_def])]
    exact completionProb_append μ (State.initial x) (y.take t.1) (y.drop t.1)
  have hpos := hy.2; rw [hprob] at hpos; simp only [State.atStep_prefixTokens, prefixLt_def]
  by_contra! hle
  rw [le_antisymm hle (completionProb_nonneg μ _ _), zero_mul] at hpos; exact lt_irrefl 0 hpos

/-- Every prefix of a reachable state is also a reachable state. -/
theorem IsReachableState.take_isReachableState [Fintype V] {μ : Policy V} {eos : V} {T_max : ℕ}
    {x : List V} {s : State V} (hs : IsReachableState μ eos T_max x s) {k : ℕ}
    (hk : k ≤ s.prefixTokens.length) :
    IsReachableState μ eos T_max x ⟨x, s.prefixTokens.take k⟩ := by
  rcases hs with ⟨y, hy, t, rfl⟩
  simp only [State.atStep_prefixTokens, prefixLt_def, List.length_take] at hk ⊢
  have hkt : k ≤ t.1 := le_trans hk (Nat.min_le_left _ _)
  exact ⟨y, hy, ⟨k, lt_of_le_of_lt hkt t.2⟩,
    State.ext (by simp) (by simp [prefixLt_def, List.take_take, Nat.min_eq_left hkt])⟩

/-- For any reachable state `s` and token `a` in the support of `μ s`, some response in
`suppResponses μ eos T_max x` visits `s` and emits `a`. -/
theorem exists_suppResponse_of_isReachableState_of_pos [Fintype V] {μ : Policy V} {eos : V}
    {T_max : ℕ} {x : List V} {s : State V} (hs : IsReachableState μ eos T_max x s) {a : V}
    (ha : 0 < (μ s a).toReal) :
    ∃ y ∈ suppResponses μ eos T_max x, ∃ t : Fin y.length,
      s = State.atStep x y t.1 ∧ y[t.1]'t.2 = a := by
  have hnot_term := hs.not_isTerminal; have hpref_pos := hs.completionProb_prefixTokens_pos
  rcases hs with ⟨y₀, hy₀, t₀, rfl⟩; rw [mem_suppResponses_iff] at hy₀
  rcases exists_mem_validCompletions_completionProb_pos μ eos T_max
      ((State.atStep x y₀ t₀.1).step a) with ⟨z, hz, hz_pos⟩
  let pref : List V := (State.atStep x y₀ t₀.1).prefixTokens
  let y : List V := pref ++ (a :: z)
  have hpref_len : pref.length ≤ t₀.1 := by
    simp only [pref, State.atStep_prefixTokens, prefixLt_def]; exact List.length_take_le t₀.1 y₀
  have hy_valid : y ∈ validResponses eos T_max := by
    have haz : a :: z ∈ validCompletions eos T_max pref :=
      cons_mem_validCompletions_of_not_isTerminalPrefix hnot_term (by simpa [pref] using hz)
    have hu : ∀ i < pref.length, ¬ isTerminalPrefix eos T_max ([] ++ pref.take i) := fun i hi ↦ by
      have htake : pref.take i = y₀.take i := by
        simp only [pref, State.atStep_prefixTokens, prefixLt_def, List.take_take]
        rw [Nat.min_eq_left (le_of_lt (lt_of_lt_of_le hi hpref_len))]
      rw [List.nil_append, htake]
      exact not_isTerminalPrefix_take_of_mem_validCompletions
        (by simpa [validResponses_def] using hy₀.1)
        (lt_of_lt_of_le (lt_of_lt_of_le hi hpref_len) (le_of_lt t₀.2))
    rw [validResponses_def]
    exact append_mem_validCompletions_of_not_isTerminalPrefix hu (by simpa using haz)
  have hy_pos : 0 < completionProb μ (State.initial x) y := by
    have hst : ⟨(State.initial x).prompt, (State.initial x).prefixTokens ++ pref⟩ =
        State.atStep x y₀ t₀.1 := State.ext (by simp) (by simp [pref])
    dsimp only [y]; rw [completionProb_append, hst, completionProb_cons]
    exact mul_pos hpref_pos (mul_pos ha hz_pos)
  exact ⟨y, (mem_suppResponses_iff μ eos T_max x y).mpr ⟨hy_valid, hy_pos⟩,
    ⟨pref.length, by simp [y]⟩, State.ext (by simp) (by simp [y, pref, prefixLt_def]), by simp [y]⟩

/-- Standing boundedness condition `|R x y| ≤ 1` on the terminal reward verifier `R`. -/
def BoundedReward (R : List V → List V → ℝ) : Prop := ∀ x y, |R x y| ≤ 1
/-- Unfolding lemma for `BoundedReward`. -/
theorem boundedReward_def (R : List V → List V → ℝ) :
    BoundedReward R ↔ ∀ x y, |R x y| ≤ 1 := Iff.rfl

/-- Expected terminal reward policy objective under the uniform distribution on prompt set `D`. -/
noncomputable def policyObjective [Fintype V] (D : Finset (List V)) (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (π : Policy V) : ℝ :=
  (∑ x ∈ D, ∑ y ∈ validResponses eos T_max,
    completionProb π (State.initial x) y * R x y) / (D.card : ℝ)
/-- Unfolding lemma for `policyObjective`. -/
theorem policyObjective_def [Fintype V] (D : Finset (List V)) (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (π : Policy V) :
    policyObjective D R eos T_max π =
      (∑ x ∈ D, ∑ y ∈ validResponses eos T_max,
        completionProb π (State.initial x) y * R x y) / (D.card : ℝ) := by rw [policyObjective]

/-! ### Bellman Equations with Terminal Rewards -/

/-- State value function `V^π(s) = E_{z ~ P_π(· | s)}[R(s.prompt, s.prefixTokens ++ z)]`. -/
noncomputable def valueFn [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) (s : State V) : ℝ :=
  ∑ z ∈ validCompletions eos T_max s.prefixTokens,
    completionProb π s z * R s.prompt (s.prefixTokens ++ z)
/-- Unfolding lemma for `valueFn`. -/
theorem valueFn_def [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) (s : State V) :
    valueFn R eos T_max π s =
      ∑ z ∈ validCompletions eos T_max s.prefixTokens,
        completionProb π s z * R s.prompt (s.prefixTokens ++ z) := by rw [valueFn]

/-- Action-value function `Q^π(s, a) = V^π(s.step a)`. -/
noncomputable def actionValueFn [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) (s : State V) (a : V) : ℝ := valueFn R eos T_max π (s.step a)
/-- Unfolding lemma for `actionValueFn`. -/
theorem actionValueFn_def [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) (s : State V) (a : V) :
    actionValueFn R eos T_max π s a = valueFn R eos T_max π (s.step a) := by rw [actionValueFn]

/-- Token-level advantage function `A^π(s, a) = Q^π(s, a) - V^π(s)`. -/
noncomputable def advantageFn [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) (s : State V) (a : V) : ℝ :=
  actionValueFn R eos T_max π s a - valueFn R eos T_max π s
/-- Unfolding lemma for `advantageFn`. -/
theorem advantageFn_def [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) (s : State V) (a : V) :
    advantageFn R eos T_max π s a =
      actionValueFn R eos T_max π s a - valueFn R eos T_max π s := by rw [advantageFn]

/-- The policy objective equals the average initial state value over prompts in `D`. -/
theorem policyObjective_eq_avg_initial_valueFn [Fintype V] (D : Finset (List V))
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) (π : Policy V) :
    policyObjective D R eos T_max π =
      (∑ x ∈ D, valueFn R eos T_max π (State.initial x)) / (D.card : ℝ) := by
  rw [policyObjective_def]; congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by simp [valueFn_def, validResponses_def]

/-- Terminal value condition: at any terminal state `s`, `V^π(s) = R s.prompt s.prefixTokens`. -/
theorem valueFn_of_isTerminal [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) {s : State V} (hs : s.isTerminal eos T_max) :
    valueFn R eos T_max π s = R s.prompt s.prefixTokens := by
  rw [valueFn_def, validCompletions_of_isTerminal hs]; simp

/-- At the end of any valid response `y`, `V^π(State.atStep x y y.length) = R x y`. -/
theorem valueFn_atStep_length_of_mem_validResponses [Fintype V] (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (π : Policy V) {y : List V} (hy : y ∈ validResponses eos T_max)
    (x : List V) : valueFn R eos T_max π (State.atStep x y y.length) = R x y := by
  rw [valueFn_of_isTerminal R eos T_max π (isTerminal_atStep_length_of_mem_validResponses hy x)]
  simp

/-- Bellman expectation equation in terms of next-state values at any non-terminal state `s`. -/
theorem valueFn_eq_sum_valueFn_step [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) {s : State V} (hs : ¬ s.isTerminal eos T_max) :
    valueFn R eos T_max π s = ∑ a : V, (π s a).toReal * valueFn R eos T_max π (s.step a) := by
  rw [valueFn_def, sum_validCompletions_of_not_isTerminal hs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [valueFn_def, Finset.mul_sum]; simp only [State.step_prefixTokens]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [List.append_assoc, mul_assoc]

/-- Bellman expectation equation in terms of action values at any non-terminal state `s`. -/
theorem valueFn_eq_sum_actionValueFn [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) {s : State V} (hs : ¬ s.isTerminal eos T_max) :
    valueFn R eos T_max π s = ∑ a : V, (π s a).toReal * actionValueFn R eos T_max π s a := by
  simpa only [actionValueFn_def] using valueFn_eq_sum_valueFn_step R eos T_max π hs

/-- Zero expected advantage identity at any non-terminal state `s`. -/
theorem sum_advantageFn_eq_zero [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) {s : State V} (hs : ¬ s.isTerminal eos T_max) :
    ∑ a : V, (π s a).toReal * advantageFn R eos T_max π s a = 0 := by
  simp only [advantageFn_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]
  rw [← valueFn_eq_sum_actionValueFn R eos T_max π hs, sub_self]

/-- Prefix telescoping of token-level advantages along the first `n ≤ y.length` steps of `y`. -/
theorem sum_advantageFn_prefix [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) (x y : List V) (n : ℕ) (hn : n ≤ y.length) :
    ∑ t : Fin n,
        advantageFn R eos T_max π (State.atStep x y t.1) (y[t.1]'(lt_of_lt_of_le t.2 hn)) =
      valueFn R eos T_max π (State.atStep x y n) -
        valueFn R eos T_max π (State.initial x) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : m < y.length := hn
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (le_of_lt hm), advantageFn_def, actionValueFn_def, ← State.atStep_succ x y m hm]; ring

/-- Full trajectory telescoping of token-level advantages along any valid response `y`. -/
theorem sum_advantageFn_trajectory [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (π : Policy V) {y : List V} (hy : y ∈ validResponses eos T_max) (x : List V) :
    ∑ t : Fin y.length, advantageFn R eos T_max π (State.atStep x y t.1) (y[t.1]'t.2) =
      R x y - valueFn R eos T_max π (State.initial x) := by
  rw [sum_advantageFn_prefix R eos T_max π x y y.length le_rfl,
    valueFn_atStep_length_of_mem_validResponses R eos T_max π hy x]

/-- Under a bounded reward verifier `|R x y| ≤ 1`, `|V^π(s)| ≤ 1`. -/
theorem abs_valueFn_le_one [Fintype V] {R : List V → List V → ℝ} (hR : BoundedReward R)
    (eos : V) (T_max : ℕ) (π : Policy V) (s : State V) : |valueFn R eos T_max π s| ≤ 1 := by
  rw [valueFn_def]
  calc |∑ z ∈ validCompletions eos T_max s.prefixTokens,
          completionProb π s z * R s.prompt (s.prefixTokens ++ z)|
    _ ≤ ∑ z ∈ validCompletions eos T_max s.prefixTokens,
          |completionProb π s z * R s.prompt (s.prefixTokens ++ z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ validCompletions eos T_max s.prefixTokens, completionProb π s z * 1 :=
        Finset.sum_le_sum fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg (completionProb_nonneg π s z)]
          exact mul_le_mul_of_nonneg_left (hR _ _) (completionProb_nonneg π s z)
    _ = 1 := by simp

/-- Under a bounded reward verifier `|R x y| ≤ 1`, `|Q^π(s, a)| ≤ 1`. -/
theorem abs_actionValueFn_le_one [Fintype V] {R : List V → List V → ℝ} (hR : BoundedReward R)
    (eos : V) (T_max : ℕ) (π : Policy V) (s : State V) (a : V) :
    |actionValueFn R eos T_max π s a| ≤ 1 := by
  rw [actionValueFn_def]; exact abs_valueFn_le_one hR eos T_max π (s.step a)

/-- Under a bounded reward verifier `|R x y| ≤ 1`, `|A^π(s, a)| ≤ 2`. -/
theorem abs_advantageFn_le_two [Fintype V] {R : List V → List V → ℝ} (hR : BoundedReward R)
    (eos : V) (T_max : ℕ) (π : Policy V) (s : State V) (a : V) :
    |advantageFn R eos T_max π s a| ≤ 2 := by
  rw [advantageFn_def]
  linarith [abs_sub (actionValueFn R eos T_max π s a) (valueFn R eos T_max π s),
    abs_actionValueFn_le_one hR eos T_max π s a, abs_valueFn_le_one hR eos T_max π s]

/-- Under a bounded reward verifier `|R x y| ≤ 1`, `|policyObjective D R eos T_max π| ≤ 1`. -/
theorem abs_policyObjective_le_one [Fintype V] (D : Finset (List V)) {R : List V → List V → ℝ}
    (hR : BoundedReward R) (eos : V) (T_max : ℕ) (π : Policy V) :
    |policyObjective D R eos T_max π| ≤ 1 := by
  by_cases hD : D.card = 0
  · simp [policyObjective_def, hD]
  · rw [policyObjective_eq_avg_initial_valueFn, abs_div, Nat.abs_cast,
      div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD))]
    calc |∑ x ∈ D, valueFn R eos T_max π (State.initial x)|
      _ ≤ ∑ x ∈ D, |valueFn R eos T_max π (State.initial x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ D, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ abs_valueFn_le_one hR eos T_max π (State.initial x)
      _ = (D.card : ℝ) := by simp

/-! ### Token-Level and Trajectory-Level PMD Residuals -/

/-- The token-level Policy Mirror Descent residual
`d_π(s, a) = η A^μ(s, a) - (log(π(a | s) / μ(a | s)) + D_KL(μ(· | s) ‖ π(· | s)))`. -/
noncomputable def tokenResidual [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (η : ℝ) (π μ : Policy V) (s : State V) (a : V) : ℝ :=
  η * advantageFn R eos T_max μ s a -
    (Real.log ((π s a).toReal / (μ s a).toReal) + pmfKLReal (μ s) (π s))
/-- Unfolding lemma for `tokenResidual`. -/
theorem tokenResidual_def [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (η : ℝ) (π μ : Policy V) (s : State V) (a : V) :
    tokenResidual R eos T_max η π μ s a =
      η * advantageFn R eos T_max μ s a -
        (Real.log ((π s a).toReal / (μ s a).toReal) + pmfKLReal (μ s) (π s)) := by
  rw [tokenResidual]

/-- The critic-free trajectory-level Policy Mirror Descent residual `δ(x, y; π, μ)`. -/
noncomputable def trajectoryResidual [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (η : ℝ) (x y : List V) (π μ : Policy V) : ℝ :=
  η * (R x y - valueFn R eos T_max μ (State.initial x)) -
    ∑ t : Fin y.length,
      (Real.log ((π (State.atStep x y t.1) (y[t.1]'t.2)).toReal /
          (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal) +
        pmfKLReal (μ (State.atStep x y t.1)) (π (State.atStep x y t.1)))
/-- Unfolding lemma for `trajectoryResidual`. -/
theorem trajectoryResidual_def [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (η : ℝ) (x y : List V) (π μ : Policy V) :
    trajectoryResidual R eos T_max η x y π μ =
      η * (R x y - valueFn R eos T_max μ (State.initial x)) -
        ∑ t : Fin y.length,
          (Real.log ((π (State.atStep x y t.1) (y[t.1]'t.2)).toReal /
              (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal) +
            pmfKLReal (μ (State.atStep x y t.1)) (π (State.atStep x y t.1))) := by
  rw [trajectoryResidual]

/-- Along any valid response `y`, `trajectoryResidual` decomposes into the sum of token-level
residuals along the trajectory. -/
theorem trajectoryResidual_eq_sum_tokenResidual [Fintype V] (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (η : ℝ) (π μ : Policy V) {y : List V} (hy : y ∈ validResponses eos T_max)
    (x : List V) :
    trajectoryResidual R eos T_max η x y π μ =
      ∑ t : Fin y.length,
        tokenResidual R eos T_max η π μ (State.atStep x y t.1) (y[t.1]'t.2) := by
  simp only [trajectoryResidual_def, tokenResidual_def]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_advantageFn_trajectory R eos T_max μ hy x]

/-- At `π = μ`, for any trajectory with positive step probabilities under `μ`,
`trajectoryResidual` reduces to `η * (R x y - V^μ(x))`. -/
theorem trajectoryResidual_self [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (η : ℝ) (x y : List V) (μ : Policy V)
    (hμ : ∀ t : Fin y.length, 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal) :
    trajectoryResidual R eos T_max η x y μ μ =
      η * (R x y - valueFn R eos T_max μ (State.initial x)) := by
  rw [trajectoryResidual_def, Finset.sum_eq_zero fun t _ ↦ by simp [div_self (ne_of_gt (hμ t))],
    sub_zero]

private theorem sum_mul_log_div_eq_neg_pmfKLReal [Fintype V] {p q : PMF V}
    (hsub : p.support ⊆ q.support) :
    ∑ v, (p v).toReal * Real.log ((q v).toReal / (p v).toReal) = -pmfKLReal p q := by
  rw [pmfKLReal_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hp : p v = 0
  · simp [(pmf_toReal_eq_zero_iff p v).mpr hp]
  · have hp_pos : 0 < (p v).toReal := (pmf_toReal_pos_iff p v).mpr hp
    have hq_pos : 0 < (q v).toReal :=
      (pmf_mem_support_iff_toReal_pos q v).mp (hsub ((p.mem_support_iff v).mpr hp))
    rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']; ring

/-- Conditional expectation of the token-level residual under the rollout policy `μ` vanishes at
any non-terminal state `s` with `(μ s).support ⊆ (π s).support`. -/
theorem sum_tokenResidual_eq_zero [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (η : ℝ) (π μ : Policy V) {s : State V} (hs : ¬ s.isTerminal eos T_max)
    (hsub : (μ s).support ⊆ (π s).support) :
    ∑ a : V, (μ s a).toReal * tokenResidual R eos T_max η π μ s a = 0 := by
  simp only [tokenResidual_def, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hadv : ∑ a : V, (μ s a).toReal * (η * advantageFn R eos T_max μ s a) = 0 := by
    rw [show (∑ a : V, (μ s a).toReal * (η * advantageFn R eos T_max μ s a)) =
        η * ∑ a : V, (μ s a).toReal * advantageFn R eos T_max μ s a by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring,
      sum_advantageFn_eq_zero R eos T_max μ hs, mul_zero]
  have hkl : ∑ a : V, (μ s a).toReal * pmfKLReal (μ s) (π s) = pmfKLReal (μ s) (π s) := by
    rw [← Finset.sum_mul, (μ s).sum_toReal_eq_one, one_mul]
  rw [hadv, sum_mul_log_div_eq_neg_pmfKLReal hsub, hkl]; ring

end Papers.arxiv_2609_15987
