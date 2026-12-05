module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, Robert Modderman, "Path
   Abstraction for Markov Reward Models", arXiv:2608.25139, https://arxiv.org/abs/2608.25139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25139.PathAbstraction

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith

/-!
# Pair Rewards, Single-Transition Matrices, and Fundamental-Matrix Identities

Foundational results for Section 5 ("Numerical Recipe") and Appendix A of Hartmanns and Modderman,
"Path Abstraction for Markov Reward Models" (`arXiv:2608.25139`): the 3-case 2-state reward formula
(Lemma 2), single-entry transition matrices `T_{ij}`, walk-language matrix identities for
`T^a T_{ij} T^b` and `Q = (1 - T)⁻¹`, and the linear-algebra formula for abstracted probabilities.

## Main definitions

* `MarkovChain.oneStepToReaching`: canonical inclusion `U₁ ↪ U`.
* `MarkovChain.singleTransMatrix`: single-entry transition matrix `T_{ij} ∈ ℝ^{U × U}`.

## Main results

* `MarkovChain.pathAbstr_prob_eq_reachProb`, `MRM.pathAbstr_prob_mul_reward_eq_expectedReward`:
  bridge between path abstraction and probabilistic model checking queries.
* `MRM.pathAbstr_reward_pair`: Lemma 2, exact 3-case formula for
  `R'(st)` on 2-state sequences.
* `MarkovChain.probMass_inter_eq_pow_mul_singleTransMatrix_mul_pow` and
  `MarkovChain.fundamentalMatrix_mul_singleTransMatrix_mul_fundamentalMatrix_apply`:
  matrix-language identities `(T^a T_{ij} T^b)(s, r) = P(s U^{a+b} r ∩ S^a ij S^b)` and
  `(Q T_{ij} Q)(s, r) = ∑'_a ∑'_b P(s U^{a+b} r ∩ S^a ij S^b)`.
* `MarkovChain.fundamentalMatrix_sub_one_apply` and `MarkovChain.fundamentalMatrix_diag_apply`:
  identities `(Q - 1)(u, v) = ∑_{y ∈ u U* v} P(y)` and `Q(s, s) = 1 + ∑_{y ∈ s U* s} P(y)`.
* `MarkovChain.pathAbstr_prob_pair_eq_sum_fundamentalMatrix`: linear-algebra formula
  `P'(st) = ∑_{r ∈ U} Q(s, r) P(rt)` for `s ∈ I ∩ U`, `t ∈ O`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_25139

section LanguageAndSumHelpers

variable {S : Type*}

/-- Membership in `{[s]} * (letterLang U)∗ * {[t]}`. -/
theorem mem_singleton_mul_kstar_mul_singleton {U : Set S} {s t : S} {w : List S} :
    w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]} ↔
      ∃ u : List S, (∀ a ∈ u, a ∈ U) ∧ w = [s] ++ u ++ [t] := by
  constructor
  · intro hw
    rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, u, hu, rfl⟩, _, h2, rfl⟩
    have h1' : _ = [s] := h1
    have h2' : _ = [t] := h2
    subst h1' h2'
    exact ⟨u, mem_kstar_letterLang.mp hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact Language.mem_mul.mpr ⟨[s] ++ u,
      Language.mem_mul.mpr ⟨[s], rfl, u, mem_kstar_letterLang.mpr hu, rfl⟩, [t], rfl, rfl⟩

/-- Membership in `{[s]} * (letterLang U)^k * {[t]}`. -/
theorem mem_singleton_mul_pow_mul_singleton {U : Set S} {k : ℕ} {s t : S} {w : List S} :
    w ∈ ({[s]} : Language S) * (letterLang U) ^ k * {[t]} ↔
      ∃ u : List S, u.length = k ∧ (∀ a ∈ u, a ∈ U) ∧ w = [s] ++ u ++ [t] := by
  constructor
  · intro hw
    rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, u, hu, rfl⟩, _, h2, rfl⟩
    have h1' : _ = [s] := h1
    have h2' : _ = [t] := h2
    subst h1' h2'
    rcases mem_pow_letterLang.mp hu with ⟨hlen, hmem⟩
    exact ⟨u, hlen, hmem, rfl⟩
  · rintro ⟨u, hlen, hmem, rfl⟩
    exact Language.mem_mul.mpr ⟨[s] ++ u,
      Language.mem_mul.mpr ⟨[s], rfl, u, mem_pow_letterLang.mpr ⟨hlen, hmem⟩, rfl⟩,
      [t], rfl, rfl⟩

/-- Membership in `allLetters^a * {[i, j]} * allLetters^b`. -/
theorem mem_allLetters_mul_pair_mul_allLetters {a b : ℕ} {i j : S} {w : List S} :
    w ∈ (allLetters : Language S) ^ a * {[i, j]} * (allLetters : Language S) ^ b ↔
      ∃ p q : List S, p.length = a ∧ q.length = b ∧ w = p ++ [i, j] ++ q := by
  constructor
  · intro hw
    rcases Language.mem_mul.mp hw with ⟨_, ⟨p, hp, _, hij, rfl⟩, q, hq, rfl⟩
    have hij' : _ = [i, j] := hij
    subst hij'
    exact ⟨p, q, mem_pow_allLetters.mp hp, mem_pow_allLetters.mp hq, rfl⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact Language.mem_mul.mpr ⟨p ++ [i, j],
      Language.mem_mul.mpr ⟨p, mem_pow_allLetters.mpr hp, [i, j], rfl, rfl⟩,
      q, mem_pow_allLetters.mpr hq, rfl⟩

/-- Any language whose words all share a fixed length `n` is prefix-free. -/
theorem isPrefixFree_of_length_eq {L : Language S} (n : ℕ) (hlen : ∀ w ∈ L, w.length = n) :
    InformationTheory.IsPrefixFree L := by
  intro u hu v hv huv
  have h1 := hlen u hu
  have h2 := hlen v hv
  rcases huv with ⟨t, rfl⟩
  have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp at h2; omega)
  simp [ht]

/-- The language `s U* s t` is prefix-free whenever `s ∈ U` and `t ∉ U`. -/
theorem isPrefixFree_singleton_kstar_pair {U : Set S} {s t : S} (hs : s ∈ U) (ht : t ∉ U) :
    InformationTheory.IsPrefixFree ({[s]} * (letterLang U)∗ * {[s, t]} : Language S) := by
  intro u hu v hv huv
  rcases Language.mem_mul.mp hu with ⟨_, ⟨_, h1, m₁, _, rfl⟩, _, h2, rfl⟩
  rcases Language.mem_mul.mp hv with ⟨_, ⟨_, h3, m₂, hm₂, rfl⟩, _, h4, rfl⟩
  have h1' : _ = [s] := h1
  have h2' : _ = [s, t] := h2
  have h3' : _ = [s] := h3
  have h4' : _ = [s, t] := h4
  subst h1' h2' h3' h4'
  rcases huv with ⟨r, hr⟩
  cases r with
  | nil => simpa using hr
  | cons c r' =>
    exfalso
    have hlen : ([s] ++ m₁ ++ [s]).length < ([s] ++ m₂ ++ [s]).length := by
      have h := congrArg List.length hr
      have hl1 : (([s] ++ m₁) ++ [s, t] ++ c :: r').length = m₁.length + r'.length + 4 := by
        simp; omega
      have hl2 : (([s] ++ m₂) ++ [s, t]).length = m₂.length + 3 := by simp
      have h12 : m₁.length + r'.length + 4 = m₂.length + 3 := hl1.symm.trans (h.trans hl2)
      simp; omega
    have hr' : ([s] ++ m₁ ++ [s]) ++ [t] ++ (c :: r') = [s] ++ m₂ ++ [s] ++ [t] := by
      simpa [List.append_assoc] using hr
    have ht_mem : t ∈ [s] ++ m₂ ++ [s] := by
      have h1 : ([s] ++ m₂ ++ [s] ++ [t])[([s] ++ m₁ ++ [s]).length]? =
          ([s] ++ m₂ ++ [s])[([s] ++ m₁ ++ [s]).length]? :=
        List.getElem?_append_left hlen
      have h2 : (([s] ++ m₁ ++ [s]) ++ [t] ++ (c :: r'))[([s] ++ m₁ ++ [s]).length]? = some t := by
        rw [List.append_assoc, List.getElem?_append_right le_rfl]
        simp
      rw [hr', h1] at h2
      exact List.mem_of_getElem? h2
    simp only [List.mem_append, List.mem_singleton] at ht_mem
    rcases ht_mem with (rfl | h) | rfl
    · exact ht hs
    · exact ht (mem_kstar_letterLang.mp hm₂ t h)
    · exact ht hs

/-- Stratification equivalence `(k : ℕ) × (s U^k t) ≃ s U* t`. -/
noncomputable def kstarLenEquiv (U : Set S) (s t : S) :
    (k : ℕ) × {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ k * {[t]}} ≃
      {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}} :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.2.1, by
      obtain ⟨u, _, hu, heq⟩ := mem_singleton_mul_pow_mul_singleton.mp p.2.2
      exact mem_singleton_mul_kstar_mul_singleton.mpr ⟨u, hu, heq⟩⟩)
    (by
      constructor
      · rintro ⟨k₁, ⟨w₁, hw₁⟩⟩ ⟨k₂, ⟨w₂, hw₂⟩⟩ h
        simp only [Subtype.mk.injEq] at h
        subst h
        obtain ⟨u₁, hl₁, _, heq₁⟩ := mem_singleton_mul_pow_mul_singleton.mp hw₁
        obtain ⟨u₂, hl₂, _, heq₂⟩ := mem_singleton_mul_pow_mul_singleton.mp hw₂
        have hlen := congrArg List.length (heq₁.symm.trans heq₂)
        simp only [List.length_append, List.length_singleton, hl₁, hl₂] at hlen
        have hk : k₁ = k₂ := by omega
        subst hk
        rfl
      · rintro ⟨w, hw⟩
        obtain ⟨u, hu, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
        exact ⟨⟨u.length, ⟨[s] ++ u ++ [t],
          mem_singleton_mul_pow_mul_singleton.mpr ⟨u, rfl, hu, rfl⟩⟩⟩, rfl⟩)

@[simp]
theorem kstarLenEquiv_val (U : Set S) (s t : S) (k : ℕ)
    (w : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ k * {[t]}}) :
    (kstarLenEquiv U s t ⟨k, w⟩).1 = w.1 := by
  rw [kstarLenEquiv]; rfl

/-- Summability and `tsum` splitting over `Option α`. -/
theorem summable_option_iff {α : Type*} {f : Option α → ℝ} :
    Summable f ↔ Summable (fun a : α ↦ f (some a)) := by
  let s : Set (Option α) := {none}
  let e : α ≃ (sᶜ : Set (Option α)) :=
    ⟨fun a ↦ ⟨some a, Option.some_ne_none a⟩,
      fun x ↦ match h : x.1 with
        | none => absurd h x.2
        | some a => a,
      fun a ↦ rfl,
      fun x ↦ by
        rcases x with ⟨o, ho⟩
        cases o with
        | none => exact absurd rfl ho
        | some a => rfl⟩
  constructor
  · intro hf
    exact hf.comp_injective (Option.some_injective _)
  · intro hf
    have hs : Summable (fun x : s ↦ f x.1) := by
      have : Finite s := Set.finite_singleton none
      exact Summable.of_finite
    have hsc : Summable (fun x : (sᶜ : Set (Option α)) ↦ f x.1) := by
      rw [← e.summable_iff]
      exact hf
    exact (hs.hasSum.add_compl hsc.hasSum).summable

theorem tsum_option_eq {α : Type*} {f : Option α → ℝ} (hf : Summable (fun a : α ↦ f (some a))) :
    ∑' x : Option α, f x = f none + ∑' a : α, f (some a) := by
  let s : Set (Option α) := {none}
  let e : α ≃ (sᶜ : Set (Option α)) :=
    ⟨fun a ↦ ⟨some a, Option.some_ne_none a⟩,
      fun x ↦ match h : x.1 with
        | none => absurd h x.2
        | some a => a,
      fun a ↦ rfl,
      fun x ↦ by
        rcases x with ⟨o, ho⟩
        cases o with
        | none => exact absurd rfl ho
        | some a => rfl⟩
  have hs : Summable (fun x : s ↦ f x.1) := by
    have : Finite s := Set.finite_singleton none
    exact Summable.of_finite
  have hsc : Summable (fun x : (sᶜ : Set (Option α)) ↦ f x.1) := by
    rw [← e.summable_iff]
    exact hf
  rw [← hs.tsum_add_tsum_compl hsc]
  congr 1
  · let _ : Unique s := ⟨⟨⟨none, rfl⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    rfl
  · exact (e.tsum_eq (fun x : (sᶜ : Set (Option α)) ↦ f x.1)).symm

end LanguageAndSumHelpers

section Lemma2AndPMC

variable {S : Type*} [Fintype S]

/-- For `s₀ ∈ A` and `t ∉ A`, the abstracted transition probability `P'(s₀ t)` equals the
reachability probability `P^{s₀}(◇ t) = P(s₀ A* t)`. -/
theorem MarkovChain.pathAbstr_prob_eq_reachProb (M : MarkovChain S) (A : Set S) {t : S}
    (hs₀ : M.init ∈ A) (ht : t ∉ A) :
    (M.pathAbstr A).prob [M.init, t] = M.reachProb A t := by
  have hsK : M.init ∈ M.keptStates A :=
    (M.mem_keptStates_iff A).mpr (Or.inr ((M.mem_inputStates_iff A).mpr ⟨hs₀, Or.inl rfl⟩))
  have htK : t ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inl ht)
  rw [M.pathAbstr_prob, abstrProb_of_kept M A (by simp) (mem_kstar_letterLang.mpr fun a ha ↦ by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hsK
    · rcases List.mem_singleton.mp ha with rfl; exact htK)]
  rw [M.reachProb_eq, M.probMass_eq_tsum, (prefixMin_redPreimage_pair A M.init t).2.1 ⟨hs₀, ht⟩]
  exact (M.probMass_eq_tsum_of_isPrefixFree (isPrefixFree_singleton_kstar_singleton ht)).symm

/-- For `s₀ ∈ A` and `t ∉ A`, `P'(s₀ t) R'(s₀ t)` equals the expected reward
`E^{s₀}(◇ t) = ∑_{x ∈ s₀ A* t} P(x) R(x)`. -/
theorem MRM.pathAbstr_prob_mul_reward_eq_expectedReward (ℳ : MRM S) (A : Set S) {t : S}
    (hs₀ : ℳ.init ∈ A) (ht : t ∉ A) :
    (ℳ.pathAbstr A).prob [ℳ.init, t] * (ℳ.pathAbstr A).reward [ℳ.init, t] =
      ℳ.expectedReward A t := by
  set M := ℳ.toMarkovChain
  have hsK : ℳ.init ∈ M.keptStates A :=
    (M.mem_keptStates_iff A).mpr (Or.inr ((M.mem_inputStates_iff A).mpr ⟨hs₀, Or.inl rfl⟩))
  have htK : t ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inl ht)
  have hkept : [ℳ.init, t] ∈ (letterLang (M.keptStates A))∗ :=
    mem_kstar_letterLang.mpr fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hsK
      · rcases List.mem_singleton.mp ha with rfl; exact htK
  rw [ℳ.pathAbstr_prob, ℳ.pathAbstr_reward, abstrProb_mul_abstrReward ℳ A (by simp) hkept,
    (prefixMin_redPreimage_pair A ℳ.init t).2.1 ⟨hs₀, ht⟩, ℳ.expectedReward_eq]

/-- Case 1 of Lemma 2: if `s ∉ A` and `t ∈ S \ (A \ I)`, then
`R'(st) = R(st)`. -/
theorem MRM.pathAbstr_reward_pair_of_not_mem (ℳ : MRM S) (A : Set S) {s t : S}
    (hs : s ∉ A) (ht : t ∈ ℳ.toMarkovChain.keptStates A) :
    (ℳ.pathAbstr A).reward [s, t] = ℳ.reward [s, t] := by
  set M := ℳ.toMarkovChain
  have hsK : s ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inl hs)
  have hkept : [s, t] ∈ (letterLang (M.keptStates A))∗ :=
    mem_kstar_letterLang.mpr fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hsK
      · rcases List.mem_singleton.mp ha with rfl; exact ht
  have hpm : prefixMin (redPreimage A {[s, t]}) = {[s, t]} := by
    by_cases htA : t ∈ A
    · exact (prefixMin_redPreimage_pair A s t).2.2.1 ⟨hs, htA⟩
    · exact (prefixMin_redPreimage_pair A s t).2.2.2 ⟨hs, htA⟩
  have hP : abstrProb M A [s, t] = M.prob [s, t] := by
    rw [abstrProb_of_kept M A (by simp) hkept, M.probMass_eq_tsum, hpm,
      ← prefixMin_singleton [s, t], ← M.probMass_eq_tsum, M.probMass_singleton]
  rw [ℳ.pathAbstr_reward]
  by_cases hpos : 0 < M.prob [s, t]
  · have hpos' : 0 < abstrProb M A [s, t] := hP.symm ▸ hpos
    rw [abstrReward_of_pos ℳ A (by simp) hpos', hP, hpm]
    let _ : Unique {w : List S // w ∈ ({[s, t]} : Language S)} :=
      ⟨⟨⟨[s, t], rfl⟩⟩, fun ⟨w, hw⟩ ↦ Subtype.ext hw⟩
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    change (M.prob [s, t])⁻¹ * (ℳ.prob [s, t] * ℳ.reward [s, t]) = ℳ.reward [s, t]
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · have h0 : M.prob [s, t] = 0 := le_antisymm (not_lt.mp hpos) (M.prob_nonneg [s, t])
    rw [abstrReward_of_prob_eq_zero ℳ A (hP.trans h0), ℳ.reward_of_prob_eq_zero [s, t] h0]

/-- Case 2 of Lemma 2: if `s ∈ I ∩ U`, `t ∈ O`, and `P'(st) > 0`, then
`R'(st) = (P'(st))⁻¹ * ∑_{y ∈ s A* t} P(y) R(y)`. -/
theorem MRM.pathAbstr_reward_pair_of_input_output (ℳ : MRM S) (A : Set S) {s t : S}
    (hs : s ∈ ℳ.toMarkovChain.inputStates A ∩ ℳ.toMarkovChain.reachingStates A)
    (ht : t ∈ ℳ.toMarkovChain.outputStates A)
    (hpos : 0 < (ℳ.pathAbstr A).prob [s, t]) :
    (ℳ.pathAbstr A).reward [s, t] =
      ((ℳ.pathAbstr A).prob [s, t])⁻¹ *
        ∑' y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t]}},
          ℳ.prob y.1 * ℳ.reward y.1 := by
  have hsA : s ∈ A := ℳ.toMarkovChain.inputStates_subset A hs.1
  have htA : t ∉ A := ℳ.toMarkovChain.outputStates_subset_compl A ht
  rw [ℳ.pathAbstr_prob] at hpos ⊢
  rw [ℳ.pathAbstr_reward, abstrReward_of_pos ℳ A (by simp) hpos,
    (prefixMin_redPreimage_pair A s t).2.1 ⟨hsA, htA⟩]

/-- **Lemma 2**: complete 3-case characterization
of `(ℳ.pathAbstr A).reward [s, t]` on 2-state sequences. -/
theorem MRM.pathAbstr_reward_pair (ℳ : MRM S) (A : Set S) (s t : S) :
    (ℳ.pathAbstr A).reward [s, t] =
      by classical exact
        if s ∉ A ∧ t ∈ ℳ.toMarkovChain.keptStates A then ℳ.reward [s, t]
        else if s ∈ ℳ.toMarkovChain.inputStates A ∩ ℳ.toMarkovChain.reachingStates A ∧
            t ∈ ℳ.toMarkovChain.outputStates A ∧ 0 < (ℳ.pathAbstr A).prob [s, t] then
          ((ℳ.pathAbstr A).prob [s, t])⁻¹ *
            ∑' y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t]}},
              ℳ.prob y.1 * ℳ.reward y.1
        else 0 := by
  classical
  set M := ℳ.toMarkovChain
  split_ifs with h1 h2
  · exact ℳ.pathAbstr_reward_pair_of_not_mem A h1.1 h1.2
  · exact ℳ.pathAbstr_reward_pair_of_input_output A h2.1 h2.2.1 h2.2.2
  · by_cases hpos : 0 < (ℳ.pathAbstr A).prob [s, t]
    · exfalso
      rw [ℳ.pathAbstr_prob] at hpos
      have hkept := kept_of_abstrProb_pos (by simp) hpos
      have hsK : s ∈ M.keptStates A := mem_kstar_letterLang.mp hkept s (by simp)
      have htK : t ∈ M.keptStates A := mem_kstar_letterLang.mp hkept t (by simp)
      have hsA : s ∈ A := by
        by_contra hsnot
        exact h1 ⟨hsnot, htK⟩
      have hsI : s ∈ M.inputStates A := by
        rcases (M.mem_keptStates_iff A).mp hsK with h | h
        · exact absurd hsA h
        · exact h
      have htA : t ∉ A := by
        intro htA
        rw [abstrProb_of_kept M A (by simp) hkept, M.probMass_eq_tsum,
          (prefixMin_redPreimage_pair A s t).1 ⟨hsA, htA⟩] at hpos
        have hz : ∀ y : {w : List S // w ∈ (0 : Language S)}, M.prob y.1 = 0 := fun y ↦ y.2.elim
        simp_rw [hz, tsum_zero] at hpos
        exact lt_irrefl 0 hpos
      rw [abstrProb_of_kept M A (by simp) hkept, M.probMass_pos_iff,
        (prefixMin_redPreimage_pair A s t).2.1 ⟨hsA, htA⟩] at hpos
      rcases hpos with ⟨w, hw, hwpos⟩
      obtain ⟨u, hu, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
      have hreach := M.mem_reachingStates_of_pos_path hsA htA hu
        (by simpa [List.append_assoc] using hwpos)
      have hpos' : 0 < (ℳ.pathAbstr A).prob [s, t] := by
        rw [ℳ.pathAbstr_prob, abstrProb_of_kept M A (by simp) hkept, M.probMass_pos_iff,
          (prefixMin_redPreimage_pair A s t).2.1 ⟨hsA, htA⟩]
        exact ⟨[s] ++ u ++ [t], hw, hwpos⟩
      exact h2 ⟨⟨hsI, hreach.1⟩, hreach.2.1, hpos'⟩
    · have h0 : (ℳ.pathAbstr A).prob [s, t] = 0 :=
        le_antisymm (not_lt.mp hpos) ((ℳ.pathAbstr A).prob_nonneg [s, t])
      exact (ℳ.pathAbstr A).reward_of_prob_eq_zero [s, t] h0

end Lemma2AndPMC

section WalkSetHelpers

variable {S : Type*}

/-- Fixed-length walks in `U` from `u` to `v` of step length `k` (word length `k + 1`). -/
private def walkSet (U : Set S) (k : ℕ) (u v : S) : Set (List S) :=
  {w : List S | w.length = k + 1 ∧ w.head? = some u ∧ w.getLast? = some v ∧ ∀ a ∈ w, a ∈ U}

/-- Every `walkSet U k u v` is finite when `S` is finite. -/
private theorem finite_walkSet [Finite S] (U : Set S) (k : ℕ) (u v : S) :
    (walkSet U k u v).Finite := by
  let f : (Fin (k + 1) → S) → List S := List.ofFn
  refine (Set.finite_range f).subset fun w hw ↦ ?_
  refine ⟨fun i ↦ w[i.1]'(hw.1.symm ▸ i.2), ?_⟩
  exact List.ext_getElem (by simp [f, hw.1]) fun n hn₁ hn₂ ↦ by
    simp only [f, List.getElem_ofFn]

/-- For `k ≥ 1`, `walkSet U k u v` coincides with `u U^(k-1) v` when `u, v ∈ U`. -/
private theorem mem_walkSet_succ_iff {U : Set S} {m : ℕ} {u v : S} (hu : u ∈ U) (hv : v ∈ U)
    {w : List S} :
    w ∈ walkSet U (m + 1) u v ↔ w ∈ ({[u]} : Language S) * (letterLang U) ^ m * {[v]} := by
  rw [mem_singleton_mul_pow_mul_singleton]
  constructor
  · rintro ⟨hlen, hhd, hlast, hall⟩
    cases w with
    | nil => simp at hlen
    | cons a t =>
      have hau : a = u := Option.some.inj hhd
      subst hau
      cases t using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton mid b =>
        have hbv : b = v := by
          have : (a :: (mid ++ [b])).getLast? = some b := by
            rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
            rfl
          exact Option.some.inj (this.symm.trans hlast)
        subst hbv
        refine ⟨mid, ?_, ?_, rfl⟩
        · simp at hlen; omega
        · intro c hc
          exact hall c (List.mem_cons_of_mem a (List.mem_append_left [b] hc))
  · rintro ⟨mid, hml, hmm, rfl⟩
    refine ⟨by simp [hml], rfl, ?_, ?_⟩
    · rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with (rfl | hc) | rfl
      · exact hu
      · exact hmm c hc
      · exact hv

end WalkSetHelpers

section SingleTransAndWalks

variable {S : Type*} [Fintype S]

/-- Canonical inclusion of one-step reaching states `U₁` into reaching states `U`. -/
def MarkovChain.oneStepToReaching (M : MarkovChain S) (A : Set S)
    (r : M.oneStepReachingFinset A) : M.reachingFinset A :=
  ⟨r.1, (M.mem_reachingFinset A).mpr
    (M.oneStepReachingStates_subset_reachingStates A ((M.mem_oneStepReachingFinset A).mp r.2))⟩

@[simp]
theorem MarkovChain.oneStepToReaching_val (M : MarkovChain S) (A : Set S)
    (r : M.oneStepReachingFinset A) :
    (M.oneStepToReaching A r).1 = r.1 := by
  rw [oneStepToReaching]

/-- Single-entry transition matrix `T_{ij} ∈ ℝ^{U × U}` with `T_{ij}(u, v) = T(u, v)` if
`(u, v) = (i, j)` and `0` otherwise. -/
noncomputable def MarkovChain.singleTransMatrix [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (i j : M.reachingFinset A) :
    Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ :=
  fun u v ↦ if u = i ∧ v = j then M.subTransMatrix A u v else 0

@[simp]
theorem MarkovChain.singleTransMatrix_apply [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (i j u v : M.reachingFinset A) :
    M.singleTransMatrix A i j u v = if u = i ∧ v = j then M.subTransMatrix A u v else 0 := by
  rw [singleTransMatrix]

/-- Decomposition `T = ∑_{i, j ∈ U} T_{ij}`. -/
theorem MarkovChain.sum_singleTransMatrix [DecidableEq S] (M : MarkovChain S) (A : Set S) :
    ∑ i : M.reachingFinset A, ∑ j : M.reachingFinset A, M.singleTransMatrix A i j =
      M.subTransMatrix A := by
  ext u v
  simp only [Matrix.sum_apply, singleTransMatrix_apply]
  have h1 : ∀ i : M.reachingFinset A,
      (∑ j : M.reachingFinset A, if u = i ∧ v = j then M.subTransMatrix A u v else 0) =
        if u = i then M.subTransMatrix A u v else 0 := by
    intro i
    by_cases hui : u = i <;> simp [hui]
  simp_rw [h1]
  simp

/-- Sandwich product formula `(X * T_{ij} * Y)(s, r) = X(s, i) · P(ij) · Y(j, r)`. -/
theorem MarkovChain.mul_singleTransMatrix_mul_apply [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (X Y : Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ)
    (i j s r : M.reachingFinset A) :
    (X * M.singleTransMatrix A i j * Y) s r = X s i * M.prob [i.1, j.1] * Y j r := by
  simp only [Matrix.mul_apply, singleTransMatrix_apply]
  have h1 : ∀ w : M.reachingFinset A,
      (∑ u : M.reachingFinset A, X s u * (if u = i ∧ w = j then M.subTransMatrix A u w else 0)) =
        if w = j then X s i * M.subTransMatrix A i j else 0 := by
    intro w
    by_cases hwj : w = j
    · subst hwj
      simp [Finset.sum_ite_eq']
    · simp [hwj]
  simp_rw [h1]
  simp

/-- Walk-sum formula for all `k : ℕ` (including `k = 0`):
`∑' w ∈ walkSet U k u v, P(w) = T^k(u, v)`. -/
private theorem tsum_walkSet_eq_pow_subTransMatrix [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (k : ℕ) (u v : M.reachingFinset A) :
    (∑' w : walkSet (M.reachingStates A) k u.1 v.1, M.prob w.1) =
      (M.subTransMatrix A ^ k) u v := by
  cases k with
  | zero =>
    by_cases huv : u = v
    · subst huv
      have hmem : [u.1] ∈ walkSet (M.reachingStates A) 0 u.1 u.1 :=
        ⟨rfl, rfl, rfl, fun a ha ↦ by
          rcases List.mem_singleton.mp ha with rfl
          exact (M.mem_reachingFinset A).mp u.2⟩
      let _ : Unique (walkSet (M.reachingStates A) 0 u.1 u.1) :=
        ⟨⟨⟨[u.1], hmem⟩⟩, fun ⟨w, hw⟩ ↦ by
          apply Subtype.ext
          rcases List.length_eq_one_iff.mp hw.1 with ⟨c, rfl⟩
          have hcu : c = u.1 := Option.some.inj hw.2.1
          simp [hcu]⟩
      rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      change M.prob [u.1] = (M.subTransMatrix A ^ 0) u u
      simp [M.prob_singleton]
    · have hempty : IsEmpty (walkSet (M.reachingStates A) 0 u.1 v.1) := by
        refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
        rcases List.length_eq_one_iff.mp hw.1 with ⟨c, rfl⟩
        have hcu : c = u.1 := Option.some.inj hw.2.1
        have hcv : c = v.1 := Option.some.inj hw.2.2.1
        exact huv (Subtype.ext (hcu.symm.trans hcv))
      rw [tsum_empty]
      simp [pow_zero, huv]
  | succ m =>
    have hu : u.1 ∈ M.reachingStates A := (M.mem_reachingFinset A).mp u.2
    have hv : v.1 ∈ M.reachingStates A := (M.mem_reachingFinset A).mp v.2
    let e : walkSet (M.reachingStates A) (m + 1) u.1 v.1 ≃
        {w : List S // w ∈ ({[u.1]} : Language S) *
          (letterLang (M.reachingStates A)) ^ m * {[v.1]}} :=
      Equiv.subtypeEquivRight fun _ ↦ mem_walkSet_succ_iff hu hv
    rw [← M.tsum_pow_word_eq_pow_subTransMatrix A m u v]
    exact e.tsum_eq fun w ↦ M.prob w.1

/-- Key matrix-language bridge (`main.tex:946–947`):
`(T^a * T_{ij} * T^b)(s, r) = P(s U^{a+b} r ∩ S^a ij S^b)`. -/
theorem MarkovChain.probMass_inter_eq_pow_mul_singleTransMatrix_mul_pow [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (a b : ℕ) (s r i j : M.reachingFinset A) :
    M.probMass
        (({[s.1]} * (letterLang (M.reachingStates A)) ^ (a + b) * {[r.1]}) ⊓
          (allLetters ^ a * {[i.1, j.1]} * allLetters ^ b)) =
      (M.subTransMatrix A ^ a * M.singleTransMatrix A i j * M.subTransMatrix A ^ b) s r := by
  set U := M.reachingStates A
  set L : Language S :=
    ({[s.1]} * (letterLang U) ^ (a + b) * {[r.1]}) ⊓
      (allLetters ^ a * {[i.1, j.1]} * allLetters ^ b)
  have hL_pf : InformationTheory.IsPrefixFree L := by
    refine isPrefixFree_of_length_eq (a + b + 2) fun w hw ↦ ?_
    obtain ⟨mid, hml, _, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw.1
    simp [hml]
  rw [M.probMass_eq_tsum_of_isPrefixFree hL_pf]
  have hsU : s.1 ∈ U := (M.mem_reachingFinset A).mp s.2
  have hrU : r.1 ∈ U := (M.mem_reachingFinset A).mp r.2
  let e : walkSet U a s.1 i.1 × walkSet U b j.1 r.1 ≃ {w : List S // w ∈ L} :=
    Equiv.ofBijective
      (fun p ↦ ⟨p.1.1 ++ p.2.1, by
        rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        have hxne : x ≠ [] := List.ne_nil_of_length_pos (by have := hx.1; omega)
        have hyne : y ≠ [] := List.ne_nil_of_length_pos (by have := hy.1; omega)
        have hxe : x = x.dropLast ++ [i.1] := by
          have hlast := List.dropLast_append_getLast hxne
          have hget : x.getLast hxne = i.1 := by
            have := List.getLast?_eq_some_getLast hxne
            exact Option.some.inj (this.symm.trans hx.2.2.1)
          simpa [hget] using hlast.symm
        have hye : y = j.1 :: y.tail := by
          cases y with
          | nil => exact absurd rfl hyne
          | cons c t =>
            have hc : c = j.1 := Option.some.inj hy.2.1
            simp [hc]
        constructor
        · have hwalk : x ++ y ∈ walkSet U ((a + b) + 1) s.1 r.1 := by
            refine ⟨by simp [hx.1, hy.1]; omega, ?_, ?_, ?_⟩
            · rw [List.head?_append_of_ne_nil _ hxne]; exact hx.2.1
            · rw [List.getLast?_append_of_ne_nil _ hyne]; exact hy.2.2.1
            · intro c hc
              rcases List.mem_append.mp hc with h | h
              · exact hx.2.2.2 c h
              · exact hy.2.2.2 c h
          exact (mem_walkSet_succ_iff hsU hrU).mp hwalk
        · refine mem_allLetters_mul_pair_mul_allLetters.mpr
            ⟨x.dropLast, y.tail, by simp [hx.1], by simp [hy.1], ?_⟩
          dsimp only
          conv_lhs => rw [hxe, hye]
          simp [List.append_assoc]⟩)
      (by
        constructor
        · rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ h
          simp only [Subtype.mk.injEq] at h
          have hxy := List.append_inj h (hx₁.1.trans hx₂.1.symm)
          exact Prod.ext (Subtype.ext hxy.1) (Subtype.ext hxy.2)
        · rintro ⟨w, hw₁, hw₂⟩
          obtain ⟨p, q, hplen, hqlen, rfl⟩ := mem_allLetters_mul_pair_mul_allLetters.mp hw₂
          have hw_walk := (mem_walkSet_succ_iff hsU hrU).mpr hw₁
          have hx_mem : p ++ [i.1] ∈ walkSet U a s.1 i.1 := by
            refine ⟨by simp [hplen], ?_, by simp, ?_⟩
            · have h1 := hw_walk.2.1
              have hne : p ++ [i.1] ≠ [] := by simp
              have h2 : (p ++ [i.1] ++ (j.1 :: q)).head? = (p ++ [i.1]).head? :=
                List.head?_append_of_ne_nil _ hne
              rw [← h2]
              simpa [List.append_assoc] using h1
            · intro c hc
              exact hw_walk.2.2.2 c (by
                have : c ∈ (p ++ [i.1]) ++ (j.1 :: q) := List.mem_append_left _ hc
                simpa [List.append_assoc] using this)
          have hy_mem : j.1 :: q ∈ walkSet U b j.1 r.1 := by
            refine ⟨by simp [hqlen], rfl, ?_, ?_⟩
            · have h1 := hw_walk.2.2.1
              have hne : j.1 :: q ≠ [] := by simp
              have h2 : ((p ++ [i.1]) ++ (j.1 :: q)).getLast? = (j.1 :: q).getLast? :=
                List.getLast?_append_of_ne_nil _ hne
              rw [← h2]
              simpa [List.append_assoc] using h1
            · intro c hc
              exact hw_walk.2.2.2 c (by
                have : c ∈ (p ++ [i.1]) ++ (j.1 :: q) := List.mem_append_right _ hc
                simpa [List.append_assoc] using this)
          refine ⟨(⟨p ++ [i.1], hx_mem⟩, ⟨j.1 :: q, hy_mem⟩), ?_⟩
          apply Subtype.ext
          simp [List.append_assoc])
  rw [← e.tsum_eq]
  have hprob : ∀ p : walkSet U a s.1 i.1 × walkSet U b j.1 r.1,
      M.prob (e p).1 = (M.prob p.1.1 * M.prob [i.1, j.1]) * M.prob p.2.1 := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    change M.prob (x ++ y) = (M.prob x * M.prob [i.1, j.1]) * M.prob y
    have hxne : x ≠ [] := List.ne_nil_of_length_pos (by have := hx.1; omega)
    have hyne : y ≠ [] := List.ne_nil_of_length_pos (by have := hy.1; omega)
    have hxe : x = x.dropLast ++ [i.1] := by
      have hlast := List.dropLast_append_getLast hxne
      have hget : x.getLast hxne = i.1 := by
        have := List.getLast?_eq_some_getLast hxne
        exact Option.some.inj (this.symm.trans hx.2.2.1)
      simpa [hget] using hlast.symm
    have hye : y = j.1 :: y.tail := by
      cases y with
      | nil => exact absurd rfl hyne
      | cons c t =>
        have hc : c = j.1 := Option.some.inj hy.2.1
        simp [hc]
    conv_lhs => rw [hxe, hye, List.append_assoc]
    have h1 : [i.1] ++ j.1 :: y.tail = i.1 :: j.1 :: y.tail := rfl
    rw [h1, M.prob_mul x.dropLast (j.1 :: y.tail) i.1, M.prob_cons_cons, ← hxe, ← hye]
    ring
  simp_rw [hprob]
  have : Finite (walkSet U a s.1 i.1) := (finite_walkSet U a s.1 i.1).to_subtype
  have : Finite (walkSet U b j.1 r.1) := (finite_walkSet U b j.1 r.1).to_subtype
  have hs1 : Summable (fun x : walkSet U a s.1 i.1 ↦ M.prob x.1 * M.prob [i.1, j.1]) :=
    Summable.of_finite
  have hs2 : Summable (fun y : walkSet U b j.1 r.1 ↦ M.prob y.1) := Summable.of_finite
  rw [← hs1.tsum_mul_tsum hs2 Summable.of_finite, tsum_mul_right,
    tsum_walkSet_eq_pow_subTransMatrix M A a s i,
    tsum_walkSet_eq_pow_subTransMatrix M A b j r,
    M.mul_singleTransMatrix_mul_apply A (M.subTransMatrix A ^ a) (M.subTransMatrix A ^ b) i j s r]

/-- Double-series identity (`main.tex:945`):
`(Q * T_{ij} * Q)(s, r) = ∑'_{a} ∑'_{b} P(s U^{a+b} r ∩ S^a ij S^b)`. -/
theorem MarkovChain.fundamentalMatrix_mul_singleTransMatrix_mul_fundamentalMatrix_apply
    [DecidableEq S] (M : MarkovChain S) (A : Set S) (s r i j : M.reachingFinset A) :
    (M.fundamentalMatrix A * M.singleTransMatrix A i j * M.fundamentalMatrix A) s r =
      ∑' a : ℕ, ∑' b : ℕ,
        M.probMass
          (({[s.1]} * (letterLang (M.reachingStates A)) ^ (a + b) * {[r.1]}) ⊓
            (allLetters ^ a * {[i.1, j.1]} * allLetters ^ b)) := by
  simp_rw [M.probMass_inter_eq_pow_mul_singleTransMatrix_mul_pow A _ _ s r i j,
    M.mul_singleTransMatrix_mul_apply A _ _ i j s r, tsum_mul_left, tsum_mul_right,
    ← M.fundamentalMatrix_apply_eq_tsum A s i, ← M.fundamentalMatrix_apply_eq_tsum A j r]

/-- Summability of `M.prob` over `u U* v` for `u, v ∈ U`. -/
theorem MarkovChain.summable_prob_kstar_reaching (M : MarkovChain S) (A : Set S)
    (u v : M.reachingFinset A) :
    Summable (fun y : {w : List S // w ∈ ({[u.1]} : Language S) *
      (letterLang (M.reachingStates A))∗ * {[v.1]}} ↦ M.prob y.1) := by
  classical
  set U := M.reachingStates A
  rw [← (kstarLenEquiv U u.1 v.1).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ M.prob_nonneg _)).mpr ⟨fun k ↦ ?_, ?_⟩
  · have : Finite {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}} := by
      let f : walkSet U (k + 1) u.1 v.1 ≃
          {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}} :=
        Equiv.subtypeEquivRight fun _ ↦
          mem_walkSet_succ_iff ((M.mem_reachingFinset A).mp u.2) ((M.mem_reachingFinset A).mp v.2)
      have := (finite_walkSet U (k + 1) u.1 v.1).to_subtype
      exact Finite.of_equiv _ f
    exact Summable.of_finite
  · refine ((M.summable_pow_subTransMatrix_apply A u v).comp_injective Nat.succ_injective).congr
      fun k ↦ (M.tsum_pow_word_eq_pow_subTransMatrix A k u v).symm

/-- For any `u, v ∈ U`, `(Q - 1)(u, v) = ∑_{y ∈ u U* v} P(y)` (`main.tex:953`). -/
theorem MarkovChain.fundamentalMatrix_sub_one_apply [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (u v : M.reachingFinset A) :
    (M.fundamentalMatrix A - 1) u v =
      ∑' y : {w : List S // w ∈ ({[u.1]} : Language S) *
        (letterLang (M.reachingStates A))∗ * {[v.1]}}, M.prob y.1 := by
  set U := M.reachingStates A
  have hQ := M.fundamentalMatrix_apply_eq_tsum A u v
  have hsplit : M.fundamentalMatrix A u v =
      (1 : Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ) u v +
        ∑' k : ℕ, (M.subTransMatrix A ^ (k + 1)) u v := by
    rw [hQ, (M.summable_pow_subTransMatrix_apply A u v).tsum_eq_zero_add, pow_zero]
  have hsub : (M.fundamentalMatrix A - 1) u v = ∑' k : ℕ, (M.subTransMatrix A ^ (k + 1)) u v := by
    rw [Matrix.sub_apply, hsplit]
    ring
  rw [hsub]
  have hsum_sig : Summable (fun p : (k : ℕ) ×
      {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}} ↦
      M.prob p.2.1) :=
    ((M.summable_prob_kstar_reaching A u v).comp_injective
      (kstarLenEquiv U u.1 v.1).injective).congr
        fun p ↦ congrArg M.prob (kstarLenEquiv_val U u.1 v.1 p.1 p.2)
  have hfib : ∀ k : ℕ,
      Summable (fun w : {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}} ↦
        M.prob w.1) := fun k ↦ by
    have : Finite {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}} := by
      let f : walkSet U (k + 1) u.1 v.1 ≃
          {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}} :=
        Equiv.subtypeEquivRight fun _ ↦
          mem_walkSet_succ_iff ((M.mem_reachingFinset A).mp u.2) ((M.mem_reachingFinset A).mp v.2)
      have := (finite_walkSet U (k + 1) u.1 v.1).to_subtype
      exact Finite.of_equiv _ f
    exact Summable.of_finite
  calc ∑' k : ℕ, (M.subTransMatrix A ^ (k + 1)) u v
      = ∑' k : ℕ,
          ∑' w : {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}},
            M.prob w.1 :=
        tsum_congr fun k ↦ (M.tsum_pow_word_eq_pow_subTransMatrix A k u v).symm
    _ = ∑' p : (k : ℕ) ×
          {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}},
          M.prob p.2.1 := (hsum_sig.tsum_sigma' hfib).symm
    _ = ∑' p : (k : ℕ) ×
          {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U) ^ k * {[v.1]}},
          M.prob (kstarLenEquiv U u.1 v.1 p).1 :=
        tsum_congr fun p ↦ congrArg M.prob (kstarLenEquiv_val U u.1 v.1 p.1 p.2).symm
    _ = ∑' y : {w : List S // w ∈ ({[u.1]} : Language S) * (letterLang U)∗ * {[v.1]}},
          M.prob y.1 := (kstarLenEquiv U u.1 v.1).tsum_eq fun w ↦ M.prob w.1

/-- Diagonal entry identity (`main.tex:949`): `Q(s, s) = 1 + ∑_{y ∈ s U* s} P(y)`. -/
theorem MarkovChain.fundamentalMatrix_diag_apply [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (s : M.reachingFinset A) :
    M.fundamentalMatrix A s s =
      1 + ∑' y : {w : List S // w ∈ ({[s.1]} : Language S) *
        (letterLang (M.reachingStates A))∗ * {[s.1]}}, M.prob y.1 := by
  have h := M.fundamentalMatrix_sub_one_apply A s s
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
  linarith

/-- Linear-algebra formula for abstracted transition probabilities ([HM25, Thm. 5]):
for `s ∈ I ∩ U` and `t ∈ O`, `P'(st) = ∑_{r ∈ U} Q(s, r) P(rt)`. -/
theorem MarkovChain.pathAbstr_prob_pair_eq_sum_fundamentalMatrix [DecidableEq S]
    (M : MarkovChain S) (A : Set S) {s t : S}
    (hs : s ∈ M.inputStates A ∩ M.reachingStates A) (ht : t ∈ M.outputStates A) :
    (M.pathAbstr A).prob [s, t] =
      ∑ r : M.reachingFinset A,
        M.fundamentalMatrix A ⟨s, (M.mem_reachingFinset A).mpr hs.2⟩ r * M.prob [r.1, t] := by
  set U := M.reachingStates A
  set sU : M.reachingFinset A := ⟨s, (M.mem_reachingFinset A).mpr hs.2⟩
  have hsA : s ∈ A := M.inputStates_subset A hs.1
  have htA : t ∉ A := M.outputStates_subset_compl A ht
  have hsK : s ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inr hs.1)
  have htK : t ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inl htA)
  have hkept : [s, t] ∈ (letterLang (M.keptStates A))∗ :=
    mem_kstar_letterLang.mpr fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hsK
      · rcases List.mem_singleton.mp ha with rfl; exact htK
  rw [M.pathAbstr_prob, abstrProb_of_kept M A (by simp) hkept, M.probMass_eq_tsum,
    (prefixMin_redPreimage_pair A s t).2.1 ⟨hsA, htA⟩]
  have hU_eq :
      (∑' w : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t]}}, M.prob w.1) =
        ∑' w : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}}, M.prob w.1 := by
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun w ↦ ⟨w.1.1, by
        obtain ⟨u, hu, heq⟩ := mem_singleton_mul_kstar_mul_singleton.mp w.1.2
        exact mem_singleton_mul_kstar_mul_singleton.mpr
          ⟨u, fun a ha ↦ M.reachingStates_subset A (hu a ha), heq⟩⟩)
      (fun w₁ w₂ h ↦ by
        cases w₁; cases w₂
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext (Subtype.ext h)) ?_ (fun _ ↦ rfl)
    rintro ⟨w, hw⟩ hne
    simp only [Function.mem_support, ne_eq] at hne
    have hpos : 0 < M.prob w := lt_of_le_of_ne (M.prob_nonneg w) (Ne.symm hne)
    obtain ⟨u, hu, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
    have hreach := (M.mem_reachingStates_of_pos_path hsA htA hu
      (by simpa [List.append_assoc] using hpos)).2.2
    exact ⟨⟨⟨[s] ++ u ++ [t], mem_singleton_mul_kstar_mul_singleton.mpr ⟨u, hreach, rfl⟩⟩, hne⟩,
      rfl⟩
  rw [hU_eq]
  have hQ_split : ∀ r : M.reachingFinset A,
      M.fundamentalMatrix A sU r * M.prob [r.1, t] =
        (1 : Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ) sU r * M.prob [r.1, t] +
          (M.fundamentalMatrix A - 1) sU r * M.prob [r.1, t] := fun r ↦ by
    rw [Matrix.sub_apply]
    ring
  simp_rw [hQ_split, Finset.sum_add_distrib]
  have h1 : (∑ r : M.reachingFinset A,
      (1 : Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ) sU r * M.prob [r.1, t]) =
      M.prob [s, t] := by
    simp [Matrix.one_apply, sU]
  rw [h1]
  simp_rw [M.fundamentalMatrix_sub_one_apply A sU _, ← tsum_mul_right]
  let e : Option ((r : M.reachingFinset A) ×
      {z : List S // z ∈ ({[s]} : Language S) * (letterLang U)∗ * {[r.1]}}) ≃
      {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}} :=
    Equiv.ofBijective
      (fun x ↦ match x with
        | none => ⟨[s, t], mem_singleton_mul_kstar_mul_singleton.mpr ⟨[], by simp, rfl⟩⟩
        | some ⟨r, z⟩ => ⟨z.1 ++ [t], by
            obtain ⟨u, hu, heq⟩ := mem_singleton_mul_kstar_mul_singleton.mp z.2
            refine mem_singleton_mul_kstar_mul_singleton.mpr ⟨u ++ [r.1], fun a ha ↦ ?_, ?_⟩
            · rcases List.mem_append.mp ha with h | h
              · exact hu a h
              · rcases List.mem_singleton.mp h with rfl; exact (M.mem_reachingFinset A).mp r.2
            · simp [heq, List.append_assoc]⟩)
      (by
        constructor
        · rintro (⟨⟩ | ⟨r₁, ⟨z₁, hz₁⟩⟩) (⟨⟩ | ⟨r₂, ⟨z₂, hz₂⟩⟩) h
          · rfl
          · simp only [Subtype.mk.injEq] at h
            obtain ⟨u, _, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hz₂
            have hlen := congrArg List.length h
            simp at hlen
          · simp only [Subtype.mk.injEq] at h
            obtain ⟨u, _, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hz₁
            have hlen := congrArg List.length h
            simp at hlen
          · simp only [Subtype.mk.injEq] at h
            have hz : z₁ = z₂ := List.append_cancel_right h
            subst hz
            obtain ⟨u₁, _, heq₁⟩ := mem_singleton_mul_kstar_mul_singleton.mp hz₁
            obtain ⟨u₂, _, heq₂⟩ := mem_singleton_mul_kstar_mul_singleton.mp hz₂
            have hr : [r₁.1] = [r₂.1] := List.append_inj_right' (heq₁.symm.trans heq₂) rfl
            have hr' : r₁ = r₂ := Subtype.ext (List.cons.inj hr).1
            subst hr'
            rfl
        · rintro ⟨w, hw⟩
          obtain ⟨u, hu, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
          cases u using List.reverseRecOn with
          | nil => exact ⟨none, by apply Subtype.ext; rfl⟩
          | append_singleton u' r =>
            have hrU : r ∈ U := hu r (by simp)
            have hu' : ∀ a ∈ u', a ∈ U := fun a ha ↦ hu a (by simp [ha])
            refine ⟨some ⟨⟨r, (M.mem_reachingFinset A).mpr hrU⟩,
              ⟨[s] ++ u' ++ [r], mem_singleton_mul_kstar_mul_singleton.mpr ⟨u', hu', rfl⟩⟩⟩, ?_⟩
            apply Subtype.ext
            simp [List.append_assoc])
  rw [← e.tsum_eq]
  have hsum_e : Summable (fun x : Option ((r : M.reachingFinset A) ×
      {z : List S // z ∈ ({[s]} : Language S) * (letterLang U)∗ * {[r.1]}}) ↦
      M.prob (e x).1) :=
    (M.summable_prob_of_isPrefixFree
      (isPrefixFree_singleton_kstar_singleton
        (fun htU ↦ htA (M.reachingStates_subset A htU)))).comp_injective e.injective
  have hsum_some : Summable (fun p : (r : M.reachingFinset A) ×
      {z : List S // z ∈ ({[s]} : Language S) * (letterLang U)∗ * {[r.1]}} ↦
      M.prob (e (some p)).1) :=
    hsum_e.comp_injective (Option.some_injective _)
  rw [tsum_option_eq hsum_some]
  congr 1
  have hprob_some : ∀ (r : M.reachingFinset A)
      (z : {z : List S // z ∈ ({[s]} : Language S) * (letterLang U)∗ * {[r.1]}}),
      M.prob (e (some ⟨r, z⟩)).1 = M.prob z.1 * M.prob [r.1, t] := by
    intro r z
    change M.prob (z.1 ++ [t]) = M.prob z.1 * M.prob [r.1, t]
    obtain ⟨u, _, heq⟩ := mem_singleton_mul_kstar_mul_singleton.mp z.2
    rw [heq]
    simpa [List.append_assoc] using M.prob_append_singleton ([s] ++ u) r.1 t
  have hfib : ∀ r : M.reachingFinset A,
      Summable (fun z : {z : List S // z ∈ ({[s]} : Language S) * (letterLang U)∗ * {[r.1]}} ↦
        M.prob (e (some ⟨r, z⟩)).1) := fun r ↦
    ((M.summable_prob_kstar_reaching A sU r).mul_right (M.prob [r.1, t])).congr
      (fun z ↦ (hprob_some r z).symm)
  rw [hsum_some.tsum_sigma' hfib, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun z ↦ hprob_some r z

end SingleTransAndWalks

end Papers.arxiv_2608_25139
