module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Nidhögg, "Certified Split Windows
   for Parallel Lexing: Recovering Boundaries Where No Byte Certifies", arXiv:2608.09761,
   https://arxiv.org/abs/2608.09761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09761.Soundness
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Length-One Specialization and Non-Vacuous Strictness

This module formalizes Sections 6 and 7 of Nicklas Nidhögg, *Certified Split Windows for Parallel
Lexing: Recovering Boundaries Where No Byte Certifies* (`arXiv:2608.09761`): Theorem 3
(`thm:specialization`) and Corollary 1 (`cor:strictness`), including a self-contained proof of the
length-one necessity theorem under standard Lean axioms.

## Main definitions

- `IsUseful`: byte $b$ is useful when $\delta(q_0, b)$ is live.
- `IsSplitPoint`: the shipped length-one predicate `is_split_point(b)` of arXiv:2608.03473 ($b$ is
  useful, no live state other than $q_0$ has a live-target $b$-transition, and $q_0$ is not
  re-entrant in $A^+$).

## Main results

- `isSplitPoint_iff_reachable`: Section 6 quantifier equivalence between live states and reachable
  states with a live-target $b$-transition.
- `specialization_length_one` (Theorem 3, `thm:specialization`): for a DFA with live initial state
  $q_0$ and every byte $b$, the model certifies `([b], 0)` if and only if `IsSplitPoint M b`.
- `not_certifiedSplitWindow_of_occurring_not_isSplitPoint`: self-contained necessity theorem for
  occurring bytes failing `IsSplitPoint`.
- `nonvacuous_strictness_length_two` (Corollary 1, `cor:strictness`): if `b` occurs in some
  completely tokenizable input and the model refuses `([b], 0)`, then `([b], 0)` is not a
  certified split window.
- `modelCertifies_singleton_iff_isCertifiedSplitWindow_of_occurring`: exactness of the cloud model
  at length one for occurring bytes.
-/

public section

namespace Papers.arxiv_2608_09761

universe u v

variable {α : Type u} {σ : Type v}

/-- A byte `b` is *useful* when $\delta(q_0, b)$ is live in $A^+$. -/
def IsUseful (M : DFA α σ) (b : α) : Prop :=
  IsLive M (M.step M.start b)

/-- The shipped length-one split-point predicate `is_split_point(b)` of Section 6:
`b` is useful, no live state other than `M.start` has a live-target `b`-transition, and `M.start`
is not re-entrant in $A^+$. -/
def IsSplitPoint (M : DFA α σ) (b : α) : Prop :=
  IsUseful M b ∧
    (∀ q : σ, IsLive M q → q ≠ M.start → ¬ IsLive M (M.step q b)) ∧
    ¬ IsReentrant M

/-- Characterization of `IsUseful`. -/
theorem isUseful_iff {M : DFA α σ} {b : α} :
    IsUseful M b ↔ IsLive M (M.step M.start b) := by
  rfl

/-- Characterization of `IsSplitPoint`. -/
theorem isSplitPoint_iff {M : DFA α σ} {b : α} :
    IsSplitPoint M b ↔
      IsUseful M b ∧
      (∀ q : σ, IsLive M q → q ≠ M.start → ¬ IsLive M (M.step q b)) ∧
      ¬ IsReentrant M := by
  rfl

/-- Section 6 quantifier equivalence: quantifying over live states with a live-target `b`-transition
is equivalent to quantifying over reachable states with a live-target `b`-transition. -/
theorem isSplitPoint_iff_reachable (M : DFA α σ) (b : α) :
    IsSplitPoint M b ↔
      IsUseful M b ∧
      (∀ q : σ, IsReachable M q → q ≠ M.start → ¬ IsLive M (M.step q b)) ∧
      ¬ IsReentrant M := by
  rw [isSplitPoint_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h q hreach hne hstep
    exact h q (isLive_of_isReachable_step_isLive hreach hstep) hne hstep
  · intro h q hlive hne hstep
    exact h q ((isLive_iff.mp hlive).1) hne hstep

/-- **Theorem 3 (`thm:specialization`, Specialization to length one)**: when $q_0$ is live (i.e.,
the token set is non-empty), for every byte `b` the model certifies `([b], 0)` if and only if
`IsSplitPoint M b` holds. -/
theorem specialization_length_one {M : DFA α σ} (hstart : IsLive M M.start) (b : α) :
    ModelCertifies M [b] 0 ↔ IsSplitPoint M b := by
  obtain ⟨qacc, hqacc_live, hqacc_mem⟩ := exists_live_accepting_of_isLive_start hstart
  rw [modelCertifies_iff, isSplitPoint_iff]
  constructor
  · rintro ⟨_, _, hne, huniv⟩
    rw [runCloud_singleton] at hne huniv
    -- Clause 1: b is useful.
    have huse : IsUseful M b := by
      obtain ⟨p, hp⟩ := hne
      have hp2 : p.2 = Origin.offset 0 := huniv p hp
      rw [mem_cloudStep_iff] at hp
      rcases hp with ⟨q, ω, hmem, _, hstep_live, rfl⟩ | ⟨_, hstep_live, _⟩
      · have hω : ω = Origin.before := (mem_initCloud.mp hmem).2
        subst hω
        by_cases hren : ¬ IsReentrant M ∧ q = M.start
        · rw [hren.2] at hstep_live
          exact hstep_live
        · have hkeep : IsReentrant M ∨ q ≠ M.start := by tauto
          simp only [directOrigin_eq_self hkeep] at hp2
          simp at hp2
      · exact hstep_live
    -- Clause 2: no live state q ≠ M.start has a live-target b-transition.
    have hno_other : ∀ q : σ, IsLive M q → q ≠ M.start → ¬ IsLive M (M.step q b) := by
      intro q hq hne_st hstep_live
      have hmem : (M.step q b, directOrigin M q Origin.before 0) ∈
          cloudStep M (initCloud M) b 0 :=
        mem_cloudStep_of_direct (mem_initCloud.mpr ⟨hq, rfl⟩) hq hstep_live
      have horig := huniv _ hmem
      simp only [directOrigin_eq_self (Or.inr hne_st)] at horig
      simp at horig
    -- Clause 3: M.start is not re-entrant.
    have hnr : ¬ IsReentrant M := by
      intro hre
      have hmem : (M.step M.start b, directOrigin M M.start Origin.before 0) ∈
          cloudStep M (initCloud M) b 0 :=
        mem_cloudStep_of_direct (mem_initCloud.mpr ⟨hstart, rfl⟩) hstart huse
      have horig := huniv _ hmem
      simp only [directOrigin_eq_self (Or.inl hre)] at horig
      simp at horig
    exact ⟨huse, hno_other, hnr⟩
  · rintro ⟨huse, hno_other, hnr⟩
    refine ⟨List.cons_ne_nil _ _, Nat.zero_lt_one, ?_, ?_⟩
    · rw [runCloud_singleton]
      exact ⟨(M.step M.start b, Origin.offset 0),
        mem_cloudStep_of_seed (mem_initCloud.mpr ⟨hqacc_live, rfl⟩) hqacc_live hqacc_mem huse⟩
    · intro p hp
      rw [runCloud_singleton, mem_cloudStep_iff] at hp
      rcases hp with ⟨q, ω, hmem, hq_live, hstep_live, rfl⟩ | ⟨_, _, rfl⟩
      · by_cases hqst : q = M.start
        · subst hqst
          exact directOrigin_start_of_not_isReentrant hnr ω 0
        · exact absurd hstep_live (hno_other q hq_live hqst)
      · rfl

/-- Self-contained necessity theorem for length-one split points: if a non-nullable DFA `M` has a
completely tokenizable input containing `b` and `¬ IsSplitPoint M b`, then `([b], 0)` is not a
certified split window. -/
theorem not_certifiedSplitWindow_of_occurring_not_isSplitPoint {M : DFA α σ}
    (hnn : IsNonNullable M) {b : α}
    (hocc_ex : ∃ (x : List α) (t : ℕ), IsCompletelyTokenizable M x ∧ ContainsAt x [b] t)
    (hnsp : ¬ IsSplitPoint M b) :
    ¬ IsCertifiedSplitWindow M [b] 0 := by
  classical
  intro hcert
  rcases hocc_ex with ⟨x₀, t₀, hct₀, hocc₀⟩
  rcases isCompletelyTokenizable_iff.mp hct₀ with ⟨ts₀, htok₀⟩
  have ht₀_lt : t₀ < x₀.length := by
    have := hocc₀.length_le
    simp at this
    omega
  -- Step 1: Since `([b], 0)` is certified, the covering token at `t₀` starts at `t₀`, so `b` is
  -- useful.
  have hstart₀ : coveringTokenStart ts₀ t₀ = t₀ := by
    have h := (isCertifiedSplitWindow_iff.mp hcert).2.2 x₀ ts₀ t₀ htok₀ hocc₀
    simpa using h
  obtain ⟨e₀, _, ht₀_lt_e₀, he₀_le, hacc₀, _, _⟩ := exists_covering_span hnn htok₀ ht₀_lt
  rw [hstart₀] at hacc₀
  have hxb : x₀[t₀] = b := by
    have h := getElem_of_containsAt hocc₀ (j := 0) (by simp)
    simpa using h
  have hsplit₀ : [b] ++ x₀.extract (t₀ + 1) e₀ = x₀.extract t₀ e₀ := by
    rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
    have hdrop : x₀.drop t₀ = x₀[t₀] :: x₀.drop (t₀ + 1) := List.drop_eq_getElem_cons ht₀_lt
    rw [hdrop, hxb]
    have hsub : e₀ - t₀ = (e₀ - (t₀ + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]
    rfl
  have huse : IsUseful M b := by
    have hlive := isLive_eval_prefix_of_accepts (hsplit₀.symm ▸ hacc₀)
    simpa [isUseful_iff, DFA.eval_singleton] using hlive
  -- Step 2: Since `IsUseful M b` holds but `¬ IsSplitPoint M b`, build a single-token input
  -- `u ++ [b] ++ v` with `u ≠ []` accepted by `M`, placing `b` strictly inside the token.
  rw [isSplitPoint_iff] at hnsp
  have hfail : (∃ q : σ, IsLive M q ∧ q ≠ M.start ∧ IsLive M (M.step q b)) ∨ IsReentrant M := by
    by_contra hneither
    push Not at hneither
    exact hnsp ⟨huse, fun q hq hne hstep ↦ hneither.1 q hq hne hstep, hneither.2⟩
  have hbad : ∃ u v : List α, u ≠ [] ∧ u ++ [b] ++ v ∈ M.accepts := by
    rcases hfail with ⟨q, hq_live, hq_ne, hstep_live⟩ | hre
    · rcases isReachable_iff.mp (isLive_iff.mp hq_live).1 with ⟨u, hu⟩
      rcases isCoaccessible_iff.mp (isLive_iff.mp hstep_live).2 with ⟨v, hv⟩
      have hu_ne : u ≠ [] := by
        intro hnil
        subst hnil
        exact hq_ne hu.symm
      refine ⟨u, v, hu_ne, ?_⟩
      rw [DFA.mem_accepts, DFA.eval, List.append_assoc, DFA.evalFrom_of_append]
      change M.evalFrom (M.eval u) (b :: v) ∈ M.accept
      rw [hu, DFA.evalFrom_cons]
      exact hv
    · obtain ⟨u, hu_ne, hu_eval, _⟩ := (isReentrant_iff_nonempty_live_cycle M).mp hre
      rcases isCoaccessible_iff.mp (isLive_iff.mp huse).2 with ⟨v, hv⟩
      refine ⟨u, v, hu_ne, ?_⟩
      rw [DFA.mem_accepts, DFA.eval, List.append_assoc, DFA.evalFrom_of_append]
      change M.evalFrom (M.eval u) (b :: v) ∈ M.accept
      rw [hu_eval, DFA.evalFrom_cons]
      exact hv
  rcases hbad with ⟨u, v, hu_ne, hacc_x⟩
  set x := u ++ [b] ++ v
  have htok_x : IsMaximalMunchTokenization M x [x] :=
    isMaximalMunchTokenization_singleton hacc_x
  have hocc_x : ContainsAt x [b] u.length :=
    containsAt_iff_exists_append.mpr ⟨u, v, rfl, rfl⟩
  have hcov := (isCertifiedSplitWindow_iff.mp hcert).2.2 x [x] u.length htok_x hocc_x
  have hlt : u.length < x.length := by
    simp [x]
  simp only [List.length_singleton, Nat.add_sub_cancel, Nat.add_zero] at hcov
  rw [coveringTokenStart_cons_of_lt x [] hlt] at hcov
  exact hu_ne (List.eq_nil_of_length_eq_zero hcov.symm)

/-- **Corollary 1 (`cor:strictness`, Non-vacuous strictness begins at length two)**: for a
non-nullable DFA `M` and a byte `b` occurring in some completely tokenizable input, if the model
refuses `([b], 0)`, then `([b], 0)` is not a certified split window. -/
theorem nonvacuous_strictness_length_two {M : DFA α σ} (hnn : IsNonNullable M) {b : α}
    (hocc : ∃ (x : List α) (t : ℕ), IsCompletelyTokenizable M x ∧ ContainsAt x [b] t)
    (hrefuse : ¬ ModelCertifies M [b] 0) :
    ¬ IsCertifiedSplitWindow M [b] 0 := by
  have hstart : IsLive M M.start := by
    rcases hocc with ⟨x, t, hct, hcat⟩
    rcases isCompletelyTokenizable_iff.mp hct with ⟨ts, htok⟩
    have hx_ne : x ≠ [] :=
      List.ne_nil_of_length_pos (by have := hcat.length_le; simp at this; omega)
    exact isLive_start_of_isMaximalMunchTokenization_ne_nil htok hx_ne
  have hnsp : ¬ IsSplitPoint M b := fun hsp ↦
    hrefuse ((specialization_length_one hstart b).mpr hsp)
  exact not_certifiedSplitWindow_of_occurring_not_isSplitPoint hnn hocc hnsp

/-- Exactness of the cloud model at length one for occurring bytes (combining Theorem 1 and
Corollary 1). -/
theorem modelCertifies_singleton_iff_isCertifiedSplitWindow_of_occurring {M : DFA α σ}
    (hnn : IsNonNullable M) {b : α}
    (hocc : ∃ (x : List α) (t : ℕ), IsCompletelyTokenizable M x ∧ ContainsAt x [b] t) :
    ModelCertifies M [b] 0 ↔ IsCertifiedSplitWindow M [b] 0 :=
  ⟨soundness_of_modelCertifies hnn, fun hcert ↦ by
    by_contra hrefuse
    exact nonvacuous_strictness_length_two hnn hocc hrefuse hcert⟩

end Papers.arxiv_2608_09761

end
