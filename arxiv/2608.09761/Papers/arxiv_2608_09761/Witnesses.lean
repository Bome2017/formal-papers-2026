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

public import Papers.arxiv_2608_09761.Quotient
public import Papers.arxiv_2608_09761.Specialization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Paper Witnesses: Soundness, Separations, Predecessor Refutation, and Quotient

This module formalizes the analytical examples and counterexamples from Sections 2, 3, and 5 of
Nicklas Nidhögg, *Certified Split Windows for Parallel Lexing: Recovering Boundaries Where No Byte
Certifies* (`arXiv:2608.09761`).

## Main results

1. **Vacuous certificate (`{"0", "00", "01"}`, Section 2)**: `vacuousDFA_modelCertifies` and
   `vacuousDFA_certified_not_witnessed` — the model certifies `("1001", 2)`, yet no completely
   tokenizable input contains `"1001"`.
2. **Boundary vs. covering-origin separation (`{"a", "abx", "b", "x"}`, Sections 2 & 7)**:
   `sepDFA_offset_zero_is_boundary` and `sepDFA_not_certified_ab`.
3. **Discarded restart-on-failure predecessor refutation (`{"a", "abc", "bx", "x"}`, Section 3)**:
   `predDFA_predecessor_refuted` and `predDFA_repaired_witnessed_one`.
4. **Freshness necessity and saturated-state unanimity (`{a+, b}`, Section 5)**:
   `aPlusBDFA_freshness_necessary` and `aPlusBDFA_saturated_still_certifies`.
-/

public section

namespace Papers.arxiv_2608_09761

private theorem mk_tok_two {α σ : Type*} {M : DFA α σ} {t₁ t₂ : List α}
    (hacc₁ : t₁ ∈ M.accepts) (hacc₂ : t₂ ∈ M.accepts)
    (hno : ∀ n : ℕ, t₁.length < n → n ≤ (t₁ ++ t₂).length → (t₁ ++ t₂).take n ∉ M.accepts) :
    IsMaximalMunchTokenization M (t₁ ++ t₂) [t₁, t₂] :=
  IsMaximalMunchTokenization.cons (isLongestAcceptingPrefix_of_take_not_mem hacc₁ hno)
    (isMaximalMunchTokenization_singleton hacc₂)

/-! ### 1. Vacuous certificate witness: `{"0", "00", "01"}` (Section 2) -/

section VacuousWitness

/-- DFA for token set `{"0", "00", "01"}` over `{0, 1}` (`Fin 2`):
states `0 = q₀`, `1 = "0"` (acc), `2 = "00" | "01"` (acc), `3 = dead`. -/
def vacuousDFA : DFA (Fin 2) (Fin 4) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | 1, _ => 2
    | _, _ => 3
  start := 0
  accept := {1, 2}

private instance instDecidableVacuousDFAAccept : DecidablePred (· ∈ vacuousDFA.accept) :=
  fun q ↦ by unfold vacuousDFA; dsimp; infer_instance

private theorem vacuousDFA_nonNullable : IsNonNullable vacuousDFA := by
  rw [isNonNullable_iff]; decide

private theorem vacuousDFA_dead (u : List (Fin 2)) : vacuousDFA.evalFrom (3 : Fin 4) u = 3 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem vacuousDFA_isLive_iff (q : Fin 4) :
    IsLive vacuousDFA q ↔ q = 0 ∨ q = 1 ∨ q = 2 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0, 0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change vacuousDFA.evalFrom 3 w ∈ vacuousDFA.accept at hw
    rw [vacuousDFA_dead w] at hw
    exact absurd hw (by decide)

private theorem vacuousDFA_accepts_iff (w : List (Fin 2)) :
    w ∈ vacuousDFA.accepts ↔ w = [0] ∨ w = [0, 0] ∨ w = [0, 1] := by
  constructor
  · intro hw
    rw [DFA.mem_accepts] at hw
    match w with
    | [] => exact absurd hw (by decide)
    | [a] => fin_cases a <;> first | (left; rfl) | exact absurd hw (by decide)
    | [a, b] =>
      fin_cases a <;> fin_cases b <;>
        first | (right; left; rfl) | (right; right; rfl) | exact absurd hw (by decide)
    | a :: b :: c :: rest =>
      have h3 : vacuousDFA.eval (a :: b :: c :: rest) = 3 := by
        change vacuousDFA.evalFrom (vacuousDFA.step (vacuousDFA.step (vacuousDFA.step 0 a) b) c)
          rest = 3
        have hs : vacuousDFA.step (vacuousDFA.step (vacuousDFA.step 0 a) b) c = 3 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
        rw [hs]
        exact vacuousDFA_dead rest
      rw [h3] at hw
      exact absurd hw (by decide)
  · rintro (rfl | rfl | rfl) <;> rw [DFA.mem_accepts] <;> decide

/-- Over `{"0", "00", "01"}`, the cloud model certifies `("1001", 2)` (and hence `"1001"` is
vacuously a certified split window at origin `2`). -/
theorem vacuousDFA_modelCertifies : ModelCertifies vacuousDFA [1, 0, 0, 1] 2 := by
  have hstep1 : runCloud vacuousDFA [1] = {(2, Origin.before)} := by
    rw [runCloud_singleton]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, hp, hst, heq⟩ | ⟨_, hst, _⟩)
      · have hω₀ : ω₀ = Origin.before := (mem_initCloud.mp hmem).2
        subst hω₀
        rw [vacuousDFA_isLive_iff] at hp hst
        rcases hp with rfl | rfl | rfl
        · exact absurd hst (by decide)
        · rw [directOrigin_eq_self (Or.inr (by decide))] at heq
          simpa [vacuousDFA] using heq
        · exact absurd hst (by decide)
      · rw [vacuousDFA_isLive_iff] at hst
        exact absurd hst (by decide)
    · rintro ⟨rfl, rfl⟩
      left
      refine ⟨1, Origin.before, mem_initCloud.mpr ⟨(vacuousDFA_isLive_iff 1).mpr (by decide), rfl⟩,
        (vacuousDFA_isLive_iff 1).mpr (by decide), (vacuousDFA_isLive_iff 2).mpr (by decide), ?_⟩
      rw [directOrigin_eq_self (Or.inr (by decide))]
      rfl
  have hstep2 : runCloud vacuousDFA [1, 0] = {(1, Origin.offset 1)} := by
    have hsplit : ([1, 0] : List (Fin 2)) = [1] ++ [0] := rfl
    rw [hsplit, runCloud_append_singleton, hstep1]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, hst, _⟩ | ⟨_, _, heq⟩)
      · rw [Set.mem_singleton_iff] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        rw [vacuousDFA_isLive_iff] at hst
        exact absurd hst (by decide)
      · simpa [vacuousDFA] using heq
    · rintro ⟨rfl, rfl⟩
      right
      refine ⟨⟨2, Origin.before, Set.mem_singleton _, (vacuousDFA_isLive_iff 2).mpr (by decide),
        by decide⟩, (vacuousDFA_isLive_iff 1).mpr (by decide), rfl⟩
  have hstep3 : runCloud vacuousDFA [1, 0, 0] = {(2, Origin.offset 1), (1, Origin.offset 2)} := by
    have hsplit : ([1, 0, 0] : List (Fin 2)) = [1, 0] ++ [0] := rfl
    rw [hsplit, runCloud_append_singleton, hstep2]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, _, heq⟩ | ⟨_, _, heq⟩)
      · rw [Set.mem_singleton_iff] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        left
        rw [directOrigin_eq_self (Or.inr (by decide))] at heq
        simpa [vacuousDFA] using heq
      · right
        simpa [vacuousDFA] using heq
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left
        refine ⟨1, Origin.offset 1, Set.mem_singleton _, (vacuousDFA_isLive_iff 1).mpr (by decide),
          (vacuousDFA_isLive_iff 2).mpr (by decide), ?_⟩
        rw [directOrigin_eq_self (Or.inr (by decide))]
        rfl
      · right
        refine ⟨⟨1, Origin.offset 1, Set.mem_singleton _,
          (vacuousDFA_isLive_iff 1).mpr (by decide), by decide⟩,
          (vacuousDFA_isLive_iff 1).mpr (by decide), rfl⟩
  have hstep4 : runCloud vacuousDFA [1, 0, 0, 1] = {(2, Origin.offset 2)} := by
    have hsplit : ([1, 0, 0, 1] : List (Fin 2)) = [1, 0, 0] ++ [1] := rfl
    rw [hsplit, runCloud_append_singleton, hstep3]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, hst, heq⟩ | ⟨_, hst, _⟩)
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rw [vacuousDFA_isLive_iff] at hst
          exact absurd hst (by decide)
        · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rw [directOrigin_eq_self (Or.inr (by decide))] at heq
          simpa [vacuousDFA] using heq
      · rw [vacuousDFA_isLive_iff] at hst
        exact absurd hst (by decide)
    · rintro ⟨rfl, rfl⟩
      left
      refine ⟨1, Origin.offset 2, Set.mem_insert_of_mem _ (Set.mem_singleton _),
        (vacuousDFA_isLive_iff 1).mpr (by decide), (vacuousDFA_isLive_iff 2).mpr (by decide), ?_⟩
      rw [directOrigin_eq_self (Or.inr (by decide))]
      rfl
  rw [modelCertifies_iff, hstep4]
  refine ⟨by decide, by decide, ⟨(2, Origin.offset 2), Set.mem_singleton _⟩, fun p hp ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hp
  rw [hp]

/-- Over `{"0", "00", "01"}`, `("1001", 2)` is a certified split window (by Soundness), yet it is
not witnessed: no completely tokenizable input contains `"1001"`. -/
theorem vacuousDFA_certified_not_witnessed :
    IsCertifiedSplitWindow vacuousDFA [1, 0, 0, 1] 2 ∧
    ¬ IsWitnessedWindow vacuousDFA [1, 0, 0, 1] 2 := by
  refine ⟨soundness_of_modelCertifies vacuousDFA_nonNullable vacuousDFA_modelCertifies, ?_⟩
  rw [isWitnessedWindow_iff]
  rintro ⟨_, x, t, hct, hocc⟩
  rcases isCompletelyTokenizable_iff.mp hct with ⟨ts, htok⟩
  have ht_lt : t < x.length := by have := hocc.length_le; simp at this; omega
  obtain ⟨e, hs_le, ht_lt_e, he_le, hacc, _, hnext⟩ :=
    exists_covering_span vacuousDFA_nonNullable htok ht_lt
  set s := coveringTokenStart ts t
  have hx0 : x[t] = 1 := by simpa using getElem_of_containsAt hocc (j := 0) (by decide)
  have he_eq : e = t + 1 := by
    have htok_cases := (vacuousDFA_accepts_iff _).mp hacc
    have hidx : (x.extract s e)[t - s]'(by
        rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega) = 1 := by
      simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
      have hadd : s + (t - s) = t := by omega
      simp [hadd, hx0]
    rcases htok_cases with h0 | h00 | h01
    · have hlen := congrArg List.length h0
      rw [List.extract_eq_take_drop, List.length_take, List.length_drop] at hlen
      simp only [List.length_singleton] at hlen
      have hts : t - s = 0 := by omega
      simp [h0, hts] at hidx
    · have hlen := congrArg List.length h00
      rw [List.extract_eq_take_drop, List.length_take, List.length_drop] at hlen
      simp only [List.length_cons, List.length_nil] at hlen
      have hts : t - s = 0 ∨ t - s = 1 := by omega
      rcases hts with h | h <;> simp [h00, h] at hidx
    · have hlen := congrArg List.length h01
      rw [List.extract_eq_take_drop, List.length_take, List.length_drop] at hlen
      simp only [List.length_cons, List.length_nil] at hlen
      have hts : t - s = 0 ∨ t - s = 1 := by omega
      rcases hts with h | h
      · simp [h01, h] at hidx
      · omega
  have hcov_t1 : coveringTokenStart ts (t + 1) = t + 1 := by
    have := hnext (by have := hocc.length_le; simp at this; omega)
    rwa [he_eq] at this
  obtain ⟨_, ts₂, _, _, htok₂⟩ :=
    exists_suffix_tokenization_of_coveringTokenStart htok (i := t + 1)
      (by have := hocc.length_le; simp at this; omega)
  rw [hcov_t1] at htok₂
  have hdrop_eq : ∃ suf : List (Fin 2), x.drop (t + 1) = 0 :: 0 :: 1 :: suf := by
    rcases containsAt_iff_exists_append.mp hocc with ⟨pre, suf, rfl, rfl⟩
    refine ⟨suf, ?_⟩
    rw [List.append_assoc, List.drop_append]
    have hpre : pre.drop (pre.length + 1) = [] := List.drop_eq_nil_of_le (Nat.le_succ _)
    rw [hpre, List.nil_append, Nat.add_sub_cancel_left]
    rfl
  rcases hdrop_eq with ⟨suf, hdrop⟩
  rw [hdrop] at htok₂
  have hdecomp : ∀ {y : List (Fin 2)}, IsMaximalMunchTokenization vacuousDFA y ts₂ →
      y = 0 :: 0 :: 1 :: suf →
      ∃ tok rem ts', 0 :: 0 :: 1 :: suf = tok ++ rem ∧
        IsLongestAcceptingPrefix vacuousDFA (tok ++ rem) tok ∧
        IsMaximalMunchTokenization vacuousDFA rem ts' := by
    intro y hy heq
    cases hy with
    | nil => simp at heq
    | @cons tok rem ts' hmax htail => exact ⟨tok, rem, ts', heq.symm, hmax, htail⟩
  obtain ⟨tok, rem, ts', heq, hmax, htail⟩ := hdecomp htok₂ rfl
  have hmax' := isLongestAcceptingPrefix_iff.mp hmax
  have htok_eq : tok = [0, 0] := by
    rcases (vacuousDFA_accepts_iff tok).mp hmax'.2.1 with rfl | rfl | rfl
    · have h00_pref : ([0, 0] : List (Fin 2)) <+: [0] ++ rem := by
        rw [← heq]; exact ⟨1 :: suf, rfl⟩
      have hle := hmax'.2.2 [0, 0] h00_pref ((vacuousDFA_accepts_iff _).mpr (by simp))
      simp at hle
    · rfl
    · simp at heq
  subst htok_eq
  have hrem : rem = 1 :: suf := by
    have := congrArg (List.drop 2) heq
    simpa using this.symm
  rw [hrem] at htail
  have hdecomp2 : ∀ {y : List (Fin 2)}, IsMaximalMunchTokenization vacuousDFA y ts' →
      y = 1 :: suf → ∃ tok2 rem2, 1 :: suf = tok2 ++ rem2 ∧ tok2 ∈ vacuousDFA.accepts := by
    intro y hy heq2
    cases hy with
    | nil => simp at heq2
    | @cons tok2 rem2 _ hmax2 _ =>
      exact ⟨tok2, rem2, heq2.symm, (isLongestAcceptingPrefix_iff.mp hmax2).2.1⟩
  obtain ⟨tok2, rem2, heq2, hacc2⟩ := hdecomp2 htail rfl
  rcases (vacuousDFA_accepts_iff tok2).mp hacc2 with rfl | rfl | rfl <;> simp at heq2

end VacuousWitness

/-! ### 2. Boundary vs. covering-origin separation: `{"a", "abx", "b", "x"}` (Sections 2 & 7) -/

section SeparationWitness

/-- DFA for `{"a", "abx", "b", "x"}` over `{a=0, b=1, x=2}`:
`0 = q₀`, `1 = "a"` (acc), `2 = "ab"`, `3 = "abx" | "b" | "x"` (acc), `4 = dead`. -/
def sepDFA : DFA (Fin 3) (Fin 5) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | 0, 1 => 3
    | 0, 2 => 3
    | 1, 1 => 2
    | 2, 2 => 3
    | _, _ => 4
  start := 0
  accept := {1, 3}

private instance instDecidableSepDFAAccept : DecidablePred (· ∈ sepDFA.accept) :=
  fun q ↦ by unfold sepDFA; dsimp; infer_instance

private theorem sepDFA_nonNullable : IsNonNullable sepDFA := by
  rw [isNonNullable_iff]; decide

private theorem sepDFA_dead (u : List (Fin 3)) : sepDFA.evalFrom (4 : Fin 5) u = 4 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem sepDFA_isLive_iff (q : Fin 5) : IsLive sepDFA q ↔ q ≠ 4 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0, 1], rfl⟩, ⟨[2], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[1], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change sepDFA.evalFrom 4 w ∈ sepDFA.accept at hw
    rw [sepDFA_dead w] at hw
    exact absurd hw (by decide)

private theorem sepDFA_not_reentrant : ¬ IsReentrant sepDFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q <;> fin_cases b <;> exact absurd hstep (by decide)

/-- In `{"a", "abx", "b", "x"}`, byte `a` is a certified split point, so offset `0` of `"ab"` is
always a fixed safe token boundary. -/
theorem sepDFA_offset_zero_is_boundary :
    IsCertifiedSplitWindow sepDFA [0] 0 := by
  have hsp : IsSplitPoint sepDFA 0 := by
    rw [isSplitPoint_iff, isUseful_iff]
    refine ⟨(sepDFA_isLive_iff 1).mpr (by decide), ?_, sepDFA_not_reentrant⟩
    intro q hq hne hst
    rw [sepDFA_isLive_iff] at hq hst
    fin_cases q
    · exact hne rfl
    · exact hst rfl
    · exact hst rfl
    · exact hst rfl
    · exact hq rfl
  have hmc : ModelCertifies sepDFA [0] 0 :=
    (specialization_length_one ((sepDFA_isLive_iff 0).mpr (by decide)) 0).mpr hsp
  exact soundness_of_modelCertifies sepDFA_nonNullable hmc

/-- Yet in `{"a", "abx", "b", "x"}`, the covering token's origin for the final byte of `"ab"` is
not fixed (`1` in `"ab"`, `0` in `"abx"`), so `("ab", o)` is not a certified split window for any
`o`. -/
theorem sepDFA_not_certified_ab (o : ℕ) : ¬ IsCertifiedSplitWindow sepDFA [0, 1] o := by
  rw [isCertifiedSplitWindow_iff]
  rintro ⟨_, _, hcert⟩
  have htok_ab : IsMaximalMunchTokenization sepDFA [0, 1] [[0], [1]] := by
    refine mk_tok_two (t₁ := [0]) (t₂ := [1]) (by rw [DFA.mem_accepts]; decide)
      (by rw [DFA.mem_accepts]; decide) fun n hgt hle ↦ ?_
    have hn : n = 2 := by simp at hgt hle; omega
    subst hn
    rw [DFA.mem_accepts]; decide
  have htok_abx : IsMaximalMunchTokenization sepDFA [0, 1, 2] [[0, 1, 2]] :=
    isMaximalMunchTokenization_singleton (by rw [DFA.mem_accepts]; decide)
  have h1 := hcert [0, 1] [[0], [1]] 0 htok_ab
    (containsAt_iff_exists_append.mpr ⟨[], [], rfl, rfl⟩)
  have h2 := hcert [0, 1, 2] [[0, 1, 2]] 0 htok_abx
    (containsAt_iff_exists_append.mpr ⟨[], [2], rfl, rfl⟩)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel] at h1 h2
  rw [coveringTokenStart_cons_of_le [0] [[1]] (by decide),
    coveringTokenStart_cons_of_lt [1] [] (by decide)] at h1
  rw [coveringTokenStart_cons_of_lt [0, 1, 2] [] (by decide)] at h2
  simp at h1 h2
  omega

end SeparationWitness

/-! ### 3. Refutation of the discarded restart-on-failure predecessor (Section 3) -/

section PredecessorRefutation

/-- Restart-on-failure predecessor step (Section 3, "The discarded predecessor"):
a live state that cannot consume `b` into a live state restarts at `(δ(q₀, b), j)`. -/
def restartCloudStep {α σ : Type*} (M : DFA α σ) (C : Cloud σ) (b : α) (j : ℕ) : Cloud σ :=
  { p |
    (∃ q ω, (q, ω) ∈ C ∧ IsLive M q ∧ IsLive M (M.step q b) ∧
      p = (M.step q b, directOrigin M q ω j)) ∨
    (∃ q ω, (q, ω) ∈ C ∧ IsLive M q ∧ ¬ IsLive M (M.step q b) ∧
      IsLive M (M.step M.start b) ∧ p = (M.step M.start b, Origin.offset j)) }

/-- Run the discarded restart-on-failure model across a word `W`. -/
def runRestartCloud {α σ : Type*} (M : DFA α σ) (W : List α) : Cloud σ :=
  let rec go : Cloud σ → List α → ℕ → Cloud σ
    | C, [], _ => C
    | C, b :: w, j => go (restartCloudStep M C b j) w (j + 1)
  go (initCloud M) W 0

/-- Certification predicate of the discarded restart-on-failure predecessor. -/
def PredecessorCertifies {α σ : Type*} (M : DFA α σ) (W : List α) (o : ℕ) : Prop :=
  W ≠ [] ∧ o < W.length ∧ (runRestartCloud M W).Nonempty ∧
    ∀ p ∈ runRestartCloud M W, p.2 = Origin.offset o

/-- DFA for `{"a", "abc", "bx", "x"}` over `{a=0, b=1, c=2, x=3}`:
`0 = q₀`, `1 = "a"` (acc), `2 = "ab"`, `3 = "b"`, `4 = "abc" | "bx" | "x"` (acc), `5 = dead`. -/
def predDFA : DFA (Fin 4) (Fin 6) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | 0, 1 => 3
    | 0, 3 => 4
    | 1, 1 => 2
    | 2, 2 => 4
    | 3, 3 => 4
    | _, _ => 5
  start := 0
  accept := {1, 4}

private instance instDecidablePredDFAAccept : DecidablePred (· ∈ predDFA.accept) :=
  fun q ↦ by unfold predDFA; dsimp; infer_instance

private theorem predDFA_nonNullable : IsNonNullable predDFA := by
  rw [isNonNullable_iff]; decide

private theorem predDFA_dead (u : List (Fin 4)) : predDFA.evalFrom (5 : Fin 6) u = 5 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem predDFA_isLive_iff (q : Fin 6) : IsLive predDFA q ↔ q ≠ 5 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0, 1], rfl⟩, ⟨[2], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[1], rfl⟩, ⟨[3], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[3], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change predDFA.evalFrom 5 w ∈ predDFA.accept at hw
    rw [predDFA_dead w] at hw
    exact absurd hw (by decide)

private theorem predDFA_not_reentrant : ¬ IsReentrant predDFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q <;> fin_cases b <;> exact absurd hstep (by decide)

private theorem predDFA_tok_abx : IsMaximalMunchTokenization predDFA [0, 1, 3] [[0], [1, 3]] := by
  refine mk_tok_two (t₁ := [0]) (t₂ := [1, 3]) (by rw [DFA.mem_accepts]; decide)
    (by rw [DFA.mem_accepts]; decide) fun n hgt hle ↦ ?_
  have hn : n = 2 ∨ n = 3 := by simp at hgt hle; omega
  rcases hn with rfl | rfl <;> (rw [DFA.mem_accepts]; decide)

/-- Over `{"a", "abc", "bx", "x"}`, the discarded restart-on-failure predecessor certifies
`("abx", 2)`, which is false on the witnessed input `"abx"` (tokenizing as `"a" | "bx"`). -/
theorem predDFA_predecessor_refuted :
    PredecessorCertifies predDFA [0, 1, 3] 2 ∧
    ¬ IsCertifiedSplitWindow predDFA [0, 1, 3] 2 := by
  have h1 : restartCloudStep predDFA (initCloud predDFA) 0 0 = {(1, Origin.offset 0)} := by
    ext ⟨q, ω⟩
    simp only [restartCloudStep, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, _, hp, hst, heq⟩ | ⟨_, _, _, _, _, _, heq⟩)
      · rw [predDFA_isLive_iff] at hp hst
        fin_cases p
        · rw [directOrigin_eq_offset_of_not_isReentrant predDFA_not_reentrant] at heq; swap; · rfl
          simpa [predDFA] using heq
        · exact absurd hst (by decide)
        · exact absurd hst (by decide)
        · exact absurd hst (by decide)
        · exact absurd hst (by decide)
        · exact absurd hp (by decide)
      · simpa [predDFA] using heq
    · rintro ⟨rfl, rfl⟩
      left
      refine ⟨0, Origin.before, mem_initCloud.mpr ⟨(predDFA_isLive_iff 0).mpr (by decide), rfl⟩,
        (predDFA_isLive_iff 0).mpr (by decide), (predDFA_isLive_iff 1).mpr (by decide), ?_⟩
      rw [directOrigin_eq_offset_of_not_isReentrant predDFA_not_reentrant]
      · rfl
      · rfl
  have h2 : restartCloudStep predDFA {(1, Origin.offset 0)} 1 1 = {(2, Origin.offset 0)} := by
    ext ⟨q, ω⟩
    simp only [restartCloudStep, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, _, heq⟩ | ⟨p, ω₀, hmem, _, hnst, _, _⟩)
      · rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        rw [directOrigin_eq_self (Or.inr (by decide))] at heq
        simpa [predDFA] using heq
      · rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact absurd ((predDFA_isLive_iff 2).mpr (by decide)) hnst
    · rintro ⟨rfl, rfl⟩
      left
      refine ⟨1, Origin.offset 0, rfl, (predDFA_isLive_iff 1).mpr (by decide),
        (predDFA_isLive_iff 2).mpr (by decide), ?_⟩
      rw [directOrigin_eq_self (Or.inr (by decide))]
      rfl
  have h3 : restartCloudStep predDFA {(2, Origin.offset 0)} 3 2 = {(4, Origin.offset 2)} := by
    ext ⟨q, ω⟩
    simp only [restartCloudStep, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, hst, _⟩ | ⟨_, _, _, _, _, _, heq⟩)
      · rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        rw [predDFA_isLive_iff] at hst
        exact absurd hst (by decide)
      · simpa [predDFA] using heq
    · rintro ⟨rfl, rfl⟩
      right
      refine ⟨2, Origin.offset 0, rfl, (predDFA_isLive_iff 2).mpr (by decide),
        by rw [predDFA_isLive_iff]; decide, (predDFA_isLive_iff 4).mpr (by decide), rfl⟩
  have hrun : runRestartCloud predDFA [0, 1, 3] = {(4, Origin.offset 2)} := by
    simp only [runRestartCloud, runRestartCloud.go, h1, h2, h3]
  constructor
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [hrun]; exact ⟨(4, Origin.offset 2), Set.mem_singleton _⟩
    · intro p hp; rw [hrun, Set.mem_singleton_iff] at hp; rw [hp]
  · rw [isCertifiedSplitWindow_iff]
    rintro ⟨_, _, hcert⟩
    have hcov := hcert [0, 1, 3] [[0], [1, 3]] 0 predDFA_tok_abx
      (containsAt_iff_exists_append.mpr ⟨[], [], rfl, rfl⟩)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel] at hcov
    rw [coveringTokenStart_cons_of_le [0] [[1, 3]] (by decide),
      coveringTokenStart_cons_of_lt [1, 3] [] (by decide)] at hcov
    simp at hcov

/-- On the same token set `{"a", "abc", "bx", "x"}`, the repaired acceptance-gated model certifies
`("abx", 1)`, which is a witnessed certified split window. -/
theorem predDFA_repaired_witnessed_one :
    ModelCertifies predDFA [0, 1, 3] 1 ∧ IsWitnessedWindow predDFA [0, 1, 3] 1 := by
  have h1 : runCloud predDFA [0] = {(1, Origin.offset 0)} := by
    rw [runCloud_singleton]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, _, hp, hst, heq⟩ | ⟨_, _, heq⟩)
      · rw [predDFA_isLive_iff] at hp hst
        fin_cases p
        · rw [directOrigin_eq_offset_of_not_isReentrant predDFA_not_reentrant] at heq; swap; · rfl
          simpa [predDFA] using heq
        · exact absurd hst (by decide)
        · exact absurd hst (by decide)
        · exact absurd hst (by decide)
        · exact absurd hst (by decide)
        · exact absurd hp (by decide)
      · simpa [predDFA] using heq
    · rintro ⟨rfl, rfl⟩
      left
      refine ⟨0, Origin.before, mem_initCloud.mpr ⟨(predDFA_isLive_iff 0).mpr (by decide), rfl⟩,
        (predDFA_isLive_iff 0).mpr (by decide), (predDFA_isLive_iff 1).mpr (by decide), ?_⟩
      rw [directOrigin_eq_offset_of_not_isReentrant predDFA_not_reentrant]
      · rfl
      · rfl
  have h2 : runCloud predDFA [0, 1] = {(2, Origin.offset 0), (3, Origin.offset 1)} := by
    have hsplit : ([0, 1] : List (Fin 4)) = [0] ++ [1] := rfl
    rw [hsplit, runCloud_append_singleton, h1]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, _, heq⟩ | ⟨_, _, heq⟩)
      · rw [Set.mem_singleton_iff] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        left
        rw [directOrigin_eq_self (Or.inr (by decide))] at heq
        simpa [predDFA] using heq
      · right; simpa [predDFA] using heq
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left
        refine ⟨1, Origin.offset 0, Set.mem_singleton _, (predDFA_isLive_iff 1).mpr (by decide),
          (predDFA_isLive_iff 2).mpr (by decide), ?_⟩
        rw [directOrigin_eq_self (Or.inr (by decide))]
        rfl
      · right
        refine ⟨⟨1, Origin.offset 0, Set.mem_singleton _, (predDFA_isLive_iff 1).mpr (by decide),
          by decide⟩, (predDFA_isLive_iff 3).mpr (by decide), rfl⟩
  have h3 : runCloud predDFA [0, 1, 3] = {(4, Origin.offset 1)} := by
    have hsplit : ([0, 1, 3] : List (Fin 4)) = [0, 1] ++ [3] := rfl
    rw [hsplit, runCloud_append_singleton, h2]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, hst, heq⟩ | ⟨⟨p, ω₀, hmem, _, hacc⟩, _, _⟩)
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h2' | h3'
        · rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
          rw [predDFA_isLive_iff] at hst
          exact absurd hst (by decide)
        · rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
          rw [directOrigin_eq_self (Or.inr (by decide))] at heq
          simpa [predDFA] using heq
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h2' | h3'
        · rcases Prod.mk.inj h2' with ⟨rfl, _⟩; exact absurd hacc (by decide)
        · rcases Prod.mk.inj h3' with ⟨rfl, _⟩; exact absurd hacc (by decide)
    · rintro ⟨rfl, rfl⟩
      left
      refine ⟨3, Origin.offset 1, Set.mem_insert_of_mem _ (Set.mem_singleton _),
        (predDFA_isLive_iff 3).mpr (by decide), (predDFA_isLive_iff 4).mpr (by decide), ?_⟩
      rw [directOrigin_eq_self (Or.inr (by decide))]
      rfl
  have hmc : ModelCertifies predDFA [0, 1, 3] 1 := by
    rw [modelCertifies_iff, h3]
    refine ⟨by decide, by decide, ⟨(4, Origin.offset 1), Set.mem_singleton _⟩, fun p hp ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hp; rw [hp]
  refine ⟨hmc, isWitnessedWindow_iff.mpr ⟨soundness_of_modelCertifies predDFA_nonNullable hmc,
    [0, 1, 3], 0, isCompletelyTokenizable_iff.mpr ⟨[[0], [1, 3]], predDFA_tok_abx⟩,
    containsAt_iff_exists_append.mpr ⟨[], [], rfl, rfl⟩⟩⟩

end PredecessorRefutation

/-! ### 4. Freshness necessity and saturated-state reachability: `{a+, b}` (Section 5) -/

section FreshnessAndSaturation

/-- DFA for `{a+, b}` over `{a=0, b=1}`:
`0 = q₀`, `1 = "a+"` (acc), `2 = "b"` (acc), `3 = dead`. -/
def aPlusBDFA : DFA (Fin 2) (Fin 4) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 1
    | _, _ => 3
  start := 0
  accept := {1, 2}

private instance instDecidableAPlusBDFAAccept : DecidablePred (· ∈ aPlusBDFA.accept) :=
  fun q ↦ by unfold aPlusBDFA; dsimp; infer_instance

private theorem aPlusBDFA_nonNullable : IsNonNullable aPlusBDFA := by
  rw [isNonNullable_iff]; decide

private theorem aPlusBDFA_dead (u : List (Fin 2)) : aPlusBDFA.evalFrom (3 : Fin 4) u = 3 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Live states of `aPlusBDFA` are `{0, 1, 2}` (all non-dead states). -/
theorem aPlusBDFA_isLive_iff (q : Fin 4) : IsLive aPlusBDFA q ↔ q ≠ 3 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[1], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change aPlusBDFA.evalFrom 3 w ∈ aPlusBDFA.accept at hw
    rw [aPlusBDFA_dead w] at hw
    exact absurd hw (by decide)

private theorem aPlusBDFA_not_reentrant : ¬ IsReentrant aPlusBDFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q <;> fin_cases b <;> exact absurd hstep (by decide)

private theorem aPlusBDFA_cloud_a :
    runCloud aPlusBDFA [0] = {(1, Origin.before), (1, Origin.offset 0)} := by
  rw [runCloud_singleton]
  ext ⟨q, ω⟩
  rw [mem_cloudStep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨p, ω₀, hmem, hp, hst, heq⟩ | ⟨_, _, heq⟩)
    · have hω₀ : ω₀ = Origin.before := (mem_initCloud.mp hmem).2
      subst hω₀
      rw [aPlusBDFA_isLive_iff] at hp hst
      fin_cases p
      · right
        rw [directOrigin_eq_offset_of_not_isReentrant aPlusBDFA_not_reentrant] at heq; swap; · rfl
        simpa [aPlusBDFA] using heq
      · left
        rw [directOrigin_eq_self (Or.inr (by decide))] at heq
        simpa [aPlusBDFA] using heq
      · exact absurd hst (by decide)
      · exact absurd hp (by decide)
    · right; simpa [aPlusBDFA] using heq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left
      refine ⟨1, Origin.before,
        mem_initCloud.mpr ⟨(aPlusBDFA_isLive_iff 1).mpr (by decide), rfl⟩,
        (aPlusBDFA_isLive_iff 1).mpr (by decide), (aPlusBDFA_isLive_iff 1).mpr (by decide), ?_⟩
      rw [directOrigin_eq_self (Or.inr (by decide))]
      rfl
    · right
      refine ⟨⟨1, Origin.before,
        mem_initCloud.mpr ⟨(aPlusBDFA_isLive_iff 1).mpr (by decide), rfl⟩,
        (aPlusBDFA_isLive_iff 1).mpr (by decide), by decide⟩,
        (aPlusBDFA_isLive_iff 1).mpr (by decide), rfl⟩

/-- Freshness is necessary in Lemma 2 (Section 5): over `{a+, b}`, stepping `C_a` on `a` with
non-fresh offset `0` vs. fresh offset `1` yields distinct quotient keys. -/
theorem aPlusBDFA_freshness_necessary :
    cloudKey aPlusBDFA (cloudStep aPlusBDFA (runCloud aPlusBDFA [0]) 0 0) ≠
      cloudKey aPlusBDFA (cloudStep aPlusBDFA (runCloud aPlusBDFA [0]) 0 1) := by
  intro heq
  let hq1 : LiveState aPlusBDFA := ⟨1, (aPlusBDFA_isLive_iff 1).mpr (by decide)⟩
  have h1 : (cloudKey aPlusBDFA (cloudStep aPlusBDFA (runCloud aPlusBDFA [0]) 0 0)).inWindow hq1 =
      1 := by
    rw [cloudKey_inWindow_eq_one_iff]
    refine ⟨⟨0, ?_⟩, fun o₁ o₂ ho₁ ho₂ ↦ ?_⟩
    · rw [aPlusBDFA_cloud_a]
      exact mem_cloudStep_of_seed (Set.mem_insert _ _) hq1.2 (by decide) hq1.2
    · have hmust : ∀ o, (1, Origin.offset o) ∈ cloudStep aPlusBDFA (runCloud aPlusBDFA [0]) 0 0 →
          o = 0 := by
        intro o ho
        rw [aPlusBDFA_cloud_a, mem_cloudStep_iff] at ho
        rcases ho with ⟨p, ω₀, hmem, _, _, heqp⟩ | ⟨_, _, heqp⟩
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h' | h'
          · rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
            rw [directOrigin_eq_self (Or.inr (by decide))] at heqp
            simp at heqp
          · rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
            rw [directOrigin_eq_self (Or.inr (by decide))] at heqp
            exact Origin.offset.inj (Prod.mk.inj heqp).2
        · exact Origin.offset.inj (Prod.mk.inj heqp).2
      rw [hmust o₁ ho₁, hmust o₂ ho₂]
  have h2 : (cloudKey aPlusBDFA (cloudStep aPlusBDFA (runCloud aPlusBDFA [0]) 0 1)).inWindow hq1 =
      2 := by
    rw [cloudKey_inWindow_eq_two_iff]
    refine ⟨0, 1, ?_, ?_, by decide⟩
    · rw [aPlusBDFA_cloud_a]
      have hdir := mem_cloudStep_of_direct (M := aPlusBDFA)
        (C := {(1, Origin.before), (1, Origin.offset 0)}) (b := 0) (j := 1)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hq1.2 hq1.2
      rw [directOrigin_eq_self (Or.inr (by decide))] at hdir
      exact hdir
    · rw [aPlusBDFA_cloud_a]
      exact mem_cloudStep_of_seed (Set.mem_insert _ _) hq1.2 (by decide) hq1.2
  have hinw := congrArg (fun k : CloudKey aPlusBDFA ↦ k.inWindow hq1) heq
  rw [h1, h2] at hinw
  exact absurd hinw (by decide)

/-- A state holding two saturated origins can still contribute to unanimity later (Section 5):
over `{a+, b}`, after `"aa"` state `1` has saturated count `2`, yet `"aab"` is certified at origin
`2` and witnessed. -/
theorem aPlusBDFA_saturated_still_certifies :
    (cloudKey aPlusBDFA (runCloud aPlusBDFA [0, 0])).inWindow
        ⟨1, (aPlusBDFA_isLive_iff 1).mpr (by decide)⟩ = 2 ∧
    ModelCertifies aPlusBDFA [0, 0, 1] 2 ∧
    IsWitnessedWindow aPlusBDFA [0, 0, 1] 2 := by
  let hq1 : LiveState aPlusBDFA := ⟨1, (aPlusBDFA_isLive_iff 1).mpr (by decide)⟩
  have haa : runCloud aPlusBDFA [0, 0] =
      {(1, Origin.before), (1, Origin.offset 0), (1, Origin.offset 1)} := by
    have hsplit : ([0, 0] : List (Fin 2)) = [0] ++ [0] := rfl
    rw [hsplit, runCloud_append_singleton, aPlusBDFA_cloud_a]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, _, heq⟩ | ⟨_, _, heq⟩)
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h' | h'
        · rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          left
          rw [directOrigin_eq_self (Or.inr (by decide))] at heq
          simpa [aPlusBDFA] using heq
        · rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          right; left
          rw [directOrigin_eq_self (Or.inr (by decide))] at heq
          simpa [aPlusBDFA] using heq
      · right; right; simpa [aPlusBDFA] using heq
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left
        refine ⟨1, Origin.before, Set.mem_insert _ _, hq1.2, hq1.2, ?_⟩
        rw [directOrigin_eq_self (Or.inr (by decide))]
        rfl
      · left
        refine ⟨1, Origin.offset 0, Set.mem_insert_of_mem _ (Set.mem_singleton _), hq1.2, hq1.2, ?_⟩
        rw [directOrigin_eq_self (Or.inr (by decide))]
        rfl
      · right
        exact ⟨⟨1, Origin.before, Set.mem_insert _ _, hq1.2, by decide⟩, hq1.2, rfl⟩
  have hsat : (cloudKey aPlusBDFA (runCloud aPlusBDFA [0, 0])).inWindow hq1 = 2 := by
    rw [cloudKey_inWindow_eq_two_iff, haa]
    exact ⟨0, 1, by simp [hq1], by simp [hq1], by decide⟩
  have haab : runCloud aPlusBDFA [0, 0, 1] = {(2, Origin.offset 2)} := by
    have hsplit : ([0, 0, 1] : List (Fin 2)) = [0, 0] ++ [1] := rfl
    rw [hsplit, runCloud_append_singleton, haa]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, hst, _⟩ | ⟨_, _, heq⟩)
      · rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h' | h' | h'
        · rcases Prod.mk.inj h' with ⟨rfl, _⟩
          rw [aPlusBDFA_isLive_iff] at hst; exact absurd hst (by decide)
        · rcases Prod.mk.inj h' with ⟨rfl, _⟩
          rw [aPlusBDFA_isLive_iff] at hst; exact absurd hst (by decide)
        · rcases Prod.mk.inj h' with ⟨rfl, _⟩
          rw [aPlusBDFA_isLive_iff] at hst; exact absurd hst (by decide)
      · simpa [aPlusBDFA] using heq
    · rintro ⟨rfl, rfl⟩
      right
      exact ⟨⟨1, Origin.before, Set.mem_insert _ _, hq1.2, by decide⟩,
        (aPlusBDFA_isLive_iff 2).mpr (by decide), rfl⟩
  have hmc : ModelCertifies aPlusBDFA [0, 0, 1] 2 := by
    rw [modelCertifies_iff, haab]
    refine ⟨by decide, by decide, ⟨(2, Origin.offset 2), Set.mem_singleton _⟩, fun p hp ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hp; rw [hp]
  have htok_aab : IsMaximalMunchTokenization aPlusBDFA [0, 0, 1] [[0, 0], [1]] := by
    refine mk_tok_two (t₁ := [0, 0]) (t₂ := [1]) (by rw [DFA.mem_accepts]; decide)
      (by rw [DFA.mem_accepts]; decide) fun n hgt hle ↦ ?_
    have hn : n = 3 := by simp at hgt hle; omega
    subst hn
    rw [DFA.mem_accepts]; decide
  exact ⟨hsat, hmc, isWitnessedWindow_iff.mpr
    ⟨soundness_of_modelCertifies aPlusBDFA_nonNullable hmc,
      [0, 0, 1], 0, isCompletelyTokenizable_iff.mpr ⟨[[0, 0], [1]], htok_aab⟩,
      containsAt_iff_exists_append.mpr ⟨[], [], rfl, rfl⟩⟩⟩

end FreshnessAndSaturation

end Papers.arxiv_2608_09761

end
