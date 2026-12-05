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

public import Papers.arxiv_2608_09761.Decision
public import Papers.arxiv_2608_09761.Specialization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Strictness Witnesses, Negative Row `a+`, Reset-Word Separations, and Byte-Level Rescue

This module formalizes the analytical witnesses and counterexamples from Sections 7, 9, and 10 of
Nicklas Nidhögg, *Certified Split Windows for Parallel Lexing: Recovering Boundaries Where No Byte
Certifies* (`arXiv:2608.09761`), together with a 256-byte rescue witness jointly inhabiting the
main theorems.

## Main results

- **Strictness Witness 1 at length 2 (`{"a", "ab", "b"}`, Section 7)**:
  `strictTwoDFA_witness_one`.
- **Strictness Witness 2 at length 3 (`{"ab", "abc", "c"}`, Section 7)**:
  `strictThreeDFA_witness_two`.
- **Occurrence-hypothesis necessity in Corollary 1 & rename exclusion (`{"a"}`, Sections 5 & 7)**:
  `singleADFA_vacuous_refusal` and `singleADFA_rename_excludes_before`.
- **Negative row `a+` (Section 9, Table 1)**: `aPlusDFA_bfs_exhausted_three_keys` — BFS exhausts
  the quotient with `window = none` and exactly `3` retained keys (`C_0`, `C_a`, `C_{aa}`).
- **Reset-word non-equivalence (`{"a", "b"}` and `b*a`, Section 10)**:
  `abSingleDFA_certified_empty_action` and `bStarADFA_rank_one_not_certified`.
- **256-byte no-byte-certifies rescue witness**: `byteRescueDFA_no_single_byte_rescued_at_two`.
-/

public section

namespace Papers.arxiv_2608_09761

private theorem mk_tok_two {α σ : Type*} {M : DFA α σ} {t₁ t₂ : List α}
    (hacc₁ : t₁ ∈ M.accepts) (hacc₂ : t₂ ∈ M.accepts)
    (hno : ∀ n : ℕ, t₁.length < n → n ≤ (t₁ ++ t₂).length → (t₁ ++ t₂).take n ∉ M.accepts) :
    IsMaximalMunchTokenization M (t₁ ++ t₂) [t₁, t₂] :=
  IsMaximalMunchTokenization.cons (isLongestAcceptingPrefix_of_take_not_mem hacc₁ hno)
    (isMaximalMunchTokenization_singleton hacc₂)

/-! ### 5. Strictness Witness 1 at length 2: `{"a", "ab", "b"}` (Section 7) -/

section StrictnessWitnessOne

/-- DFA for `{"a", "ab", "b"}` over `{a=0, b=1}`:
`0 = q₀`, `1 = "a"` (acc), `2 = "ab" | "b"` (acc), `3 = dead`. -/
def strictTwoDFA : DFA (Fin 2) (Fin 4) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 1 => 2
    | _, _ => 3
  start := 0
  accept := {1, 2}

private instance instDecidableStrictTwoDFAAccept : DecidablePred (· ∈ strictTwoDFA.accept) :=
  fun q ↦ by unfold strictTwoDFA; dsimp; infer_instance

private theorem strictTwoDFA_nonNullable : IsNonNullable strictTwoDFA := by
  rw [isNonNullable_iff]; decide

private theorem strictTwoDFA_dead (u : List (Fin 2)) : strictTwoDFA.evalFrom (3 : Fin 4) u = 3 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem strictTwoDFA_isLive_iff (q : Fin 4) : IsLive strictTwoDFA q ↔ q ≠ 3 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[1], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change strictTwoDFA.evalFrom 3 w ∈ strictTwoDFA.accept at hw
    rw [strictTwoDFA_dead w] at hw
    exact absurd hw (by decide)

private theorem strictTwoDFA_not_reentrant : ¬ IsReentrant strictTwoDFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q <;> fin_cases b <;> exact absurd hstep (by decide)

private theorem strictTwoDFA_accepts_iff (w : List (Fin 2)) :
    w ∈ strictTwoDFA.accepts ↔ w = [0] ∨ w = [0, 1] ∨ w = [1] := by
  constructor
  · intro hw
    rw [DFA.mem_accepts] at hw
    match w with
    | [] => exact absurd hw (by decide)
    | [a] => fin_cases a <;> first | (left; rfl) | (right; right; rfl)
    | [a, b] =>
      fin_cases a <;> fin_cases b <;>
        first | (right; left; rfl) | exact absurd hw (by decide)
    | a :: b :: c :: rest =>
      have h3 : strictTwoDFA.eval (a :: b :: c :: rest) = 3 := by
        change strictTwoDFA.evalFrom
          (strictTwoDFA.step (strictTwoDFA.step (strictTwoDFA.step 0 a) b) c) rest = 3
        have hs : strictTwoDFA.step (strictTwoDFA.step (strictTwoDFA.step 0 a) b) c = 3 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
        rw [hs]
        exact strictTwoDFA_dead rest
      rw [h3] at hw
      exact absurd hw (by decide)
  · rintro (rfl | rfl | rfl) <;> rw [DFA.mem_accepts] <;> decide

/-- **Section 7, Witness 1**: over `{"a", "ab", "b"}`, `("ab", 0)` is a witnessed certified split
window of length `2`, yet the cloud model refuses `("ab", o)` for every origin `o`. -/
theorem strictTwoDFA_witness_one :
    IsWitnessedWindow strictTwoDFA [0, 1] 0 ∧
    ∀ o : ℕ, ¬ ModelCertifies strictTwoDFA [0, 1] o := by
  have ha_sp : IsSplitPoint strictTwoDFA 0 := by
    rw [isSplitPoint_iff, isUseful_iff]
    refine ⟨(strictTwoDFA_isLive_iff 1).mpr (by decide), ?_, strictTwoDFA_not_reentrant⟩
    intro q hq hne hst
    rw [strictTwoDFA_isLive_iff] at hq hst
    fin_cases q
    · exact hne rfl
    · exact hst rfl
    · exact hst rfl
    · exact hq rfl
  have ha_cert : IsCertifiedSplitWindow strictTwoDFA [0] 0 :=
    soundness_of_modelCertifies strictTwoDFA_nonNullable
      ((specialization_length_one ((strictTwoDFA_isLive_iff 0).mpr (by decide)) 0).mpr ha_sp)
  have hcert_ab : IsCertifiedSplitWindow strictTwoDFA [0, 1] 0 := by
    rw [isCertifiedSplitWindow_iff]
    refine ⟨by decide, by decide, fun x ts t htok hocc ↦ ?_⟩
    have hocc_a : ContainsAt x [0] t := by
      rcases containsAt_iff_exists_append.mp hocc with ⟨pre, suf, rfl, rfl⟩
      exact containsAt_iff_exists_append.mpr ⟨pre, 1 :: suf, by simp [List.append_assoc], rfl⟩
    have hstart_t : coveringTokenStart ts t = t := by
      have h := (isCertifiedSplitWindow_iff.mp ha_cert).2.2 x ts t htok hocc_a
      simpa using h
    obtain ⟨ts₁, ts₂, hts_eq, hlen₁, htok₂⟩ :=
      exists_suffix_tokenization_of_coveringTokenStart htok (i := t)
        (by have := hocc.length_le; simp at this; omega)
    rw [hstart_t] at hlen₁ htok₂
    rcases containsAt_iff_exists_append.mp hocc with ⟨pre, suf, rfl, rfl⟩
    have hdrop : (pre ++ [0, 1] ++ suf).drop pre.length = 0 :: 1 :: suf := by
      rw [List.append_assoc, List.drop_left]
      rfl
    rw [hdrop] at htok₂
    have hdecomp : ∀ {y : List (Fin 2)}, IsMaximalMunchTokenization strictTwoDFA y ts₂ →
        y = 0 :: 1 :: suf →
        ∃ tok rem ts', 0 :: 1 :: suf = tok ++ rem ∧ ts₂ = tok :: ts' ∧
          IsLongestAcceptingPrefix strictTwoDFA (tok ++ rem) tok := by
      intro y hy heq
      cases hy with
      | nil => simp at heq
      | @cons tok rem ts' hmax _ => exact ⟨tok, rem, ts', heq.symm, rfl, hmax⟩
    obtain ⟨tok, rem, ts', heq, rfl, hmax⟩ := hdecomp htok₂ rfl
    have hmax' := isLongestAcceptingPrefix_iff.mp hmax
    have htok_ab : tok = [0, 1] := by
      rcases (strictTwoDFA_accepts_iff tok).mp hmax'.2.1 with rfl | rfl | rfl
      · have hpref : ([0, 1] : List (Fin 2)) <+: [0] ++ rem := by rw [← heq]; exact ⟨suf, rfl⟩
        have hle := hmax'.2.2 [0, 1] hpref ((strictTwoDFA_accepts_iff _).mpr (by simp))
        simp at hle
      · rfl
      · simp at heq
    subst htok_ab
    rw [hts_eq]
    have hidx : pre.length + ([0, 1] : List (Fin 2)).length - 1 = pre.length + 1 := by simp
    rw [hidx, coveringTokenStart_append ts₁ ([0, 1] :: ts') (pre.length + 1) (by omega), hlen₁]
    simp only [Nat.add_sub_cancel_left]
    rw [coveringTokenStart_cons_of_lt [0, 1] ts' (by decide)]
  constructor
  · exact isWitnessedWindow_iff.mpr ⟨hcert_ab, [0, 1], 0,
      isCompletelyTokenizable_iff.mpr
        ⟨[[0, 1]], isMaximalMunchTokenization_singleton (by rw [DFA.mem_accepts]; decide)⟩,
      containsAt_iff_exists_append.mpr ⟨[], [], rfl, rfl⟩⟩
  · intro o hmc
    rw [modelCertifies_iff] at hmc
    have h1_mem : (1, Origin.offset 0) ∈ runCloud strictTwoDFA [0] := by
      rw [runCloud_singleton]
      have hdir := mem_cloudStep_of_direct (M := strictTwoDFA) (C := initCloud strictTwoDFA)
        (b := 0) (j := 0)
        (mem_initCloud.mpr ⟨(strictTwoDFA_isLive_iff 0).mpr (by decide), rfl⟩)
        ((strictTwoDFA_isLive_iff 0).mpr (by decide))
        ((strictTwoDFA_isLive_iff 1).mpr (by decide))
      rw [directOrigin_eq_offset_of_not_isReentrant strictTwoDFA_not_reentrant] at hdir; swap; · rfl
      exact hdir
    have hsplit : ([0, 1] : List (Fin 2)) = [0] ++ [1] := rfl
    have hmem0 : (2, Origin.offset 0) ∈ runCloud strictTwoDFA [0, 1] := by
      rw [hsplit, runCloud_append_singleton]
      have hdir := mem_cloudStep_of_direct (b := 1) (j := 1) h1_mem
        ((strictTwoDFA_isLive_iff 1).mpr (by decide))
        ((strictTwoDFA_isLive_iff 2).mpr (by decide))
      rw [directOrigin_eq_self (Or.inr (by decide))] at hdir
      exact hdir
    have hmem1 : (2, Origin.offset 1) ∈ runCloud strictTwoDFA [0, 1] := by
      rw [hsplit, runCloud_append_singleton]
      exact mem_cloudStep_of_seed (b := 1) (j := 1) h1_mem
        ((strictTwoDFA_isLive_iff 1).mpr (by decide)) (by decide)
        ((strictTwoDFA_isLive_iff 2).mpr (by decide))
    have e0 := hmc.2.2.2 _ hmem0
    have e1 := hmc.2.2.2 _ hmem1
    have hcontra := e0.trans e1.symm
    simp at hcontra

end StrictnessWitnessOne

/-! ### 6. Strictness Witness 2 at length 3: `{"ab", "abc", "c"}` (Section 7) -/

section StrictnessWitnessTwo

/-- DFA for `{"ab", "abc", "c"}` over `{a=0, b=1, c=2}`:
`0 = q₀`, `1 = "a"`, `2 = "ab"` (acc), `3 = "abc" | "c"` (acc), `4 = dead`. -/
def strictThreeDFA : DFA (Fin 3) (Fin 5) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | 0, 2 => 3
    | 1, 1 => 2
    | 2, 2 => 3
    | _, _ => 4
  start := 0
  accept := {2, 3}

private instance instDecidableStrictThreeDFAAccept : DecidablePred (· ∈ strictThreeDFA.accept) :=
  fun q ↦ by unfold strictThreeDFA; dsimp; infer_instance

private theorem strictThreeDFA_nonNullable : IsNonNullable strictThreeDFA := by
  rw [isNonNullable_iff]; decide

private theorem strictThreeDFA_dead (u : List (Fin 3)) :
    strictThreeDFA.evalFrom (4 : Fin 5) u = 4 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem strictThreeDFA_isLive_iff (q : Fin 5) : IsLive strictThreeDFA q ↔ q ≠ 4 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[2], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[1], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0, 1], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[2], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change strictThreeDFA.evalFrom 4 w ∈ strictThreeDFA.accept at hw
    rw [strictThreeDFA_dead w] at hw
    exact absurd hw (by decide)

private theorem strictThreeDFA_not_reentrant : ¬ IsReentrant strictThreeDFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q <;> fin_cases b <;> exact absurd hstep (by decide)

private theorem strictThreeDFA_accepts_iff (w : List (Fin 3)) :
    w ∈ strictThreeDFA.accepts ↔ w = [0, 1] ∨ w = [0, 1, 2] ∨ w = [2] := by
  constructor
  · intro hw
    rw [DFA.mem_accepts] at hw
    match w with
    | [] => exact absurd hw (by decide)
    | [a] => fin_cases a <;> first | (right; right; rfl) | exact absurd hw (by decide)
    | [a, b] =>
      fin_cases a <;> fin_cases b <;>
        first | (left; rfl) | exact absurd hw (by decide)
    | [a, b, c] =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | (right; left; rfl) | exact absurd hw (by decide)
    | a :: b :: c :: d :: rest =>
      have h4 : strictThreeDFA.eval (a :: b :: c :: d :: rest) = 4 := by
        change strictThreeDFA.evalFrom
          (strictThreeDFA.step
            (strictThreeDFA.step (strictThreeDFA.step (strictThreeDFA.step 0 a) b) c) d) rest = 4
        have hs : strictThreeDFA.step
            (strictThreeDFA.step (strictThreeDFA.step (strictThreeDFA.step 0 a) b) c) d = 4 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl
        rw [hs]
        exact strictThreeDFA_dead rest
      rw [h4] at hw
      exact absurd hw (by decide)
  · rintro (rfl | rfl | rfl) <;> rw [DFA.mem_accepts] <;> decide

/-- **Section 7, Witness 2**: over `{"ab", "abc", "c"}`, `("abc", 0)` is a witnessed certified
split window of length `3`, yet the cloud model refuses `("abc", o)` for every origin `o`. -/
theorem strictThreeDFA_witness_two :
    IsWitnessedWindow strictThreeDFA [0, 1, 2] 0 ∧
    ∀ o : ℕ, ¬ ModelCertifies strictThreeDFA [0, 1, 2] o := by
  have ha_sp : IsSplitPoint strictThreeDFA 0 := by
    rw [isSplitPoint_iff, isUseful_iff]
    refine ⟨(strictThreeDFA_isLive_iff 1).mpr (by decide), ?_, strictThreeDFA_not_reentrant⟩
    intro q hq hne hst
    rw [strictThreeDFA_isLive_iff] at hq hst
    fin_cases q
    · exact hne rfl
    · exact hst rfl
    · exact hst rfl
    · exact hst rfl
    · exact hq rfl
  have ha_cert : IsCertifiedSplitWindow strictThreeDFA [0] 0 :=
    soundness_of_modelCertifies strictThreeDFA_nonNullable
      ((specialization_length_one ((strictThreeDFA_isLive_iff 0).mpr (by decide)) 0).mpr ha_sp)
  have hcert_abc : IsCertifiedSplitWindow strictThreeDFA [0, 1, 2] 0 := by
    rw [isCertifiedSplitWindow_iff]
    refine ⟨by decide, by decide, fun x ts t htok hocc ↦ ?_⟩
    have hocc_a : ContainsAt x [0] t := by
      rcases containsAt_iff_exists_append.mp hocc with ⟨pre, suf, rfl, rfl⟩
      exact containsAt_iff_exists_append.mpr ⟨pre, 1 :: 2 :: suf, by simp [List.append_assoc], rfl⟩
    have hstart_t : coveringTokenStart ts t = t := by
      have h := (isCertifiedSplitWindow_iff.mp ha_cert).2.2 x ts t htok hocc_a
      simpa using h
    obtain ⟨ts₁, ts₂, hts_eq, hlen₁, htok₂⟩ :=
      exists_suffix_tokenization_of_coveringTokenStart htok (i := t)
        (by have := hocc.length_le; simp at this; omega)
    rw [hstart_t] at hlen₁ htok₂
    rcases containsAt_iff_exists_append.mp hocc with ⟨pre, suf, rfl, rfl⟩
    have hdrop : (pre ++ [0, 1, 2] ++ suf).drop pre.length = 0 :: 1 :: 2 :: suf := by
      rw [List.append_assoc, List.drop_left]
      rfl
    rw [hdrop] at htok₂
    have hdecomp : ∀ {y : List (Fin 3)}, IsMaximalMunchTokenization strictThreeDFA y ts₂ →
        y = 0 :: 1 :: 2 :: suf →
        ∃ tok rem ts', 0 :: 1 :: 2 :: suf = tok ++ rem ∧ ts₂ = tok :: ts' ∧
          IsLongestAcceptingPrefix strictThreeDFA (tok ++ rem) tok := by
      intro y hy heq
      cases hy with
      | nil => simp at heq
      | @cons tok rem ts' hmax _ => exact ⟨tok, rem, ts', heq.symm, rfl, hmax⟩
    obtain ⟨tok, rem, ts', heq, rfl, hmax⟩ := hdecomp htok₂ rfl
    have hmax' := isLongestAcceptingPrefix_iff.mp hmax
    have htok_abc : tok = [0, 1, 2] := by
      rcases (strictThreeDFA_accepts_iff tok).mp hmax'.2.1 with rfl | rfl | rfl
      · have hpref : ([0, 1, 2] : List (Fin 3)) <+: [0, 1] ++ rem := by rw [← heq]; exact ⟨suf, rfl⟩
        have hle := hmax'.2.2 [0, 1, 2] hpref ((strictThreeDFA_accepts_iff _).mpr (by simp))
        simp at hle
      · rfl
      · simp at heq
    subst htok_abc
    rw [hts_eq]
    have hidx : pre.length + ([0, 1, 2] : List (Fin 3)).length - 1 = pre.length + 2 := by simp
    rw [hidx, coveringTokenStart_append ts₁ ([0, 1, 2] :: ts') (pre.length + 2) (by omega), hlen₁]
    simp only [Nat.add_sub_cancel_left]
    rw [coveringTokenStart_cons_of_lt [0, 1, 2] ts' (by decide)]
  constructor
  · exact isWitnessedWindow_iff.mpr ⟨hcert_abc, [0, 1, 2], 0,
      isCompletelyTokenizable_iff.mpr
        ⟨[[0, 1, 2]], isMaximalMunchTokenization_singleton (by rw [DFA.mem_accepts]; decide)⟩,
      containsAt_iff_exists_append.mpr ⟨[], [], rfl, rfl⟩⟩
  · intro o hmc
    rw [modelCertifies_iff] at hmc
    have h1_mem : (1, Origin.offset 0) ∈ runCloud strictThreeDFA [0] := by
      rw [runCloud_singleton]
      have hdir := mem_cloudStep_of_direct (M := strictThreeDFA) (C := initCloud strictThreeDFA)
        (b := 0) (j := 0)
        (mem_initCloud.mpr ⟨(strictThreeDFA_isLive_iff 0).mpr (by decide), rfl⟩)
        ((strictThreeDFA_isLive_iff 0).mpr (by decide))
        ((strictThreeDFA_isLive_iff 1).mpr (by decide))
      rw [directOrigin_eq_offset_of_not_isReentrant strictThreeDFA_not_reentrant] at hdir
      swap; · rfl
      exact hdir
    have h2_mem : (2, Origin.offset 0) ∈ runCloud strictThreeDFA [0, 1] := by
      have hsplit : ([0, 1] : List (Fin 3)) = [0] ++ [1] := rfl
      rw [hsplit, runCloud_append_singleton]
      have hdir := mem_cloudStep_of_direct (b := 1) (j := 1) h1_mem
        ((strictThreeDFA_isLive_iff 1).mpr (by decide))
        ((strictThreeDFA_isLive_iff 2).mpr (by decide))
      rw [directOrigin_eq_self (Or.inr (by decide))] at hdir
      exact hdir
    have hsplit3 : ([0, 1, 2] : List (Fin 3)) = [0, 1] ++ [2] := rfl
    have hmem0 : (3, Origin.offset 0) ∈ runCloud strictThreeDFA [0, 1, 2] := by
      rw [hsplit3, runCloud_append_singleton]
      have hdir := mem_cloudStep_of_direct (b := 2) (j := 2) h2_mem
        ((strictThreeDFA_isLive_iff 2).mpr (by decide))
        ((strictThreeDFA_isLive_iff 3).mpr (by decide))
      rw [directOrigin_eq_self (Or.inr (by decide))] at hdir
      exact hdir
    have hmem2 : (3, Origin.offset 2) ∈ runCloud strictThreeDFA [0, 1, 2] := by
      rw [hsplit3, runCloud_append_singleton]
      exact mem_cloudStep_of_seed (b := 2) (j := 2) h2_mem
        ((strictThreeDFA_isLive_iff 2).mpr (by decide)) (by decide)
        ((strictThreeDFA_isLive_iff 3).mpr (by decide))
    have e0 := hmc.2.2.2 _ hmem0
    have e2 := hmc.2.2.2 _ hmem2
    have hcontra := e0.trans e2.symm
    simp at hcontra

end StrictnessWitnessTwo

/-! ### 7. Occurrence necessity in Corollary 1 & rename exclusion: `{"a"}` (Sections 5 & 7) -/

section SingleAExamples

/-- DFA for `{"a"}` over `{a=0, b=1}`: `0 = q₀`, `1 = "a"` (acc), `2 = dead`. -/
def singleADFA : DFA (Fin 2) (Fin 3) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | _, _ => 2
  start := 0
  accept := {1}

private instance instDecidableSingleADFAAccept : DecidablePred (· ∈ singleADFA.accept) :=
  fun q ↦ by unfold singleADFA; dsimp; infer_instance

private theorem singleADFA_dead (u : List (Fin 2)) : singleADFA.evalFrom (2 : Fin 3) u = 2 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem singleADFA_isLive_iff (q : Fin 3) : IsLive singleADFA q ↔ q ≠ 2 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change singleADFA.evalFrom 2 w ∈ singleADFA.accept at hw
    rw [singleADFA_dead w] at hw
    exact absurd hw (by decide)

private theorem singleADFA_not_reentrant : ¬ IsReentrant singleADFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q <;> fin_cases b <;> exact absurd hstep (by decide)

/-- Necessity of the occurrence hypothesis in Corollary 1 (Section 7): over `{"a"}` on alphabet
`{a, b}`, the absent byte `b` is vacuously a certified split window at origin `0`, yet the model
refuses `([b], 0)` because its cloud is empty. -/
theorem singleADFA_vacuous_refusal :
    IsCertifiedSplitWindow singleADFA [1] 0 ∧ ¬ ModelCertifies singleADFA [1] 0 := by
  have hacc : ∀ w : List (Fin 2), w ∈ singleADFA.accepts → w = [0] := by
    intro w hw
    rw [DFA.mem_accepts] at hw
    match w with
    | [] => exact absurd hw (by decide)
    | [a] =>
      fin_cases a
      · rfl
      · exact absurd hw (by decide)
    | a :: b :: rest =>
      have h2 : singleADFA.eval (a :: b :: rest) = 2 := by
        change singleADFA.evalFrom (singleADFA.step (singleADFA.step 0 a) b) rest = 2
        have hs : singleADFA.step (singleADFA.step 0 a) b = 2 := by
          fin_cases a <;> fin_cases b <;> rfl
        rw [hs]; exact singleADFA_dead rest
      rw [h2] at hw
      exact absurd hw (by decide)
  constructor
  · rw [isCertifiedSplitWindow_iff]
    refine ⟨by decide, by decide, fun x ts t htok hocc ↦ ?_⟩
    exfalso
    have hno1 : ∀ y : List (Fin 2), ∀ ts' : List (List (Fin 2)),
        IsMaximalMunchTokenization singleADFA y ts' → (1 : Fin 2) ∉ y := by
      intro y ts' h
      induction h with
      | nil => simp
      | @cons tok rem _ hmax _ ih =>
        have htok0 := hacc tok (isLongestAcceptingPrefix_iff.mp hmax).2.1
        subst htok0
        simp [ih]
    have hmem1 : (1 : Fin 2) ∈ x := by
      rcases containsAt_iff_exists_append.mp hocc with ⟨pre, suf, rfl, _⟩
      simp
    exact hno1 x ts htok hmem1
  · rw [modelCertifies_iff]
    rintro ⟨_, _, ⟨p, hp⟩, _⟩
    rw [runCloud_singleton, mem_cloudStep_iff] at hp
    rcases hp with ⟨q, ω, _, hq, hst, _⟩ | ⟨_, hst, _⟩
    · rw [singleADFA_isLive_iff] at hq hst
      fin_cases q <;> exact absurd hst (by decide)
    · rw [singleADFA_isLive_iff] at hst
      exact absurd hst (by decide)

/-- Rename-exclusion example (Section 5): over `{"a"}`, stepping `C_0` on `a` renames `q_0`'s
`before` origin to `0`, leaving the new `before`-support empty. -/
theorem singleADFA_rename_excludes_before (q : LiveState singleADFA) :
    (cloudKey singleADFA (runCloud singleADFA [0])).before q = false := by
  rw [cloudKey_before_eq_false_iff, runCloud_singleton, mem_cloudStep_iff]
  rintro (⟨p, ω₀, _, hp, hst, heq⟩ | ⟨_, _, heq⟩)
  · rw [singleADFA_isLive_iff] at hp hst
    fin_cases p
    · rw [directOrigin_eq_offset_of_not_isReentrant singleADFA_not_reentrant] at heq; swap; · rfl
      simp at heq
    · exact absurd hst (by decide)
    · exact absurd hp (by decide)
  · simp at heq

end SingleAExamples

/-! ### 8. Negative row `a+` with exactly 3 retained keys (Section 9, Table 1) -/

section APlusNegativeRow

/-- DFA for `a+` over `{a=0, b=1}`: `0 = q₀`, `1 = "a+"` (acc), `2 = dead`. -/
@[expose]
def aPlusDFA : DFA (Fin 2) (Fin 3) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | 1, 0 => 1
    | _, _ => 2
  start := 0
  accept := {1}

/-- Acceptance decidability for `aPlusDFA`. -/
instance instDecidableAPlusAccept : DecidablePred (· ∈ aPlusDFA.accept) :=
  fun q ↦ by unfold aPlusDFA; dsimp; infer_instance

private theorem aPlusDFA_dead (u : List (Fin 2)) : aPlusDFA.evalFrom (2 : Fin 3) u = 2 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Live states of `aPlusDFA` are `{0, 1}`. -/
theorem aPlusDFA_isLive_iff (q : Fin 3) : IsLive aPlusDFA q ↔ q ≠ 2 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change aPlusDFA.evalFrom 2 w ∈ aPlusDFA.accept at hw
    rw [aPlusDFA_dead w] at hw
    exact absurd hw (by decide)

/-- The `a+` DFA is non-re-entrant. -/
theorem aPlusDFA_not_reentrant : ¬ IsReentrant aPlusDFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q <;> fin_cases b <;> exact absurd hstep (by decide)

/-- Decidable liveness predicate for `aPlusDFA`. -/
instance instDecidablePredAPlusLive : DecidablePred (IsLive aPlusDFA) :=
  fun q ↦ decidable_of_iff (q ≠ 2) (aPlusDFA_isLive_iff q).symm

/-- Decidable re-entrancy for `aPlusDFA`. -/
instance instDecidableAPlusReentrant : Decidable (IsReentrant aPlusDFA) :=
  isFalse aPlusDFA_not_reentrant

/-- **Section 9, Table 1 (`a+` negative row)**: `bfsSearch` on `a+` exhausts the finite quotient
with `window = none` and exactly `3` retained keys (`C_0`, `C_a`, `C_{aa}`), proving the model
certifies no window at any length. -/
theorem aPlusDFA_bfs_exhausted_three_keys :
    (bfsSearch aPlusDFA (List.finRange 2)).window = none ∧
    (bfsSearch aPlusDFA (List.finRange 2)).retainedKeys.card = 3 ∧
    ¬ ModelAdmitsWindow aPlusDFA := by
  let hq0 : LiveState aPlusDFA := ⟨0, (aPlusDFA_isLive_iff 0).mpr (by decide)⟩
  let hq1 : LiveState aPlusDFA := ⟨1, (aPlusDFA_isLive_iff 1).mpr (by decide)⟩
  -- Explicit description of `runCloud aPlusDFA w` for every word `w`.
  have hstep_b : ∀ C : Cloud (Fin 3), ∀ j : ℕ, cloudStep aPlusDFA C 1 j = ∅ := by
    intro C j
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro (⟨p, _, _, hp, hst, _⟩ | ⟨_, hst, _⟩)
    · rw [aPlusDFA_isLive_iff] at hp hst
      fin_cases p <;> exact absurd hst (by decide)
    · rw [aPlusDFA_isLive_iff] at hst
      exact absurd hst (by decide)
  have hzeros : ∀ n : ℕ,
      runCloud aPlusDFA (List.replicate (n + 1) 0) =
        {(1, Origin.before)} ∪ { p | p.1 = 1 ∧ ∃ i < n + 1, p.2 = Origin.offset i } := by
    intro n
    induction n with
    | zero =>
      change runCloud aPlusDFA [0] = _
      rw [runCloud_singleton]
      ext ⟨q, ω⟩
      rw [mem_cloudStep_iff]
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨p, ω₀, hmem, hp, hst, heq⟩ | ⟨_, _, heq⟩)
        · have hω₀ : ω₀ = Origin.before := (mem_initCloud.mp hmem).2
          subst hω₀
          rw [aPlusDFA_isLive_iff] at hp hst
          fin_cases p
          · right
            rw [directOrigin_eq_offset_of_not_isReentrant aPlusDFA_not_reentrant] at heq
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact ⟨rfl, 0, Nat.zero_lt_one, rfl⟩
            · rfl
          · left
            rw [directOrigin_eq_self (Or.inr (by decide))] at heq
            simpa [aPlusDFA] using heq
          · exact absurd hp (by decide)
        · right
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨rfl, 0, Nat.zero_lt_one, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, i, hi, rfl⟩)
        · left
          refine ⟨1, Origin.before, mem_initCloud.mpr ⟨hq1.2, rfl⟩, hq1.2, hq1.2, ?_⟩
          rw [directOrigin_eq_self (Or.inr (by decide))]
          rfl
        · have hi0 : i = 0 := by omega
          subst hi0
          right
          exact ⟨⟨1, Origin.before, mem_initCloud.mpr ⟨hq1.2, rfl⟩, hq1.2, by decide⟩, hq1.2, rfl⟩
    | succ m ih =>
      have hrep : List.replicate (m + 1 + 1) (0 : Fin 2) = List.replicate (m + 1) 0 ++ [0] := by
        rw [List.replicate_succ']
      rw [hrep, runCloud_append_singleton, List.length_replicate, ih]
      ext ⟨q, ω⟩
      rw [mem_cloudStep_iff]
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨p, ω₀, hmem, _, _, heq⟩ | ⟨_, _, heq⟩)
        · rcases hmem with hbef | ⟨hp1, i, hi, hω₀⟩
          · rcases Prod.mk.inj hbef with ⟨rfl, rfl⟩
            left
            rw [directOrigin_eq_self (Or.inr (by decide))] at heq
            simpa [aPlusDFA] using heq
          · subst hp1; subst hω₀
            right
            rw [directOrigin_eq_self (Or.inr (by decide))] at heq
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨rfl, i, Nat.lt_succ_of_lt hi, rfl⟩
        · right
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨rfl, m + 1, Nat.lt_succ_self _, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, i, hi, rfl⟩)
        · left
          refine ⟨1, Origin.before, Or.inl rfl, hq1.2, hq1.2, ?_⟩
          rw [directOrigin_eq_self (Or.inr (by decide))]
          rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · left
            refine ⟨1, Origin.offset i, Or.inr ⟨rfl, i, hlt, rfl⟩, hq1.2, hq1.2, ?_⟩
            rw [directOrigin_eq_self (Or.inr (by decide))]
            rfl
          · right
            exact ⟨⟨1, Origin.before, Or.inl rfl, hq1.2, by decide⟩, hq1.2, rfl⟩
  have hword_cases : ∀ w : List (Fin 2),
      (1 : Fin 2) ∈ w → runCloud aPlusDFA w = ∅ := by
    intro w h1
    rcases List.append_of_mem h1 with ⟨u, v, rfl⟩
    have hassoc : u ++ 1 :: v = (u ++ [1]) ++ v := by simp
    rw [hassoc, runCloud_append, runCloud_append_singleton, hstep_b, runCloudFrom_empty]
  have hall_zero : ∀ w : List (Fin 2), (1 : Fin 2) ∉ w → w = List.replicate w.length 0 := by
    intro w hno1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_replicate]
    have hmem : w[i] ∈ w := List.getElem_mem hi
    have hne1 : w[i] ≠ 1 := fun heq ↦ hno1 (heq ▸ hmem)
    match h : w[i] with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact absurd h hne1
  -- No word is certified by the model.
  have hno : ¬ ModelAdmitsWindow aPlusDFA := by
    rw [modelAdmitsWindow_iff]
    rintro ⟨W, o, hcert⟩
    rw [modelCertifies_iff] at hcert
    by_cases h1 : (1 : Fin 2) ∈ W
    · rw [hword_cases W h1] at hcert
      exact Set.not_nonempty_empty hcert.2.2.1
    · have hWrep := hall_zero W h1
      have hpos : 0 < W.length := List.length_pos_of_ne_nil hcert.1
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hWrep, hm, hzeros m] at hcert
      have hbef := hcert.2.2.2 (1, Origin.before) (Or.inl rfl)
      simp at hbef
  have hwin : (bfsSearch aPlusDFA (List.finRange 2)).window = none :=
    (bfsSearch_none_iff aPlusDFA (List.finRange 2) List.mem_finRange).mpr hno
  -- Identify the retained keys as exactly `{k₀, k₁, k₂}`.
  let k0 : CloudKey aPlusDFA := cloudKey aPlusDFA (runCloud aPlusDFA [])
  let k1 : CloudKey aPlusDFA := cloudKey aPlusDFA (runCloud aPlusDFA [0])
  let k2 : CloudKey aPlusDFA := cloudKey aPlusDFA (runCloud aPlusDFA [0, 0])
  have hret_eq : (bfsSearch aPlusDFA (List.finRange 2)).retainedKeys = {k0, k1, k2} := by
    ext k
    rw [mem_bfsSearch_retainedKeys_of_none aPlusDFA (List.finRange 2) List.mem_finRange hwin k]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, w, rfl⟩
      by_cases h1 : (1 : Fin 2) ∈ w
      · exfalso
        exact hne ((keyIsEmpty_cloudKey_iff (allLive_runCloud' aPlusDFA w)).mpr (hword_cases w h1))
      · have hWrep := hall_zero w h1
        match hlen : w.length with
        | 0 =>
          left
          have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
          subst hw; rfl
        | 1 =>
          right; left
          rw [hWrep, hlen]; rfl
        | n + 2 =>
          right; right
          rw [hWrep, hlen]
          ext q
          · apply Bool.eq_iff_iff.mpr
            rw [cloudKey_before_eq_true_iff, cloudKey_before_eq_true_iff]
            have h1' := hzeros (n + 1)
            have h2' := hzeros 1
            change (q.1, Origin.before) ∈ runCloud aPlusDFA (List.replicate (n + 1 + 1) 0) ↔
              (q.1, Origin.before) ∈ runCloud aPlusDFA (List.replicate 2 0)
            rw [h1', h2']
            simp
          · apply congrArg Fin.val
            rcases q with ⟨qval, hqlive⟩
            have hne2 : qval ≠ 2 := (aPlusDFA_isLive_iff qval).mp hqlive
            match qval with
            | ⟨0, _⟩ =>
              have ha : (cloudKey aPlusDFA (runCloud aPlusDFA (List.replicate (n + 2) 0))).inWindow
                  ⟨0, hqlive⟩ = 0 := by
                rw [cloudKey_inWindow_eq_zero_iff, hzeros (n + 1)]
                intro o ho; simp at ho
              have hb : k2.inWindow ⟨0, hqlive⟩ = 0 := by
                change (cloudKey aPlusDFA (runCloud aPlusDFA (List.replicate 2 0))).inWindow
                  ⟨0, hqlive⟩ = 0
                rw [cloudKey_inWindow_eq_zero_iff, hzeros 1]
                intro o ho; simp at ho
              exact ha.trans hb.symm
            | ⟨1, _⟩ =>
              have ha : (cloudKey aPlusDFA (runCloud aPlusDFA (List.replicate (n + 2) 0))).inWindow
                  ⟨1, hqlive⟩ = 2 := by
                rw [cloudKey_inWindow_eq_two_iff, hzeros (n + 1)]
                exact ⟨0, 1, Or.inr ⟨rfl, 0, by omega, rfl⟩, Or.inr ⟨rfl, 1, by omega, rfl⟩,
                  by decide⟩
              have hb : k2.inWindow ⟨1, hqlive⟩ = 2 := by
                change (cloudKey aPlusDFA (runCloud aPlusDFA (List.replicate 2 0))).inWindow
                  ⟨1, hqlive⟩ = 2
                rw [cloudKey_inWindow_eq_two_iff, hzeros 1]
                exact ⟨0, 1, Or.inr ⟨rfl, 0, by omega, rfl⟩, Or.inr ⟨rfl, 1, by omega, rfl⟩,
                  by decide⟩
              exact ha.trans hb.symm
            | ⟨2, _⟩ => exact absurd rfl hne2
    · rintro (rfl | rfl | rfl)
      · refine ⟨fun hemp ↦ ?_, [], rfl⟩
        have hbef := (keyIsEmpty_iff.mp hemp hq0).1
        simp [k0, runCloud_nil, cloudKey_initCloud] at hbef
      · refine ⟨fun hemp ↦ ?_, [0], rfl⟩
        have hbef := (keyIsEmpty_iff.mp hemp hq1).1
        rw [cloudKey_before_eq_false_iff] at hbef
        exact hbef (by
          rw [show ([0] : List (Fin 2)) = List.replicate 1 0 from rfl, hzeros 0]
          exact Or.inl rfl)
      · refine ⟨fun hemp ↦ ?_, [0, 0], rfl⟩
        have hbef := (keyIsEmpty_iff.mp hemp hq1).1
        rw [cloudKey_before_eq_false_iff] at hbef
        exact hbef (by
          rw [show ([0, 0] : List (Fin 2)) = List.replicate 2 0 from rfl, hzeros 1]
          exact Or.inl rfl)
  -- The three keys `k0, k1, k2` are pairwise distinct via `inWindow hq1 ∈ {0, 1, 2}`.
  have hk0_val : k0.inWindow hq1 = 0 := by
    simp [k0, runCloud_nil, cloudKey_initCloud]
  have hk1_val : k1.inWindow hq1 = 1 := by
    change (cloudKey aPlusDFA (runCloud aPlusDFA (List.replicate 1 0))).inWindow hq1 = 1
    rw [cloudKey_inWindow_eq_one_iff, hzeros 0]
    refine ⟨⟨0, Or.inr ⟨rfl, 0, by omega, rfl⟩⟩, fun o₁ o₂ h₁ h₂ ↦ ?_⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq,
      reduceCtorEq, and_false, false_or, Origin.offset.injEq] at h₁ h₂
    rcases h₁ with ⟨_, i₁, hi₁, rfl⟩
    rcases h₂ with ⟨_, i₂, hi₂, rfl⟩
    omega
  have hk2_val : k2.inWindow hq1 = 2 := by
    change (cloudKey aPlusDFA (runCloud aPlusDFA (List.replicate 2 0))).inWindow hq1 = 2
    rw [cloudKey_inWindow_eq_two_iff, hzeros 1]
    exact ⟨0, 1, Or.inr ⟨rfl, 0, by omega, rfl⟩, Or.inr ⟨rfl, 1, by omega, rfl⟩, by decide⟩
  have hne01 : k0 ≠ k1 := fun h ↦ by
    have := congrArg (fun k : CloudKey aPlusDFA ↦ k.inWindow hq1) h
    rw [hk0_val, hk1_val] at this; exact absurd this (by decide)
  have hne02 : k0 ≠ k2 := fun h ↦ by
    have := congrArg (fun k : CloudKey aPlusDFA ↦ k.inWindow hq1) h
    rw [hk0_val, hk2_val] at this; exact absurd this (by decide)
  have hne12 : k1 ≠ k2 := fun h ↦ by
    have := congrArg (fun k : CloudKey aPlusDFA ↦ k.inWindow hq1) h
    rw [hk1_val, hk2_val] at this; exact absurd this (by decide)
  have hcard : (bfsSearch aPlusDFA (List.finRange 2)).retainedKeys.card = 3 := by
    rw [hret_eq, Finset.card_insert_of_notMem (by simp [hne01, hne02]),
      Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
  exact ⟨hwin, hcard, hno⟩

end APlusNegativeRow

/-! ### 9. Reset-word non-equivalence remarks (Section 10) -/

section ResetWordSeparation

/-- DFA for `{"a", "b"}` over `{a=0, b=1}`: `0 = q₀`, `1 = "a" | "b"` (acc), `2 = dead`. -/
def abSingleDFA : DFA (Fin 2) (Fin 3) where
  step q _ :=
    match q.val with
    | 0 => 1
    | _ => 2
  start := 0
  accept := {1}

private instance instDecidableAbSingleDFAAccept : DecidablePred (· ∈ abSingleDFA.accept) :=
  fun q ↦ by unfold abSingleDFA; dsimp; infer_instance

private theorem abSingleDFA_dead (u : List (Fin 2)) : abSingleDFA.evalFrom (2 : Fin 3) u = 2 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem abSingleDFA_isLive_iff (q : Fin 3) : IsLive abSingleDFA q ↔ q ≠ 2 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change abSingleDFA.evalFrom 2 w ∈ abSingleDFA.accept at hw
    rw [abSingleDFA_dead w] at hw
    exact absurd hw (by decide)

private theorem abSingleDFA_not_reentrant : ¬ IsReentrant abSingleDFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q <;> fin_cases b <;> exact absurd hstep (by decide)

/-- Section 10 reset-word separation (direction 1): over `{"a", "b"}`, window `"ab"` is certified
at origin `1`, yet the action of `"ab"` on the partial live automaton $A^+$ is everywhere
undefined (maps every live state to a dead state). -/
theorem abSingleDFA_certified_empty_action :
    ModelCertifies abSingleDFA [0, 1] 1 ∧
    ∀ q : Fin 3, IsLive abSingleDFA q → ¬ IsLive abSingleDFA (abSingleDFA.evalFrom q [0, 1]) := by
  have h1 : runCloud abSingleDFA [0] = {(1, Origin.offset 0)} := by
    rw [runCloud_singleton]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, _, hp, hst, heq⟩ | ⟨_, _, heq⟩)
      · rw [abSingleDFA_isLive_iff] at hp hst
        fin_cases p
        · rw [directOrigin_eq_offset_of_not_isReentrant abSingleDFA_not_reentrant] at heq
          · simpa [abSingleDFA] using heq
          · rfl
        · exact absurd hst (by decide)
        · exact absurd hp (by decide)
      · simpa [abSingleDFA] using heq
    · rintro ⟨rfl, rfl⟩
      left
      refine ⟨0, Origin.before,
        mem_initCloud.mpr ⟨(abSingleDFA_isLive_iff 0).mpr (by decide), rfl⟩,
        (abSingleDFA_isLive_iff 0).mpr (by decide), (abSingleDFA_isLive_iff 1).mpr (by decide), ?_⟩
      rw [directOrigin_eq_offset_of_not_isReentrant abSingleDFA_not_reentrant]
      · rfl
      · rfl
  have h2 : runCloud abSingleDFA [0, 1] = {(1, Origin.offset 1)} := by
    have hsplit : ([0, 1] : List (Fin 2)) = [0] ++ [1] := rfl
    rw [hsplit, runCloud_append_singleton, h1]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, hst, _⟩ | ⟨_, _, heq⟩)
      · rw [Set.mem_singleton_iff] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, _⟩
        rw [abSingleDFA_isLive_iff] at hst
        exact absurd hst (by decide)
      · simpa [abSingleDFA] using heq
    · rintro ⟨rfl, rfl⟩
      right
      exact ⟨⟨1, Origin.offset 0, Set.mem_singleton _,
        (abSingleDFA_isLive_iff 1).mpr (by decide), by decide⟩,
        (abSingleDFA_isLive_iff 1).mpr (by decide), rfl⟩
  constructor
  · rw [modelCertifies_iff, h2]
    refine ⟨by decide, by decide, ⟨(1, Origin.offset 1), Set.mem_singleton _⟩, fun p hp ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hp; rw [hp]
  · intro q _
    rw [abSingleDFA_isLive_iff]
    fin_cases q <;> decide

/-- DFA for `b*a` over `{a=0, b=1}`: `0 = q₀` (`b → 0`, `a → 1`), `1` (acc), `2 = dead`. -/
def bStarADFA : DFA (Fin 2) (Fin 3) where
  step q b :=
    match q.val, b.val with
    | 0, 0 => 1
    | 0, 1 => 0
    | _, _ => 2
  start := 0
  accept := {1}

private instance instDecidableBStarADFAAccept : DecidablePred (· ∈ bStarADFA.accept) :=
  fun q ↦ by unfold bStarADFA; dsimp; infer_instance

private theorem bStarADFA_nonNullable : IsNonNullable bStarADFA := by
  rw [isNonNullable_iff]; decide

private theorem bStarADFA_dead (u : List (Fin 2)) : bStarADFA.evalFrom (2 : Fin 3) u = 2 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem bStarADFA_isLive_iff (q : Fin 3) : IsLive bStarADFA q ↔ q ≠ 2 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[0], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[0], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change bStarADFA.evalFrom 2 w ∈ bStarADFA.accept at hw
    rw [bStarADFA_dead w] at hw
    exact absurd hw (by decide)

/-- Section 10 reset-word separation (direction 2): over `b*a`, letter `b` acts with rank one on
$A^+$ (every live-target `b`-transition maps to `0`), yet `q_0` is re-entrant and `([b], 0)` is
neither model-certified nor a certified split window. -/
theorem bStarADFA_rank_one_not_certified :
    (∀ q : Fin 3, IsLive bStarADFA q → IsLive bStarADFA (bStarADFA.step q 1) →
      bStarADFA.step q 1 = 0) ∧
    IsReentrant bStarADFA ∧
    ¬ ModelCertifies bStarADFA [1] 0 ∧
    ¬ IsCertifiedSplitWindow bStarADFA [1] 0 := by
  have hre : IsReentrant bStarADFA :=
    (isReentrant_iff bStarADFA).mpr ⟨0, 1, (bStarADFA_isLive_iff 0).mpr (by decide),
      (bStarADFA_isLive_iff 0).mpr (by decide), rfl⟩
  have hnot_mc : ¬ ModelCertifies bStarADFA [1] 0 := by
    rw [specialization_length_one ((bStarADFA_isLive_iff 0).mpr (by decide)) 1, isSplitPoint_iff]
    exact fun h ↦ h.2.2 hre
  have hocc : ∃ (x : List (Fin 2)) (t : ℕ),
      IsCompletelyTokenizable bStarADFA x ∧ ContainsAt x [1] t := by
    refine ⟨[1, 0], 0, ?_, containsAt_iff_exists_append.mpr ⟨[], [0], rfl, rfl⟩⟩
    exact isCompletelyTokenizable_iff.mpr
      ⟨[[1, 0]], isMaximalMunchTokenization_singleton (by rw [DFA.mem_accepts]; decide)⟩
  refine ⟨?_, hre, hnot_mc,
    nonvacuous_strictness_length_two bStarADFA_nonNullable hocc hnot_mc⟩
  intro q hq hst
  rw [bStarADFA_isLive_iff] at hq hst
  fin_cases q
  · rfl
  · exact absurd hst (by decide)
  · exact absurd hq (by decide)

end ResetWordSeparation

/-! ### 10. Byte-level (`Fin 256`) no-byte-certifies rescue witness -/

section ByteRescueWitness

/-- ASCII newline byte (`10`). -/
abbrev byteNewline : Fin 256 := ⟨10, by decide⟩

/-- ASCII exclamation byte (`33`, `'!'`). -/
abbrev byteBang : Fin 256 := ⟨33, by decide⟩

/-- ASCII slash byte (`47`, `'/'`). -/
abbrev byteSlash : Fin 256 := ⟨47, by decide⟩

/-- Non-degenerate 256-byte C-like line-comment + newline-run + bang lexer:
tokens are `\n+` (state `1`), `//[^\n]*` (states `2 → 3`), and `!` (state `4`), with dead sink
state `5`. Every byte has a live-target transition from a non-initial live state (`1` on `\n`,
`3` on every byte `≠ \n`), so NO single byte certifies, yet the 2-byte window `['\n', '!']` is
model-certified and witnessed at origin `1`. -/
def byteRescueDFA : DFA (Fin 256) (Fin 6) where
  step q b :=
    match q.val with
    | 0 =>
      if b = byteNewline then 1
      else if b = byteSlash then 2
      else if b = byteBang then 4
      else 5
    | 1 => if b = byteNewline then 1 else 5
    | 2 => if b = byteSlash then 3 else 5
    | 3 => if b = byteNewline then 5 else 3
    | _ => 5
  start := 0
  accept := {1, 3, 4}

private instance instDecidableByteRescueDFAAccept : DecidablePred (· ∈ byteRescueDFA.accept) :=
  fun q ↦ by unfold byteRescueDFA; dsimp; infer_instance

private theorem byteRescueDFA_nonNullable : IsNonNullable byteRescueDFA := by
  rw [isNonNullable_iff]; decide

private theorem byteRescueDFA_dead (u : List (Fin 256)) :
    byteRescueDFA.evalFrom (5 : Fin 6) u = 5 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem byteRescueDFA_isLive_iff (q : Fin 6) : IsLive byteRescueDFA q ↔ q ≠ 5 := by
  rw [isLive_iff, isReachable_iff, isCoaccessible_iff]
  fin_cases q
  · exact iff_of_true ⟨⟨[], rfl⟩, ⟨[byteNewline], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[byteNewline], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[byteSlash], rfl⟩, ⟨[byteSlash], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[byteSlash, byteSlash], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · exact iff_of_true ⟨⟨[byteBang], rfl⟩, ⟨[], by decide⟩⟩ (by decide)
  · apply iff_of_false _ (by decide)
    rintro ⟨_, ⟨w, hw⟩⟩
    change byteRescueDFA.evalFrom 5 w ∈ byteRescueDFA.accept at hw
    rw [byteRescueDFA_dead w] at hw
    exact absurd hw (by decide)

private theorem byteRescueDFA_not_reentrant : ¬ IsReentrant byteRescueDFA := by
  rw [isReentrant_iff]
  rintro ⟨q, b, _, _, hstep⟩
  fin_cases q
  · simp only [byteRescueDFA] at hstep
    split_ifs at hstep <;> exact absurd hstep (by decide)
  · simp only [byteRescueDFA] at hstep
    split_ifs at hstep <;> exact absurd hstep (by decide)
  · simp only [byteRescueDFA] at hstep
    split_ifs at hstep <;> exact absurd hstep (by decide)
  · simp only [byteRescueDFA] at hstep
    split_ifs at hstep <;> exact absurd hstep (by decide)
  · simp [byteRescueDFA] at hstep
  · simp [byteRescueDFA] at hstep

/-- Over `byteRescueDFA` on `Fin 256`, no single byte is a split point or model-certified, yet
the 2-byte window `['\n', '!']` is model-certified and witnessed at origin `1` (jointly
inhabiting `soundness`, `specialization_length_one`, and `bfsSearch_byte_bounds` on a 256-byte
lexer). -/
theorem byteRescueDFA_no_single_byte_rescued_at_two :
    IsNonNullable byteRescueDFA ∧
    (∀ b : Fin 256, ¬ ModelCertifies byteRescueDFA [b] 0) ∧
    ModelCertifies byteRescueDFA [byteNewline, byteBang] 1 ∧
    IsWitnessedWindow byteRescueDFA [byteNewline, byteBang] 1 := by
  have hno1 : ∀ b : Fin 256, ¬ ModelCertifies byteRescueDFA [b] 0 := by
    intro b
    rw [specialization_length_one ((byteRescueDFA_isLive_iff 0).mpr (by decide)) b,
      isSplitPoint_iff]
    rintro ⟨_, hno_other, _⟩
    by_cases hnl : b = byteNewline
    · subst hnl
      exact hno_other 1 ((byteRescueDFA_isLive_iff 1).mpr (by decide)) (by decide)
        (by rw [byteRescueDFA_isLive_iff]; decide)
    · have hst3 : byteRescueDFA.step 3 b = 3 := by simp [byteRescueDFA, hnl]
      exact hno_other 3 ((byteRescueDFA_isLive_iff 3).mpr (by decide)) (by decide)
        (by rw [hst3, byteRescueDFA_isLive_iff]; decide)
  have hc1 : runCloud byteRescueDFA [byteNewline] =
      {(1, Origin.before), (1, Origin.offset 0)} := by
    rw [runCloud_singleton]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, hp, hst, heq⟩ | ⟨_, _, heq⟩)
      · have hω₀ : ω₀ = Origin.before := (mem_initCloud.mp hmem).2
        subst hω₀
        rw [byteRescueDFA_isLive_iff] at hp hst
        fin_cases p
        · right
          rw [directOrigin_eq_offset_of_not_isReentrant byteRescueDFA_not_reentrant] at heq
          swap; · rfl
          simpa [byteRescueDFA] using heq
        · left
          rw [directOrigin_eq_self (Or.inr (by decide))] at heq
          simpa [byteRescueDFA] using heq
        · exact absurd hst (by decide)
        · exact absurd hst (by decide)
        · exact absurd hst (by decide)
        · exact absurd hp (by decide)
      · right; simpa [byteRescueDFA] using heq
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left
        refine ⟨1, Origin.before,
          mem_initCloud.mpr ⟨(byteRescueDFA_isLive_iff 1).mpr (by decide), rfl⟩,
          (byteRescueDFA_isLive_iff 1).mpr (by decide),
          (byteRescueDFA_isLive_iff 1).mpr (by decide), ?_⟩
        rw [directOrigin_eq_self (Or.inr (by decide))]
        rfl
      · right
        refine ⟨⟨1, Origin.before,
          mem_initCloud.mpr ⟨(byteRescueDFA_isLive_iff 1).mpr (by decide), rfl⟩,
          (byteRescueDFA_isLive_iff 1).mpr (by decide), by decide⟩,
          (byteRescueDFA_isLive_iff 1).mpr (by decide), rfl⟩
  have hc2 : runCloud byteRescueDFA [byteNewline, byteBang] = {(4, Origin.offset 1)} := by
    have hsplit : ([byteNewline, byteBang] : List (Fin 256)) = [byteNewline] ++ [byteBang] := rfl
    rw [hsplit, runCloud_append_singleton, hc1]
    ext ⟨q, ω⟩
    rw [mem_cloudStep_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p, ω₀, hmem, _, hst, _⟩ | ⟨_, _, heq⟩)
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h' | h'
        · rcases Prod.mk.inj h' with ⟨rfl, _⟩
          rw [byteRescueDFA_isLive_iff] at hst; exact absurd hst (by decide)
        · rcases Prod.mk.inj h' with ⟨rfl, _⟩
          rw [byteRescueDFA_isLive_iff] at hst; exact absurd hst (by decide)
      · simpa [byteRescueDFA] using heq
    · rintro ⟨rfl, rfl⟩
      right
      exact ⟨⟨1, Origin.before, Set.mem_insert _ _,
        (byteRescueDFA_isLive_iff 1).mpr (by decide), by decide⟩,
        (byteRescueDFA_isLive_iff 4).mpr (by decide), rfl⟩
  have hmc : ModelCertifies byteRescueDFA [byteNewline, byteBang] 1 := by
    rw [modelCertifies_iff, hc2]
    refine ⟨by decide, by decide, ⟨(4, Origin.offset 1), Set.mem_singleton _⟩, fun p hp ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hp; rw [hp]
  have htok_nl_bang :
      IsMaximalMunchTokenization byteRescueDFA [byteNewline, byteBang]
        [[byteNewline], [byteBang]] := by
    refine mk_tok_two (t₁ := [byteNewline]) (t₂ := [byteBang])
      (by rw [DFA.mem_accepts]; decide) (by rw [DFA.mem_accepts]; decide) fun n hgt hle ↦ ?_
    have hn : n = 2 := by simp at hgt hle; omega
    subst hn
    rw [DFA.mem_accepts]; decide
  have htok_full :
      IsMaximalMunchTokenization byteRescueDFA
        [byteSlash, byteSlash, byteBang, byteNewline, byteBang]
        [[byteSlash, byteSlash, byteBang], [byteNewline], [byteBang]] := by
    refine IsMaximalMunchTokenization.cons
      (isLongestAcceptingPrefix_of_take_not_mem
        (tok := [byteSlash, byteSlash, byteBang]) (rest := [byteNewline, byteBang])
        (by rw [DFA.mem_accepts]; decide) fun n hgt hle ↦ ?_) htok_nl_bang
    have hn : n = 4 ∨ n = 5 := by simp at hgt hle; omega
    rcases hn with rfl | rfl <;> (rw [DFA.mem_accepts]; decide)
  exact ⟨byteRescueDFA_nonNullable, hno1, hmc,
    isWitnessedWindow_iff.mpr ⟨soundness_of_modelCertifies byteRescueDFA_nonNullable hmc,
      [byteSlash, byteSlash, byteBang, byteNewline, byteBang], 3,
      isCompletelyTokenizable_iff.mpr ⟨_, htok_full⟩,
      containsAt_iff_exists_append.mpr
        ⟨[byteSlash, byteSlash, byteBang], [], rfl, rfl⟩⟩⟩

end ByteRescueWitness

end Papers.arxiv_2608_09761

end
