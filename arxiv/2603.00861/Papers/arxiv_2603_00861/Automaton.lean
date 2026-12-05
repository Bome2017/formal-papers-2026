module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjørn Kjos-Hanssen, Swarnalakshmi
   Lakshmanan, "Unbounded length minimal synchronizing words for quantum channels over qutrits",
   arXiv:2603.00861 (v1), https://arxiv.org/abs/2603.00861v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00861.Defs

/-!
# Synchronizing Words for Deterministic Automata and the Base Automaton `𝓜_1'`

This module formalizes Section 1 (Definitions 1–2) and the transition-structure results of
Section 2 of Bjørn Kjos-Hanssen and Swarnalakshmi Lakshmanan, *Unbounded length minimal
synchronizing words for quantum channels over qutrits* (`arXiv:2603.00861v1`), using the
canonical `DFA`, `DFA.IsSynchronizingWord`, `DFA.IsSynchronizing`, and `DFA.resetThreshold`
predicates from `Mathlib` and `PaperLib.Computability.Automata.DeterministicMortality`:

1. **Synchronizing words in deterministic automata**: exact equivalence between
   `M.IsSynchronizingWord w` and Definition 2 (`∀ q r, M.evalFrom q w = M.evalFrom r w`),
   concatenation closure (`isSynchronizingWord_append_left`, `isSynchronizingWord_append_right`),
   the injectivity obstruction (`not_isSynchronizingWord_of_injective`), and lower/upper bounds on
   `M.resetThreshold`.
2. **Non-injectivity and parity action of `channelA`**: `channelA` is not injective on qutrit
   density matrices (`channelA_not_injective`, `qutritDA_step_letterA_not_injective`) and
   permutes `|e₂⟩⟨e₂|` and `|e₃⟩⟨e₃|` (`iterate_channelA_qutritBasisState_one`,
   `iterate_channelA_qutritBasisState_two`).
3. **Complete structure of `𝓜_1'`**: at `n = 1`, `ReachableSet 1 = {|e₁⟩⟨e₁|, |e₂⟩⟨e₂|, |e₃⟩⟨e₃|}`
   (`reachableSet_one_eq`), the word `A B₁ A` synchronizes both `𝓜_1` and `𝓜_1'`
   (`isSynchronizingWord_qutritDA_wordABA_one`, `isSynchronizingWord_qutritSubDA_wordABA_one`),
   and its minimal synchronizing word length is exactly `3` (`resetThreshold_qutritDA_one`,
   `resetThreshold_qutritSubDA_one`).

## Main declarations

- `Papers.arxiv_2603_00861.isSynchronizingWord_iff_forall_evalFrom_eq`,
  `Papers.arxiv_2603_00861.isSynchronizingWord_append_left`,
  `Papers.arxiv_2603_00861.isSynchronizingWord_append_right`,
  `Papers.arxiv_2603_00861.not_isSynchronizingWord_of_injective`,
  `Papers.arxiv_2603_00861.resetThreshold_le_of_isSynchronizingWord`,
  `Papers.arxiv_2603_00861.lt_resetThreshold_of_forall_not_isSynchronizingWord`.
- `Papers.arxiv_2603_00861.channelA_not_injective`,
  `Papers.arxiv_2603_00861.qutritDA_step_letterA_not_injective`,
  `Papers.arxiv_2603_00861.iterate_channelA_qutritBasisState_one`,
  `Papers.arxiv_2603_00861.iterate_channelA_qutritBasisState_two`.
- `Papers.arxiv_2603_00861.reachableSet_one_eq`,
  `Papers.arxiv_2603_00861.channelA_channelBn_one_channelA`,
  `Papers.arxiv_2603_00861.isSynchronizingWord_qutritDA_wordABA_one`,
  `Papers.arxiv_2603_00861.isSynchronizingWord_qutritSubDA_wordABA_one`,
  `Papers.arxiv_2603_00861.resetThreshold_qutritDA_one`,
  `Papers.arxiv_2603_00861.resetThreshold_qutritSubDA_one`.

## Source correspondence

- `conference_101719.tex`, lines 66–81 (Definitions 1–2):
  `isSynchronizingWord_iff_forall_evalFrom_eq`, `isSynchronizingWord_append_left`,
  `isSynchronizingWord_append_right`, `resetThreshold_le_of_isSynchronizingWord`,
  `lt_resetThreshold_of_forall_not_isSynchronizingWord`.
- `conference_101719.tex`, lines 145–155 (`𝓜_1'` diagram and
  injectivity observation):
  `not_isSynchronizingWord_of_injective`, `channelA_not_injective`,
  `qutritDA_step_letterA_not_injective`, `channelBn_one_qutritBasisState_zero`,
  `channelBn_one_qutritBasisState_one`, `reachableSet_one_eq`,
  `isSynchronizingWord_qutritDA_wordABA_one`, `isSynchronizingWord_qutritSubDA_wordABA_one`,
  `resetThreshold_qutritDA_one`, `resetThreshold_qutritSubDA_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_00861

open Complex Matrix
open scoped Matrix

/-! ### 1. Synchronizing words in deterministic automata -/

section SynchronizingWord

variable {α σ : Type*}

/-- **Definition 2 (`conference_101719.tex:77-81`)**: a word `w : List α` is synchronizing in a
deterministic automaton `M : DFA α σ` (`M.IsSynchronizingWord w`) if and only if
`M.evalFrom q w = M.evalFrom r w` for all states `q, r : σ`. -/
theorem isSynchronizingWord_iff_forall_evalFrom_eq (M : DFA α σ) (w : List α) :
    M.IsSynchronizingWord w ↔ ∀ q r : σ, M.evalFrom q w = M.evalFrom r w := by
  rw [DFA.isSynchronizingWord_iff]
  constructor
  · rintro ⟨s, hs⟩ q r
    rw [DFA.isSynchronizingWordTo_iff] at hs
    exact (hs q).trans (hs r).symm
  · intro h
    refine ⟨M.evalFrom M.start w, ?_⟩
    rw [DFA.isSynchronizingWordTo_iff]
    intro p
    exact h p M.start

/-- Prepending any prefix word `v` to a synchronizing word `w` yields a synchronizing word `v ++ w`.
-/
theorem isSynchronizingWord_append_left {M : DFA α σ} {w : List α}
    (hw : M.IsSynchronizingWord w) (v : List α) :
    M.IsSynchronizingWord (v ++ w) := by
  rw [isSynchronizingWord_iff_forall_evalFrom_eq] at hw ⊢
  intro q r
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  exact hw (M.evalFrom q v) (M.evalFrom r v)

/-- Appending any suffix word `v` to a synchronizing word `w` yields a synchronizing word `w ++ v`.
-/
theorem isSynchronizingWord_append_right {M : DFA α σ} {w : List α}
    (hw : M.IsSynchronizingWord w) (v : List α) :
    M.IsSynchronizingWord (w ++ v) := by
  rw [isSynchronizingWord_iff_forall_evalFrom_eq] at hw ⊢
  intro q r
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, hw q r]

/-- If a word `w` maps every state of `M` to a fixed target state `s₀`, then `w` is a synchronizing
word for `M`. -/
theorem isSynchronizingWord_of_forall_evalFrom_eq {M : DFA α σ} {w : List α} (s₀ : σ)
    (h : ∀ q : σ, M.evalFrom q w = s₀) : M.IsSynchronizingWord w :=
  DFA.isSynchronizingWord_iff.mpr ⟨s₀, DFA.isSynchronizingWordTo_iff.mpr h⟩

/-- On a nontrivial state space (`Nontrivial σ`), the empty word `[]` is never synchronizing. -/
theorem not_isSynchronizingWord_nil [Nontrivial σ] (M : DFA α σ) :
    ¬ M.IsSynchronizingWord [] := by
  obtain ⟨q, r, hqr⟩ := exists_pair_ne σ
  rw [isSynchronizingWord_iff_forall_evalFrom_eq]
  intro h
  exact hqr (by simpa using h q r)

/-- If every letter transition `q ↦ M.step q a` is injective, then for every word `w`, the induced
word transition `q ↦ M.evalFrom q w` is injective. -/
theorem injective_evalFrom_of_injective_step {M : DFA α σ}
    (hinj : ∀ a : α, Function.Injective (fun q ↦ M.step q a)) (w : List α) :
    Function.Injective (fun q ↦ M.evalFrom q w) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro q r h
    simpa using h
  | append_singleton w a ih =>
    intro q r h
    simp only [DFA.evalFrom_append_singleton] at h
    exact ih (hinj a h)

/-- **Injectivity obstruction (`conference_101719.tex:145`)**: if every letter transition of `M` is
injective on a nontrivial state space, then `M` has no synchronizing word. -/
theorem not_isSynchronizingWord_of_injective [Nontrivial σ] {M : DFA α σ}
    (hinj : ∀ a : α, Function.Injective (fun q ↦ M.step q a)) (w : List α) :
    ¬ M.IsSynchronizingWord w := by
  obtain ⟨q, r, hqr⟩ := exists_pair_ne σ
  rw [isSynchronizingWord_iff_forall_evalFrom_eq]
  intro hw
  exact hqr (injective_evalFrom_of_injective_step hinj w (hw q r))

/-- Any synchronizing word `w` gives an upper bound `M.resetThreshold ≤ w.length` on the minimal
synchronizing word length. -/
theorem resetThreshold_le_of_isSynchronizingWord {M : DFA α σ} {w : List α}
    (hw : M.IsSynchronizingWord w) :
    M.resetThreshold ≤ w.length := by
  rw [DFA.resetThreshold_def]
  exact Nat.sInf_le ⟨w, rfl, hw⟩

/-- If `M` is synchronizing and admits no synchronizing word of length at most `l`, then its minimal
synchronizing word length `M.resetThreshold` strictly exceeds `l`. -/
theorem lt_resetThreshold_of_forall_not_isSynchronizingWord {M : DFA α σ}
    (hsync : M.IsSynchronizing) {l : ℕ}
    (hno : ∀ w : List α, w.length ≤ l → ¬ M.IsSynchronizingWord w) :
    l < M.resetThreshold := by
  obtain ⟨w, hwlen, hw⟩ := M.exists_isSynchronizingWord_length_eq hsync
  by_contra hle
  exact hno w (hwlen.le.trans (not_lt.mp hle)) hw

end SynchronizingWord

/-! ### 2. Non-injectivity and iteration of `channelA` -/

section ChannelAProperties

/-- The channel `A` is not injective, since `A(|e₁⟩⟨e₁|) = |e₂⟩⟨e₂| = A(|e₃⟩⟨e₃|)`. -/
theorem channelA_not_injective : ¬ Function.Injective channelA := by
  intro hinj
  have h02 : qutritBasisState 0 = qutritBasisState 2 :=
    hinj (channelA_qutritBasisState_zero.trans channelA_qutritBasisState_two.symm)
  have hne : (0 : Fin 3) ≠ 2 := by decide
  exact hne (qutritBasisState_injective h02)

/-- The letter `A` transition on qutrit density matrices in `𝓜_n` is not injective. -/
theorem qutritDA_step_letterA_not_injective (n : ℕ) :
    ¬ Function.Injective (fun ρ : QutritDensityMatrix ↦ (qutritDA n).step ρ .letterA) := by
  intro hinj
  have h02 : qutritDensityState 0 = qutritDensityState 2 := by
    apply hinj
    apply Subtype.ext
    simp
  have hne : (0 : Fin 3) ≠ 2 := by decide
  exact hne (qutritDensityState_injective h02)

/-- Iterating `channelA` `j` times on `|e₂⟩⟨e₂|` alternates between `|e₂⟩⟨e₂|` (for even `j`) and
`|e₃⟩⟨e₃|` (for odd `j`). -/
theorem iterate_channelA_qutritBasisState_one (j : ℕ) :
    (⇑channelA)^[j] (qutritBasisState 1) =
      if Even j then qutritBasisState 1 else qutritBasisState 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hj : Even j
    · have hnot : ¬ Even (j + 1) := by simpa [Nat.even_add_one] using hj
      simp [hj, hnot]
    · have hev : Even (j + 1) := by simpa [Nat.even_add_one] using hj
      simp [hj, hev]

/-- Iterating `channelA` `j` times on `|e₃⟩⟨e₃|` alternates between `|e₃⟩⟨e₃|` (for even `j`) and
`|e₂⟩⟨e₂|` (for odd `j`). -/
theorem iterate_channelA_qutritBasisState_two (j : ℕ) :
    (⇑channelA)^[j] (qutritBasisState 2) =
      if Even j then qutritBasisState 2 else qutritBasisState 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hj : Even j
    · have hnot : ¬ Even (j + 1) := by simpa [Nat.even_add_one] using hj
      simp [hj, hnot]
    · have hev : Even (j + 1) := by simpa [Nat.even_add_one] using hj
      simp [hj, hev]

/-- Any synchronizing word for `𝓜_n` (`qutritDA n`) is also a synchronizing word for `𝓜_n'`
(`qutritSubDA n`). -/
theorem isSynchronizingWord_qutritSubDA_of_qutritDA {n : ℕ} {w : List QutritLetter}
    (hw : (qutritDA n).IsSynchronizingWord w) :
    (qutritSubDA n).IsSynchronizingWord w := by
  rw [isSynchronizingWord_iff_forall_evalFrom_eq] at hw ⊢
  intro q r
  apply Subtype.ext
  rw [coe_evalFrom_qutritSubDA, coe_evalFrom_qutritSubDA]
  exact hw q.1 r.1

end ChannelAProperties

/-! ### 3. Complete transition structure of `𝓜_1'` and the minimal synchronizing word `A B A` -/

section BaseCaseM1

/-- At `n = 1` (`θ = π / 2`), `channelBn 1` maps `|e₁⟩⟨e₁|` to `|e₂⟩⟨e₂|`. -/
@[simp]
theorem channelBn_one_qutritBasisState_zero :
    channelBn 1 (qutritBasisState 0) = qutritBasisState 1 := by
  have hθ : thetaN 1 = Real.pi / 2 := by simp [thetaN_def]
  ext i j
  rw [channelBn_apply, matrixBn_def, hθ]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
    rotMatrixB_apply, realRotMatrixB_apply, qutritBasisState_apply, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  fin_cases i <;> fin_cases j <;> simp

/-- At `n = 1` (`θ = π / 2`), `channelBn 1` maps `|e₂⟩⟨e₂|` to `|e₁⟩⟨e₁|`. -/
@[simp]
theorem channelBn_one_qutritBasisState_one :
    channelBn 1 (qutritBasisState 1) = qutritBasisState 0 := by
  have hθ : thetaN 1 = Real.pi / 2 := by simp [thetaN_def]
  ext i j
  rw [channelBn_apply, matrixBn_def, hθ]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
    rotMatrixB_apply, realRotMatrixB_apply, qutritBasisState_apply, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  fin_cases i <;> fin_cases j <;> simp

/-- For `n = 1`, the reachable state set `ReachableSet 1` of `𝓜_1'` consists of the three pure
computational basis states `{|e₁⟩⟨e₁|, |e₂⟩⟨e₂|, |e₃⟩⟨e₃|}` (`conference_101719.tex:146-151`). -/
theorem reachableSet_one_eq :
    ReachableSet 1 = {qutritDensityState 0, qutritDensityState 1, qutritDensityState 2} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro ρ hρ
    rw [mem_reachableSet_iff] at hρ
    rcases hρ with ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil =>
      simp
    | append_singleton w c ih =>
      rw [DFA.evalFrom_append_singleton]
      rcases ih with h0 | h1 | h2
      · rw [h0]
        cases c
        · right; left; apply Subtype.ext; simp
        · right; left; apply Subtype.ext; simp
      · rw [h1]
        cases c
        · right; right; apply Subtype.ext; simp
        · left; apply Subtype.ext; simp
      · rw [h2]
        cases c
        · right; left; apply Subtype.ext; simp
        · right; right; apply Subtype.ext; simp
  · rintro ρ (rfl | rfl | rfl)
    · exact qutritDensityState_zero_mem_reachableSet 1
    · exact qutritDensityState_one_mem_reachableSet 1
    · exact qutritDensityState_two_mem_reachableSet 1

/-- At `n = 1`, the composition `A ∘ B₁ ∘ A` maps any matrix `ρ` to `(trace ρ) • |e₂⟩⟨e₂|`. -/
theorem channelA_channelBn_one_channelA (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    channelA (channelBn 1 (channelA ρ)) = ρ.trace • qutritBasisState 1 := by
  have hθ : thetaN 1 = Real.pi / 2 := by simp [thetaN_def]
  have htr : ρ.trace = ρ 0 0 + ρ 1 1 + ρ 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three, add_assoc]
  ext i j
  rw [channelA_apply_entry, htr]
  simp only [channelBn_apply, matrixBn_def, hθ, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, rotMatrixB_apply, realRotMatrixB_apply,
    Real.cos_pi_div_two, Real.sin_pi_div_two, channelA_apply_entry, Matrix.smul_apply,
    qutritBasisState_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [add_right_comm (ρ 0 0) (ρ 2 2) (ρ 1 1)]

/-- At `n = 1`, the word `A B A` drives every qutrit density matrix in `𝓜_1` to `|e₂⟩⟨e₂|`. -/
@[simp]
theorem evalFrom_qutritDA_one_wordABA (ρ : QutritDensityMatrix) :
    (qutritDA 1).evalFrom ρ wordABA = qutritDensityState 1 := by
  apply Subtype.ext
  rw [wordABA_def]
  simp only [DFA.evalFrom, List.foldl, qutritDA_step, coe_qutritStep, letterChannel_letterA,
    letterChannel_letterB, coe_qutritDensityState]
  rw [channelA_channelBn_one_channelA, ρ.2.trace, one_smul]

/-- At `n = 1`, the word `A B A` drives every state of `𝓜_1'` to `|e₂⟩⟨e₂|`. -/
@[simp]
theorem evalFrom_qutritSubDA_one_wordABA (q : ReachableState 1) :
    (qutritSubDA 1).evalFrom q wordABA = reachableBasisState 1 1 := by
  apply Subtype.ext
  rw [coe_evalFrom_qutritSubDA, evalFrom_qutritDA_one_wordABA, coe_reachableBasisState]

/-- The word `A B A` is synchronizing in `𝓜_1` (`qutritDA 1`). -/
theorem isSynchronizingWord_qutritDA_wordABA_one :
    (qutritDA 1).IsSynchronizingWord wordABA :=
  isSynchronizingWord_of_forall_evalFrom_eq (qutritDensityState 1) evalFrom_qutritDA_one_wordABA

/-- The word `A B A` is synchronizing in `𝓜_1'` (`qutritSubDA 1`). -/
theorem isSynchronizingWord_qutritSubDA_wordABA_one :
    (qutritSubDA 1).IsSynchronizingWord wordABA :=
  isSynchronizingWord_qutritSubDA_of_qutritDA isSynchronizingWord_qutritDA_wordABA_one

/-- No word of length at most `2` is synchronizing in `𝓜_1'` (`qutritSubDA 1`), confirming that
`A B₁ A` has minimal length `3`. -/
theorem not_isSynchronizingWord_qutritSubDA_one_of_length_le_two {w : List QutritLetter}
    (hw : w.length ≤ 2) : ¬ (qutritSubDA 1).IsSynchronizingWord w := by
  rw [isSynchronizingWord_iff_forall_evalFrom_eq]
  intro hsync
  have hpair (i j : Fin 3) :
      (qutritDA 1).evalFrom (qutritDensityState i) w =
        (qutritDA 1).evalFrom (qutritDensityState j) w := by
    have h := congrArg Subtype.val (hsync (reachableBasisState 1 i) (reachableBasisState 1 j))
    simpa only [coe_evalFrom_qutritSubDA, coe_reachableBasisState] using h
  have hne01 : qutritDensityState 0 ≠ qutritDensityState 1 :=
    fun h ↦ absurd (qutritDensityState_injective h) (by decide)
  have hne02 : qutritDensityState 0 ≠ qutritDensityState 2 :=
    fun h ↦ absurd (qutritDensityState_injective h) (by decide)
  have hne12 : qutritDensityState 1 ≠ qutritDensityState 2 :=
    fun h ↦ absurd (qutritDensityState_injective h) (by decide)
  match w with
  | [] => exact hne12 (by simpa using hpair 1 2)
  | [.letterA] =>
    have h := congrArg Subtype.val (hpair 1 2)
    have h' : qutritBasisState 2 = qutritBasisState 1 := by
      simpa [DFA.evalFrom, List.foldl] using h
    exact absurd (qutritBasisState_injective h') (by decide)
  | [.letterB] =>
    have h := congrArg Subtype.val (hpair 1 2)
    have h' : qutritBasisState 0 = qutritBasisState 2 := by
      simpa [DFA.evalFrom, List.foldl] using h
    exact absurd (qutritBasisState_injective h') (by decide)
  | [.letterA, .letterA] =>
    have h := congrArg Subtype.val (hpair 1 2)
    have h' : qutritBasisState 1 = qutritBasisState 2 := by
      simpa [DFA.evalFrom, List.foldl] using h
    exact absurd (qutritBasisState_injective h') (by decide)
  | [.letterA, .letterB] =>
    have h := congrArg Subtype.val (hpair 1 2)
    have h' : qutritBasisState 2 = qutritBasisState 0 := by
      simpa [DFA.evalFrom, List.foldl] using h
    exact absurd (qutritBasisState_injective h') (by decide)
  | [.letterB, .letterA] =>
    have h := congrArg Subtype.val (hpair 0 1)
    have h' : qutritBasisState 2 = qutritBasisState 1 := by
      simpa [DFA.evalFrom, List.foldl] using h
    exact absurd (qutritBasisState_injective h') (by decide)
  | [.letterB, .letterB] =>
    have h := congrArg Subtype.val (hpair 0 1)
    have h' : qutritBasisState 0 = qutritBasisState 1 := by
      simpa [DFA.evalFrom, List.foldl] using h
    exact absurd (qutritBasisState_injective h') (by decide)
  | _ :: _ :: _ :: _ =>
    simp at hw

/-- The minimal synchronizing word length (`resetThreshold`) of `𝓜_1'` is `3`. -/
theorem resetThreshold_qutritSubDA_one : (qutritSubDA 1).resetThreshold = 3 := by
  have hle : (qutritSubDA 1).resetThreshold ≤ 3 := by
    simpa [wordABA_def] using
      resetThreshold_le_of_isSynchronizingWord isSynchronizingWord_qutritSubDA_wordABA_one
  have hlt : 2 < (qutritSubDA 1).resetThreshold :=
    lt_resetThreshold_of_forall_not_isSynchronizingWord
      (DFA.isSynchronizing_iff.mpr ⟨wordABA, isSynchronizingWord_qutritSubDA_wordABA_one⟩)
      fun _ hw ↦ not_isSynchronizingWord_qutritSubDA_one_of_length_le_two hw
  omega

/-- The minimal synchronizing word length (`resetThreshold`) of `𝓜_1` is `3`. -/
theorem resetThreshold_qutritDA_one : (qutritDA 1).resetThreshold = 3 := by
  have hle : (qutritDA 1).resetThreshold ≤ 3 := by
    simpa [wordABA_def] using
      resetThreshold_le_of_isSynchronizingWord isSynchronizingWord_qutritDA_wordABA_one
  have hlt : 2 < (qutritDA 1).resetThreshold :=
    lt_resetThreshold_of_forall_not_isSynchronizingWord
      (DFA.isSynchronizing_iff.mpr ⟨wordABA, isSynchronizingWord_qutritDA_wordABA_one⟩)
      fun _ hw hsync ↦ not_isSynchronizingWord_qutritSubDA_one_of_length_le_two hw
        (isSynchronizingWord_qutritSubDA_of_qutritDA hsync)
  omega

end BaseCaseM1

end Papers.arxiv_2603_00861
