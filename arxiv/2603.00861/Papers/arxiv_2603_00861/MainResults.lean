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

public import Papers.arxiv_2603_00861.TraceDistance

/-!
# Iterated Perturbation Bounds, Unbounded Minimal Synchronizing Words, and `𝓜_n` Synchronizers

This module formalizes the remaining results of Section 3 (Main results, Lemmas 9–10, Theorem 11,
Lemma 12), the infinitude of `𝓜_2'` (Section 2, line 154), and Figure 1 of
Bjørn Kjos-Hanssen and Swarnalakshmi Lakshmanan, *Unbounded length minimal synchronizing words
for quantum channels over qutrits* (`arXiv:2603.00861v1`), lines 288–454:

1. **Lemma 9 (`\label{oct30}`, Iterated perturbation bound)**: if `D_tr(B(ρ), ρ) ≤ δ` for all
   states `ρ`, then for every integer `s ≥ 0` and all `ρ`, `D_tr(B^s(ρ), ρ) ≤ s · δ`
   (`traceDist_iterate_le_mul`, `traceDist_iterate_quantumChannel_le_mul`).
2. **Lemma 10 (`\label{six}`, Alternating block product bound)**: if `D_tr(B(ρ), ρ) ≤ δ` for all
   states `ρ`, then for any alternating product `∏_{i=1}^t A^{a_i} B^{b_i}`,
   `D_tr((∏_{i=1}^t A^{a_i} B^{b_i}) ρ, A^{∑_i a_i} ρ) ≤ δ ∑_i b_i`
   (`traceDist_evalAlternatingBlocks_le`, `traceDist_evalAlternatingBlocks_ofFn_le`),
   and consequently for any word `w ∈ {A, B_n}^*`,
   `D_tr(w(ρ), A^{|w|_A}(ρ)) ≤ δ · |w|_B ≤ δ · length(w)`
   (`traceDist_evalFrom_qutritDA_le`, `traceDist_evalFrom_qutritDA_le_mul_length`).
3. **Theorem 11 (`\label{mainthm}`, Arbitrary lower bound on synchronizing word length)**: for each
   `l : ℕ`, there exists `n : ℕ` (`0 < n`) such that neither `𝓜_n` (`qutritDA n`) nor `𝓜_n'`
   (`qutritSubDA n`) has a synchronizing word of length at most `l` over `{A, B_n}`
   (`not_isSynchronizingWord_qutritDA_of_thetaN_le`,
   `not_isSynchronizingWord_qutritSubDA_of_thetaN_le`,
   `exists_no_synchronizingWord_le_length`).
4. **Lemma 12 (Explicit synchronizing word `A B_n^n A`)**: for every positive integer `n`,
   `B_n^n = B_1`, and the word `A B_n^n A` (`syncWord n`, of length `n + 2`) is synchronizing in
   both `𝓜_n` and `𝓜_n'` and maps every state to `|e₂⟩⟨e₂|`
   (`iterate_channelBn_self`, `evalFrom_qutritDA_syncWord`, `evalFrom_qutritSubDA_syncWord`,
   `isSynchronizingWord_qutritDA_syncWord`, `isSynchronizingWord_qutritSubDA_syncWord`), yielding
   the combined headline theorem `exists_qutritDA_synchronizing_not_le_length` and the
   `DFA.resetThreshold` unboundedness theorem `exists_qutritDA_resetThreshold_gt`.
5. **Infinitude of `𝓜_2'` and Figure 1**: `Infinite (ReachableState 2)`
   (`infinite_reachableState_two`) and explicit transition identities in `𝓜_2'` (`n = 2`,
   `θ_2 = π / 4`), together with `not_isSynchronizingWord_qutritDA_two_wordABA`.

## Main declarations

- `Papers.arxiv_2603_00861.traceDist_iterate_le_mul`,
  `Papers.arxiv_2603_00861.traceDist_iterate_quantumChannel_le_mul`.
- `Papers.arxiv_2603_00861.evalAlternatingBlocks`,
  `Papers.arxiv_2603_00861.traceDist_evalAlternatingBlocks_le`,
  `Papers.arxiv_2603_00861.traceDist_evalAlternatingBlocks_ofFn_le`,
  `Papers.arxiv_2603_00861.traceDist_evalFrom_qutritDA_le`,
  `Papers.arxiv_2603_00861.traceDist_evalFrom_qutritDA_le_mul_length`.
- `Papers.arxiv_2603_00861.not_isSynchronizingWord_qutritDA_of_thetaN_le`,
  `Papers.arxiv_2603_00861.not_isSynchronizingWord_qutritSubDA_of_thetaN_le`,
  `Papers.arxiv_2603_00861.exists_no_synchronizingWord_le_length`.
- `Papers.arxiv_2603_00861.realRotMatrixB_mul`, `Papers.arxiv_2603_00861.rotMatrixB_mul`,
  `Papers.arxiv_2603_00861.iterate_channelB`, `Papers.arxiv_2603_00861.iterate_channelBn_self`,
  `Papers.arxiv_2603_00861.evalFrom_qutritDA_syncWord`,
  `Papers.arxiv_2603_00861.isSynchronizingWord_qutritDA_syncWord`,
  `Papers.arxiv_2603_00861.isSynchronizingWord_qutritSubDA_syncWord`,
  `Papers.arxiv_2603_00861.resetThreshold_qutritDA_le`,
  `Papers.arxiv_2603_00861.resetThreshold_qutritSubDA_le`,
  `Papers.arxiv_2603_00861.exists_qutritDA_synchronizing_not_le_length`,
  `Papers.arxiv_2603_00861.exists_qutritDA_resetThreshold_gt`.
- `Papers.arxiv_2603_00861.infinite_reachableState_two`,
  `Papers.arxiv_2603_00861.not_isSynchronizingWord_qutritDA_two_wordABA`.

## Source correspondence

- `conference_101719.tex`, lines 288–300 (Lemma 9): `traceDist_iterate_le_mul`,
  `traceDist_iterate_quantumChannel_le_mul`.
- `conference_101719.tex`, lines 301–320 (Lemma 10): `evalAlternatingBlocks`,
  `traceDist_evalAlternatingBlocks_le`,
  `traceDist_evalAlternatingBlocks_ofFn_le`, `traceDist_evalFrom_qutritDA_le`.
- `conference_101719.tex`, lines 323–357 (Theorem 11):
  `not_isSynchronizingWord_qutritDA_of_thetaN_le`,
  `not_isSynchronizingWord_qutritSubDA_of_thetaN_le`,
  `exists_no_synchronizingWord_le_length`.
- `conference_101719.tex`, lines 360–367 (Lemma 12) and
  lines 86–90: `iterate_channelBn_self`, `evalFrom_qutritDA_syncWord`,
  `isSynchronizingWord_qutritDA_syncWord`, `isSynchronizingWord_qutritSubDA_syncWord`,
  `exists_qutritDA_synchronizing_not_le_length`, `exists_qutritDA_resetThreshold_gt`.
- `conference_101719.tex`, line 154 and lines 370–454 (infinitude
  of `𝓜_2'` and Figure 1): `infinite_reachableState_two`, `fig1StatePlus`,
  `fig1StateMinus`, `fig1StateMixed23`, `channelBn_two_qutritBasisState_zero`,
  `channelBn_two_fig1StatePlus`, `channelBn_two_qutritBasisState_one`,
  `channelBn_two_fig1StateMinus`, `channelA_fig1StatePlus`, `channelA_fig1StateMinus`,
  `not_isSynchronizingWord_qutritDA_two_wordABA`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_00861

open Complex Matrix
open scoped Matrix ComplexOrder

/-! ### 1. Lemma 9: Iterated perturbation bound -/

section IteratedPerturbation

variable {n : Type*} [Fintype n]

/-- Iterating a quantum channel `Φ` `s` times preserves the set of density matrices. -/
theorem isDensityMatrix_iterate {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (s : ℕ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    ((⇑Φ)^[s] ρ).IsDensityMatrix := by
  induction s with
  | zero => simpa using hρ
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact hΦ.isDensityMatrix ih

/-- **Lemma 9 (`\label{oct30}`, `conference_101719.tex:288-300`)** for a general self-map
`B : Matrix n n ℂ → Matrix n n ℂ`: if `D_tr(B(ρ), ρ) ≤ δ` for all `ρ`, then for all integers
`s ≥ 0` and all `ρ`, `D_tr(B^s(ρ), ρ) ≤ s · δ`. -/
theorem traceDist_iterate_le_mul [DecidableEq n] {B : Matrix n n ℂ → Matrix n n ℂ} {δ : ℝ}
    (hB : ∀ ρ : Matrix n n ℂ, Matrix.traceDist (B ρ) ρ ≤ δ) (s : ℕ) (ρ : Matrix n n ℂ) :
    Matrix.traceDist (B^[s] ρ) ρ ≤ (s : ℝ) * δ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
    calc Matrix.traceDist (B (B^[s] ρ)) ρ
        ≤ Matrix.traceDist (B (B^[s] ρ)) (B^[s] ρ) + Matrix.traceDist (B^[s] ρ) ρ :=
          Matrix.traceDist_triangle _ _ _
      _ ≤ δ + (s : ℝ) * δ := add_le_add (hB (B^[s] ρ)) ih
      _ = ((s : ℝ) + 1) * δ := by ring

/-- **Lemma 9 (`\label{oct30}`, `conference_101719.tex:288-300`)** for a quantum channel `B` on
density matrices: if `D_tr(B(ρ), ρ) ≤ δ` for all density matrices `ρ`, then for all integers
`s ≥ 0` and every density matrix `ρ`, `D_tr(B^s(ρ), ρ) ≤ s · δ`. -/
theorem traceDist_iterate_quantumChannel_le_mul [DecidableEq n]
    {B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hBch : Matrix.IsQuantumChannel B) {δ : ℝ}
    (hB : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → Matrix.traceDist (B ρ) ρ ≤ δ)
    (s : ℕ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.traceDist ((⇑B)^[s] ρ) ρ ≤ (s : ℝ) * δ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
    calc Matrix.traceDist (B ((⇑B)^[s] ρ)) ρ
        ≤ Matrix.traceDist (B ((⇑B)^[s] ρ)) ((⇑B)^[s] ρ) + Matrix.traceDist ((⇑B)^[s] ρ) ρ :=
          Matrix.traceDist_triangle _ _ _
      _ ≤ δ + (s : ℝ) * δ := add_le_add (hB _ (isDensityMatrix_iterate hBch s hρ)) ih
      _ = ((s : ℝ) + 1) * δ := by ring

end IteratedPerturbation

/-! ### 2. Lemma 10: Alternating block product perturbation bound -/

section AlternatingProduct

variable {n : Type*}

/-- The alternating operator product `(∏_{i=1}^t A^{a_i} B^{b_i}) ρ` associated to a list of
exponent pairs `[(a₁, b₁), …, (a_t, b_t)]`. -/
def evalAlternatingBlocks (A B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    List (ℕ × ℕ) → Matrix n n ℂ → Matrix n n ℂ
  | [], ρ => ρ
  | (a, b) :: rest, ρ => (⇑A)^[a] ((⇑B)^[b] (evalAlternatingBlocks A B rest ρ))

/-- Evaluating `evalAlternatingBlocks A B` on the empty block list `[]` returns `ρ`. -/
@[simp, grind =]
theorem evalAlternatingBlocks_nil (A B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    evalAlternatingBlocks A B [] ρ = ρ := by rfl

/-- Evaluating `evalAlternatingBlocks A B` on `(a, b) :: rest` applies `A^a ∘ B^b` to the result on
`rest`. -/
@[simp, grind =]
theorem evalAlternatingBlocks_cons (A B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (a b : ℕ)
    (rest : List (ℕ × ℕ)) (ρ : Matrix n n ℂ) :
    evalAlternatingBlocks A B ((a, b) :: rest) ρ =
      (⇑A)^[a] ((⇑B)^[b] (evalAlternatingBlocks A B rest ρ)) := by rfl

variable [Fintype n]

/-- `evalAlternatingBlocks A B blocks` preserves density matrices. -/
theorem isDensityMatrix_evalAlternatingBlocks {A B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hA : Matrix.IsQuantumChannel A) (hB : Matrix.IsQuantumChannel B)
    (blocks : List (ℕ × ℕ)) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    (evalAlternatingBlocks A B blocks ρ).IsDensityMatrix := by
  induction blocks with
  | nil => exact hρ
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rw [evalAlternatingBlocks_cons]
    exact isDensityMatrix_iterate hA a (isDensityMatrix_iterate hB b ih)

/-- **Lemma 10 (`\label{six}`, `conference_101719.tex:301-320`)** in list form: if
`D_tr(B(σ), σ) ≤ δ` for all density matrices `σ`, then for any list of exponent pairs
`blocks = [(a₁, b₁), …, (a_t, b_t)]` and any density matrix `ρ`,
`D_tr((∏_{i=1}^t A^{a_i} B^{b_i}) ρ, A^{∑_i a_i} ρ) ≤ δ ∑_i b_i`. -/
theorem traceDist_evalAlternatingBlocks_le [DecidableEq n]
    {A B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hA : Matrix.IsQuantumChannel A)
    (hBch : Matrix.IsQuantumChannel B) {δ : ℝ}
    (hB : ∀ σ : Matrix n n ℂ, σ.IsDensityMatrix → Matrix.traceDist (B σ) σ ≤ δ)
    (blocks : List (ℕ × ℕ)) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.traceDist (evalAlternatingBlocks A B blocks ρ)
      ((⇑A)^[(blocks.map Prod.fst).sum] ρ) ≤
      δ * (((blocks.map Prod.snd).sum : ℕ) : ℝ) := by
  induction blocks with
  | nil => simp
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [evalAlternatingBlocks_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [Function.iterate_add_apply]
    let σ := evalAlternatingBlocks A B rest ρ
    have hσ : σ.IsDensityMatrix := isDensityMatrix_evalAlternatingBlocks hA hBch rest hρ
    let τ := (⇑A)^[(rest.map Prod.fst).sum] ρ
    have hτ : τ.IsDensityMatrix := isDensityMatrix_iterate hA (rest.map Prod.fst).sum hρ
    have hBσ : ((⇑B)^[b] σ).IsDensityMatrix := isDensityMatrix_iterate hBch b hσ
    calc Matrix.traceDist ((⇑A)^[a] ((⇑B)^[b] σ)) ((⇑A)^[a] τ)
        ≤ Matrix.traceDist ((⇑A)^[a] ((⇑B)^[b] σ)) ((⇑A)^[a] σ) +
            Matrix.traceDist ((⇑A)^[a] σ) ((⇑A)^[a] τ) :=
          Matrix.traceDist_triangle _ _ _
      _ ≤ Matrix.traceDist ((⇑B)^[b] σ) σ + Matrix.traceDist σ τ :=
          add_le_add
            (traceDist_iterate_map_le_of_isQuantumChannel hA a hBσ.isHermitian hσ.isHermitian)
            (traceDist_iterate_map_le_of_isQuantumChannel hA a hσ.isHermitian hτ.isHermitian)
      _ ≤ (b : ℝ) * δ + δ * (((rest.map Prod.snd).sum : ℕ) : ℝ) :=
          add_le_add (traceDist_iterate_quantumChannel_le_mul hBch hB b hσ) ih
      _ = δ * ((b : ℝ) + (((rest.map Prod.snd).sum : ℕ) : ℝ)) := by ring

/-- **Lemma 10 (`\label{six}`, `conference_101719.tex:301-320`)** in `Fin t`-indexed family form:
if `D_tr(B(σ), σ) ≤ δ` for all density matrices `σ`, then for any `t : ℕ`, `a b : Fin t → ℕ`, and
any density matrix `ρ`,
`D_tr((∏_{i=1}^t A^{a_i} B^{b_i}) ρ, A^{∑_i a_i} ρ) ≤ δ ∑_i b_i`. -/
theorem traceDist_evalAlternatingBlocks_ofFn_le [DecidableEq n]
    {A B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hA : Matrix.IsQuantumChannel A)
    (hBch : Matrix.IsQuantumChannel B) {δ : ℝ}
    (hB : ∀ σ : Matrix n n ℂ, σ.IsDensityMatrix → Matrix.traceDist (B σ) σ ≤ δ)
    {t : ℕ} (a b : Fin t → ℕ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.traceDist (evalAlternatingBlocks A B (List.ofFn fun i : Fin t ↦ (a i, b i)) ρ)
      ((⇑A)^[∑ i : Fin t, a i] ρ) ≤
      δ * ∑ i : Fin t, (b i : ℝ) := by
  have hfst : ((List.ofFn fun i : Fin t ↦ (a i, b i)).map Prod.fst).sum = ∑ i : Fin t, a i := by
    rw [List.map_ofFn, Function.comp_def, List.sum_ofFn]
  have hsnd : (((List.ofFn fun i : Fin t ↦ (a i, b i)).map Prod.snd).sum : ℝ) =
      ∑ i : Fin t, (b i : ℝ) := by
    rw [List.map_ofFn, Function.comp_def, List.sum_ofFn, Nat.cast_sum]
  rw [← hfst, ← hsnd]
  exact traceDist_evalAlternatingBlocks_le hA hBch hB (List.ofFn fun i : Fin t ↦ (a i, b i)) hρ

/-- Encoding a single letter `c : QutritLetter` as a one-letter exponent pair `(a, b) ∈ {(1, 0),
(0, 1)}`. -/
def letterToBlock : QutritLetter → ℕ × ℕ
  | .letterA => (1, 0)
  | .letterB => (0, 1)

/-- Evaluation of `letterToBlock` on `letterA`. -/
@[simp, grind =]
theorem letterToBlock_letterA : letterToBlock .letterA = (1, 0) := by rfl

/-- Evaluation of `letterToBlock` on `letterB`. -/
@[simp, grind =]
theorem letterToBlock_letterB : letterToBlock .letterB = (0, 1) := by rfl

/-- Encoding a word `w : List QutritLetter` as a list of alternating exponent blocks. Since
`DFA.evalFrom` folds letters from left to right while operator products apply from right to left,
`wordToBlocks w` reverses `w` and maps each letter via `letterToBlock`. -/
def wordToBlocks (w : List QutritLetter) : List (ℕ × ℕ) :=
  w.reverse.map letterToBlock

/-- Definitional unfolding of `wordToBlocks`. -/
theorem wordToBlocks_def (w : List QutritLetter) :
    wordToBlocks w = w.reverse.map letterToBlock := by rfl

/-- Evaluating a word `w` in `qutritDA n` agrees with `evalAlternatingBlocks channelA (channelBn n)`
on `wordToBlocks w`. -/
theorem coe_evalFrom_qutritDA_eq_evalAlternatingBlocks (n : ℕ) (ρ : QutritDensityMatrix)
    (w : List QutritLetter) :
    ((qutritDA n).evalFrom ρ w : Matrix (Fin 3) (Fin 3) ℂ) =
      evalAlternatingBlocks channelA (channelBn n) (wordToBlocks w) ρ.1 := by
  induction w using List.reverseRecOn with
  | nil => simp [wordToBlocks_def]
  | append_singleton w c ih =>
    have hrev : wordToBlocks (w ++ [c]) = letterToBlock c :: wordToBlocks w := by
      simp [wordToBlocks_def]
    rw [DFA.evalFrom_append_singleton, qutritDA_step, coe_qutritStep, hrev, ih]
    cases c <;> simp

/-- The sum of the `A`-exponents in `wordToBlocks w` equals `w.count .letterA`. -/
@[simp]
theorem sum_fst_wordToBlocks (w : List QutritLetter) :
    ((wordToBlocks w).map Prod.fst).sum = w.count .letterA := by
  induction w with
  | nil => simp [wordToBlocks_def]
  | cons c w ih =>
    have hcons : wordToBlocks (c :: w) = wordToBlocks w ++ [letterToBlock c] := by
      simp [wordToBlocks_def]
    rw [hcons, List.map_append, List.sum_append, ih]
    cases c <;> simp

/-- The sum of the `B`-exponents in `wordToBlocks w` equals `w.count .letterB`. -/
@[simp]
theorem sum_snd_wordToBlocks (w : List QutritLetter) :
    ((wordToBlocks w).map Prod.snd).sum = w.count .letterB := by
  induction w with
  | nil => simp [wordToBlocks_def]
  | cons c w ih =>
    have hcons : wordToBlocks (c :: w) = wordToBlocks w ++ [letterToBlock c] := by
      simp [wordToBlocks_def]
    rw [hcons, List.map_append, List.sum_append, ih]
    cases c <;> simp

/-- For every word `w : List QutritLetter`, `w.count .letterB ≤ w.length`. -/
theorem count_letterB_le_length (w : List QutritLetter) :
    w.count .letterB ≤ w.length := List.count_le_length

/-- **Lemma 10** applied to any word `w : List QutritLetter` in `𝓜_n`: if
`D_tr(B_n(σ), σ) ≤ δ` for all qutrit density matrices `σ`, then
`D_tr(w(ρ), A^{|w|_A}(ρ)) ≤ δ · |w|_B`. -/
theorem traceDist_evalFrom_qutritDA_le {n : ℕ} {δ : ℝ}
    (hB : ∀ σ : Matrix (Fin 3) (Fin 3) ℂ, σ.IsDensityMatrix →
      Matrix.traceDist (channelBn n σ) σ ≤ δ)
    (ρ : QutritDensityMatrix) (w : List QutritLetter) :
    Matrix.traceDist ((qutritDA n).evalFrom ρ w).1 ((⇑channelA)^[w.count .letterA] ρ.1) ≤
      δ * (w.count .letterB : ℝ) := by
  rw [coe_evalFrom_qutritDA_eq_evalAlternatingBlocks, ← sum_fst_wordToBlocks w,
    ← sum_snd_wordToBlocks w]
  exact traceDist_evalAlternatingBlocks_le isQuantumChannel_channelA
    (isQuantumChannel_channelBn n) hB (wordToBlocks w) ρ.2

/-- Word-length corollary of Lemma 10: if `0 ≤ δ` and `D_tr(B_n(σ), σ) ≤ δ` for all qutrit density
matrices `σ`, then for any word `w : List QutritLetter`,
`D_tr(w(ρ), A^{|w|_A}(ρ)) ≤ δ · length(w)`. -/
theorem traceDist_evalFrom_qutritDA_le_mul_length {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ σ : Matrix (Fin 3) (Fin 3) ℂ, σ.IsDensityMatrix →
      Matrix.traceDist (channelBn n σ) σ ≤ δ)
    (ρ : QutritDensityMatrix) (w : List QutritLetter) :
    Matrix.traceDist ((qutritDA n).evalFrom ρ w).1 ((⇑channelA)^[w.count .letterA] ρ.1) ≤
      δ * (w.length : ℝ) :=
  (traceDist_evalFrom_qutritDA_le hB ρ w).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (count_letterB_le_length w)) hδ)

end AlternatingProduct

/-! ### 3. Theorem 11: No synchronizing word of length at most `l` -/

section MainTheorem

/-- Quantitative obstruction from the proof of Theorem 11 (`conference_101719.tex:330-356`):
if `|θ_n| ≤ 2 / 9` and `(4 |θ_n|) · l < 1 / 2`, then no word `w` of length `w.length ≤ l` can
drive `|e₂⟩⟨e₂|` and `|e₃⟩⟨e₃|` to the same state in `𝓜_n`. -/
theorem evalFrom_qutritDA_one_ne_two_of_thetaN_le {n l : ℕ}
    (hθ_bound : |thetaN n| ≤ 2 / 9) (hθ_small : 4 * |thetaN n| * (l : ℝ) < 1 / 2)
    {w : List QutritLetter} (hw : w.length ≤ l) :
    (qutritDA n).evalFrom (qutritDensityState 1) w ≠
      (qutritDA n).evalFrom (qutritDensityState 2) w := by
  intro heq
  let δ : ℝ := 4 * |thetaN n|
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hB : ∀ σ : Matrix (Fin 3) (Fin 3) ℂ, σ.IsDensityMatrix →
      Matrix.traceDist (channelBn n σ) σ ≤ δ :=
    fun _ hσ ↦ traceDist_channelBn_le_four_mul hθ_bound hσ
  let j : ℕ := w.count .letterA
  have h1 : Matrix.traceDist ((qutritDA n).evalFrom (qutritDensityState 1) w).1
      ((⇑channelA)^[j] (qutritBasisState 1)) ≤ δ * (l : ℝ) := by
    simpa only [coe_qutritDensityState] using
      (traceDist_evalFrom_qutritDA_le_mul_length hδ_nonneg hB (qutritDensityState 1) w).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hδ_nonneg)
  have h2 : Matrix.traceDist ((qutritDA n).evalFrom (qutritDensityState 2) w).1
      ((⇑channelA)^[j] (qutritBasisState 2)) ≤ δ * (l : ℝ) := by
    simpa only [coe_qutritDensityState] using
      (traceDist_evalFrom_qutritDA_le_mul_length hδ_nonneg hB (qutritDensityState 2) w).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hδ_nonneg)
  have hdist_one : Matrix.traceDist ((⇑channelA)^[j] (qutritBasisState 1))
      ((⇑channelA)^[j] (qutritBasisState 2)) = 1 :=
    traceDist_iterate_channelA_qutritBasisState_one_two j
  have htri : (1 : ℝ) ≤ δ * (l : ℝ) + δ * (l : ℝ) := by
    calc (1 : ℝ)
        = Matrix.traceDist ((⇑channelA)^[j] (qutritBasisState 1))
            ((⇑channelA)^[j] (qutritBasisState 2)) := hdist_one.symm
      _ ≤ Matrix.traceDist ((⇑channelA)^[j] (qutritBasisState 1))
            ((qutritDA n).evalFrom (qutritDensityState 1) w).1 +
          Matrix.traceDist ((qutritDA n).evalFrom (qutritDensityState 1) w).1
            ((⇑channelA)^[j] (qutritBasisState 2)) :=
          Matrix.traceDist_triangle _ _ _
      _ = Matrix.traceDist ((qutritDA n).evalFrom (qutritDensityState 1) w).1
            ((⇑channelA)^[j] (qutritBasisState 1)) +
          Matrix.traceDist ((qutritDA n).evalFrom (qutritDensityState 2) w).1
            ((⇑channelA)^[j] (qutritBasisState 2)) := by
          rw [Matrix.traceDist_comm, heq]
      _ ≤ δ * (l : ℝ) + δ * (l : ℝ) := add_le_add h1 h2
  linarith

/-- If `|thetaN n| ≤ 2 / 9` and `4 |thetaN n| · l < 1 / 2`, then `𝓜_n` (`qutritDA n`) has no
synchronizing word of length at most `l`. -/
theorem not_isSynchronizingWord_qutritDA_of_thetaN_le {n l : ℕ}
    (hθ_bound : |thetaN n| ≤ 2 / 9) (hθ_small : 4 * |thetaN n| * (l : ℝ) < 1 / 2)
    {w : List QutritLetter} (hw : w.length ≤ l) :
    ¬ (qutritDA n).IsSynchronizingWord w := by
  rw [isSynchronizingWord_iff_forall_evalFrom_eq]
  intro hsync
  exact evalFrom_qutritDA_one_ne_two_of_thetaN_le hθ_bound hθ_small hw
    (hsync (qutritDensityState 1) (qutritDensityState 2))

/-- If `|thetaN n| ≤ 2 / 9` and `4 |thetaN n| · l < 1 / 2`, then the reachable subautomaton `𝓜_n'`
(`qutritSubDA n`) has no synchronizing word of length at most `l`. -/
theorem not_isSynchronizingWord_qutritSubDA_of_thetaN_le {n l : ℕ}
    (hθ_bound : |thetaN n| ≤ 2 / 9) (hθ_small : 4 * |thetaN n| * (l : ℝ) < 1 / 2)
    {w : List QutritLetter} (hw : w.length ≤ l) :
    ¬ (qutritSubDA n).IsSynchronizingWord w := by
  rw [isSynchronizingWord_iff_forall_evalFrom_eq]
  intro hsync
  have h12 := congrArg Subtype.val (hsync (reachableBasisState n 1) (reachableBasisState n 2))
  simp only [coe_evalFrom_qutritSubDA, coe_reachableBasisState] at h12
  exact evalFrom_qutritDA_one_ne_two_of_thetaN_le hθ_bound hθ_small hw h12

/-- **Theorem 11 (`\label{mainthm}`, `conference_101719.tex:323-357`)**: For each `l : ℕ`, there is
a positive integer `n` such that neither `𝓜_n` (`qutritDA n`) nor `𝓜_n'` (`qutritSubDA n`) has a
synchronizing word of length at most `l` over the alphabet `{A, B_n}`. -/
theorem exists_no_synchronizingWord_le_length (l : ℕ) :
    ∃ n : ℕ, 0 < n ∧
      (∀ w : List QutritLetter, w.length ≤ l → ¬ (qutritDA n).IsSynchronizingWord w) ∧
      (∀ w : List QutritLetter, w.length ≤ l → ¬ (qutritSubDA n).IsSynchronizingWord w) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (6 * Real.pi * ((l : ℝ) + 1))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_real_pos
  have hθ_nonneg : 0 ≤ thetaN n := by
    rw [thetaN_def]
    positivity
  have hθ_abs : |thetaN n| = Real.pi / (2 * (n : ℝ)) := by
    rw [abs_of_nonneg hθ_nonneg, thetaN_def]
  have hθ_le : |thetaN n| ≤ 1 / (12 * ((l : ℝ) + 1)) := by
    rw [hθ_abs, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hθ_bound : |thetaN n| ≤ 2 / 9 := by
    have h12 : 1 / (12 * ((l : ℝ) + 1)) ≤ 2 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hθ_le.trans h12
  have hθ_small : 4 * |thetaN n| * (l : ℝ) < 1 / 2 := by
    have h1 : 4 * |thetaN n| * (l : ℝ) ≤ 4 * (1 / (12 * ((l : ℝ) + 1))) * (l : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg l)
      exact mul_le_mul_of_nonneg_left hθ_le (by norm_num)
    have h2 : 4 * (1 / (12 * ((l : ℝ) + 1))) * (l : ℝ) < 1 / 2 := by
      rw [show 4 * (1 / (12 * ((l : ℝ) + 1))) * (l : ℝ) =
          (4 * (l : ℝ)) / (12 * ((l : ℝ) + 1)) by ring,
        div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt h1 h2
  exact ⟨n, hn_pos,
    fun w hw ↦ not_isSynchronizingWord_qutritDA_of_thetaN_le hθ_bound hθ_small hw,
    fun w hw ↦ not_isSynchronizingWord_qutritSubDA_of_thetaN_le hθ_bound hθ_small hw⟩

end MainTheorem

/-! ### 4. Lemma 12: The synchronizing word `A B_n^n A` in `𝓜_n` and `𝓜_n'` -/

section SynchronizingWordABnA

/-- Angle-addition formula for `realRotMatrixB`: `B(α) * B(β) = B(α + β)`. -/
theorem realRotMatrixB_mul (α β : ℝ) :
    realRotMatrixB α * realRotMatrixB β = realRotMatrixB (α + β) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, realRotMatrixB_apply]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Angle-addition formula for `rotMatrixB`: `B(α) * B(β) = B(α + β)`. -/
theorem rotMatrixB_mul (α β : ℝ) :
    rotMatrixB α * rotMatrixB β = rotMatrixB (α + β) := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M i j : ℂ)) (realRotMatrixB_mul α β)
  simp only [rotMatrixB_apply, Matrix.mul_apply, Fin.sum_univ_three] at hij ⊢
  exact_mod_cast hij

/-- Composing `channelB α` and `channelB β` yields `channelB (α + β)`. -/
theorem channelB_apply_channelB (α β : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    channelB α (channelB β ρ) = channelB (α + β) ρ := by
  simp only [channelB_apply, ← rotMatrixB_mul]
  rw [Matrix.conjTranspose_mul]
  noncomm_ring

/-- At `θ = 0`, `realRotMatrixB 0 = 1`. -/
@[simp]
theorem realRotMatrixB_zero : realRotMatrixB 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realRotMatrixB_apply]

/-- At `θ = 0`, `rotMatrixB 0 = 1`. -/
@[simp]
theorem rotMatrixB_zero : rotMatrixB 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrixB_apply, realRotMatrixB_apply]

/-- At `θ = 0`, `channelB 0` is the identity map. -/
@[simp]
theorem channelB_zero_apply (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    channelB 0 ρ = ρ := by
  simp [channelB_apply]

/-- Iterating `channelB θ` `k` times equals `channelB (k · θ)`. -/
theorem iterate_channelB (θ : ℝ) (k : ℕ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    (⇑(channelB θ))^[k] ρ = channelB ((k : ℝ) * θ) ρ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, channelB_apply_channelB]
    congr 2
    push_cast
    ring

/-- For every positive integer `n`, iterating `channelBn n` `n` times yields `channelBn 1`
(independent of `n`, as used in Lemma 12, `conference_101719.tex:366`). -/
theorem iterate_channelBn_self {n : ℕ} (hn : 0 < n) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    (⇑(channelBn n))^[n] ρ = channelBn 1 ρ := by
  rw [channelBn_def, iterate_channelB, channelBn_def]
  congr 2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [thetaN_def, thetaN_def, Nat.cast_one, mul_one]
  field_simp [hn0]

/-- Evaluating `B_n^k` (`List.replicate k .letterB`) in `qutritDA n` applies `(channelBn n)^[k]`. -/
theorem coe_evalFrom_qutritDA_replicate_letterB (n k : ℕ) (ρ : QutritDensityMatrix) :
    ((qutritDA n).evalFrom ρ (List.replicate k .letterB) : Matrix (Fin 3) (Fin 3) ℂ) =
      (⇑(channelBn n))^[k] ρ.1 := by
  induction k generalizing ρ with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom, List.foldl_cons, ← DFA.evalFrom, ih,
      qutritDA_step, coe_qutritStep, letterChannel_letterB, ← Function.iterate_succ_apply]

/-- **Lemma 12 (`conference_101719.tex:360-367`)**: for every positive integer `n`, the word
`A B_n^n A` (`syncWord n`) maps every state `ρ` of `𝓜_n` (`qutritDA n`) to `|e₂⟩⟨e₂|`
(`qutritDensityState 1`). -/
@[simp]
theorem evalFrom_qutritDA_syncWord {n : ℕ} (hn : 0 < n) (ρ : QutritDensityMatrix) :
    (qutritDA n).evalFrom ρ (syncWord n) = qutritDensityState 1 := by
  apply Subtype.ext
  rw [syncWord_def]
  simp only [DFA.evalFrom_of_append, DFA.evalFrom_singleton, qutritDA_step,
    coe_qutritStep, letterChannel_letterA, coe_evalFrom_qutritDA_replicate_letterB,
    iterate_channelBn_self hn, coe_qutritDensityState]
  rw [channelA_channelBn_one_channelA, ρ.2.trace, one_smul]

/-- **Lemma 12 (`conference_101719.tex:360-367`)** on the reachable subautomaton `𝓜_n'`: for every
positive integer `n`, the word `A B_n^n A` maps every state `q` of `𝓜_n'` (`qutritSubDA n`) to
`|e₂⟩⟨e₂|` (`reachableBasisState n 1`). -/
@[simp]
theorem evalFrom_qutritSubDA_syncWord {n : ℕ} (hn : 0 < n) (q : ReachableState n) :
    (qutritSubDA n).evalFrom q (syncWord n) = reachableBasisState n 1 := by
  apply Subtype.ext
  rw [coe_evalFrom_qutritSubDA, evalFrom_qutritDA_syncWord hn, coe_reachableBasisState]

/-- **Lemma 12 (`conference_101719.tex:360-367`)**: for every positive integer `n`, the word
`A B_n^n A` (`syncWord n`) is synchronizing in `𝓜_n` (`qutritDA n`). -/
theorem isSynchronizingWord_qutritDA_syncWord {n : ℕ} (hn : 0 < n) :
    (qutritDA n).IsSynchronizingWord (syncWord n) :=
  isSynchronizingWord_of_forall_evalFrom_eq (qutritDensityState 1) (evalFrom_qutritDA_syncWord hn)

/-- **Lemma 12 (`conference_101719.tex:360-367`)**: for every positive integer `n`, the word
`A B_n^n A` (`syncWord n`) is synchronizing in `𝓜_n'` (`qutritSubDA n`). -/
theorem isSynchronizingWord_qutritSubDA_syncWord {n : ℕ} (hn : 0 < n) :
    (qutritSubDA n).IsSynchronizingWord (syncWord n) :=
  isSynchronizingWord_qutritSubDA_of_qutritDA (isSynchronizingWord_qutritDA_syncWord hn)

/-- For every positive integer `n`, the minimal synchronizing word length of `𝓜_n` is at most
`n + 2`. -/
theorem resetThreshold_qutritDA_le {n : ℕ} (hn : 0 < n) :
    (qutritDA n).resetThreshold ≤ n + 2 := by
  simpa only [length_syncWord] using
    resetThreshold_le_of_isSynchronizingWord (isSynchronizingWord_qutritDA_syncWord hn)

/-- For every positive integer `n`, the minimal synchronizing word length of `𝓜_n'` is at most
`n + 2`. -/
theorem resetThreshold_qutritSubDA_le {n : ℕ} (hn : 0 < n) :
    (qutritSubDA n).resetThreshold ≤ n + 2 := by
  simpa only [length_syncWord] using
    resetThreshold_le_of_isSynchronizingWord (isSynchronizingWord_qutritSubDA_syncWord hn)

/-- Combined main result (`conference_101719.tex:89-90`, Theorem 11 and Lemma 12): for each
`l : ℕ`, there exists a positive integer `n` such that `𝓜_n` (`qutritDA n`) and `𝓜_n'`
(`qutritSubDA n`) both admit a synchronizing word (namely `A B_n^n A`), yet neither has a
synchronizing word of length at most `l`. -/
theorem exists_qutritDA_synchronizing_not_le_length (l : ℕ) :
    ∃ n : ℕ, 0 < n ∧
      (qutritDA n).IsSynchronizing ∧
      (qutritSubDA n).IsSynchronizing ∧
      (∀ w : List QutritLetter, w.length ≤ l → ¬ (qutritDA n).IsSynchronizingWord w) ∧
      (∀ w : List QutritLetter, w.length ≤ l → ¬ (qutritSubDA n).IsSynchronizingWord w) := by
  obtain ⟨n, hn, hDA, hSubDA⟩ := exists_no_synchronizingWord_le_length l
  exact ⟨n, hn,
    DFA.isSynchronizing_iff.mpr ⟨syncWord n, isSynchronizingWord_qutritDA_syncWord hn⟩,
    DFA.isSynchronizing_iff.mpr ⟨syncWord n, isSynchronizingWord_qutritSubDA_syncWord hn⟩,
    hDA, hSubDA⟩

/-- **Unbounded minimal synchronizing word length (`conference_101719.tex:86-90`, Theorem 11 and
Lemma 12)**: for every `l : ℕ`, there exists `n > 0` such that `𝓜_n` and `𝓜_n'` are synchronizing
and both have `DFA.resetThreshold > l`. -/
theorem exists_qutritDA_resetThreshold_gt (l : ℕ) :
    ∃ n : ℕ, 0 < n ∧
      (qutritDA n).IsSynchronizing ∧
      (qutritSubDA n).IsSynchronizing ∧
      l < (qutritDA n).resetThreshold ∧
      l < (qutritSubDA n).resetThreshold := by
  obtain ⟨n, hn, hsync, hsyncSub, hno, hnoSub⟩ := exists_qutritDA_synchronizing_not_le_length l
  exact ⟨n, hn, hsync, hsyncSub,
    lt_resetThreshold_of_forall_not_isSynchronizingWord hsync hno,
    lt_resetThreshold_of_forall_not_isSynchronizingWord hsyncSub hnoSub⟩

end SynchronizingWordABnA

/-! ### 5. Infinitude of `𝓜_2'` and Figure 1 -/

section FigureOneM2

/-- The normalized state `(1 / 2) (|e₁⟩ + |e₂⟩)(⟨e₁| + ⟨e₂|)` corresponding to the matrix
`[[1, 1, 0], [1, 1, 0], [0, 0, 0]]` in Figure 1 (`conference_101719.tex:391-395`). -/
def fig1StatePlus : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (Matrix.single 0 0 1 + Matrix.single 0 1 1 + Matrix.single 1 0 1 + Matrix.single 1 1 1)

/-- The normalized state `(1 / 2) (|e₁⟩ - |e₂⟩)(⟨e₁| - ⟨e₂|)` corresponding to the matrix
`[[1, -1, 0], [-1, 1, 0], [0, 0, 0]]` in Figure 1 (`conference_101719.tex:410-414`). -/
def fig1StateMinus : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (Matrix.single 0 0 1 - Matrix.single 0 1 1 - Matrix.single 1 0 1 + Matrix.single 1 1 1)

/-- The normalized mixed state `(1 / 2) (|e₂⟩⟨e₂| + |e₃⟩⟨e₃|)` corresponding to the matrix
`[[0, 0, 0], [0, 1, 0], [0, 0, 1]]` in Figure 1 (`conference_101719.tex:422-426`). -/
def fig1StateMixed23 : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (qutritBasisState 1 + qutritBasisState 2)

/-- Diagonal mixed state `(1 - t) |e₂⟩⟨e₂| + t |e₃⟩⟨e₃|` appearing along the infinite chain in
`𝓜_2'` (`conference_101719.tex:154`, Figure 1). -/
def fig1DiagState (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 - t : ℝ) : ℂ) • qutritBasisState 1 + (t : ℂ) • qutritBasisState 2

/-- Entrywise evaluation of `fig1DiagState t`. -/
@[simp]
theorem fig1DiagState_apply (t : ℝ) (i j : Fin 3) :
    fig1DiagState t i j =
      (if i = 1 ∧ j = 1 then ((1 - t : ℝ) : ℂ) else 0) +
      (if i = 2 ∧ j = 2 then (t : ℂ) else 0) := by
  simp [fig1DiagState, qutritBasisState_apply]

private lemma thetaN_two : thetaN 2 = Real.pi / 4 := by
  rw [thetaN_def]
  norm_num

private lemma cplx_sqrt_two_div_two_mul_self :
    ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = 2⁻¹ := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 4 := by ring
    _ = 2 / 4 := by rw [h2]
    _ = 2⁻¹ := by norm_num

/-- Figure 1 transition `|e₁⟩⟨e₁| →_{B_2} fig1StatePlus` (`conference_101719.tex:391-402`). -/
theorem channelBn_two_qutritBasisState_zero :
    channelBn 2 (qutritBasisState 0) = fig1StatePlus := by
  ext i j
  rw [channelBn_apply, matrixBn_def, thetaN_two]
  simp only [fig1StatePlus, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, rotMatrixB_apply, realRotMatrixB_apply, qutritBasisState_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [cplx_sqrt_two_div_two_mul_self]

/-- Figure 1 transition `fig1StatePlus →_{B_2} |e₂⟩⟨e₂|` (`conference_101719.tex:395-404`). -/
theorem channelBn_two_fig1StatePlus :
    channelBn 2 fig1StatePlus = qutritBasisState 1 := by
  rw [← channelBn_two_qutritBasisState_zero]
  have h2 := iterate_channelBn_self (by decide : 0 < 2) (qutritBasisState 0)
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    channelBn_one_qutritBasisState_zero] using h2

/-- Figure 1 transition `|e₂⟩⟨e₂| →_{B_2} fig1StateMinus` (`conference_101719.tex:404-414`). -/
theorem channelBn_two_qutritBasisState_one :
    channelBn 2 (qutritBasisState 1) = fig1StateMinus := by
  ext i j
  rw [channelBn_apply, matrixBn_def, thetaN_two]
  simp only [fig1StateMinus, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, rotMatrixB_apply, realRotMatrixB_apply, qutritBasisState_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [cplx_sqrt_two_div_two_mul_self]

/-- Figure 1 transition `fig1StateMinus →_{B_2} |e₁⟩⟨e₁|` (`conference_101719.tex:410-414`). -/
theorem channelBn_two_fig1StateMinus :
    channelBn 2 fig1StateMinus = qutritBasisState 0 := by
  rw [← channelBn_two_qutritBasisState_one]
  have h2 := iterate_channelBn_self (by decide : 0 < 2) (qutritBasisState 1)
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    channelBn_one_qutritBasisState_one] using h2

/-- Figure 1 transition `fig1StatePlus →_A fig1StateMixed23` (`conference_101719.tex:395, 422`). -/
theorem channelA_fig1StatePlus :
    channelA fig1StatePlus = fig1StateMixed23 := by
  ext i j
  rw [channelA_apply_entry]
  simp only [fig1StatePlus, fig1StateMixed23, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single, Matrix.of_apply, qutritBasisState_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp

/-- Figure 1 transition `fig1StateMinus →_A fig1StateMixed23` (`conference_101719.tex:414, 422`). -/
theorem channelA_fig1StateMinus :
    channelA fig1StateMinus = fig1StateMixed23 := by
  ext i j
  rw [channelA_apply_entry]
  simp only [fig1StateMinus, fig1StateMixed23, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.single, Matrix.of_apply, qutritBasisState_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp

/-- Applying `B_2` followed by `A` sends `fig1DiagState t` to `fig1DiagState ((1 - t) / 2)`. -/
theorem channelA_channelBn_two_fig1DiagState (t : ℝ) :
    channelA (channelBn 2 (fig1DiagState t)) = fig1DiagState ((1 - t) / 2) := by
  have hprod :
      ((Real.sqrt 2 : ℂ) / 2) * (1 - (t : ℂ)) * ((Real.sqrt 2 : ℂ) / 2) = (1 - (t : ℂ)) / 2 := by
    calc ((Real.sqrt 2 : ℂ) / 2) * (1 - (t : ℂ)) * ((Real.sqrt 2 : ℂ) / 2)
        = (1 - (t : ℂ)) * (((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2)) := by ring
      _ = (1 - (t : ℂ)) * 2⁻¹ := by rw [cplx_sqrt_two_div_two_mul_self]
      _ = (1 - (t : ℂ)) / 2 := by ring
  have hsum : (1 - (t : ℂ)) / 2 + (t : ℂ) = 1 - (1 - (t : ℂ)) / 2 := by ring
  ext i j
  rw [channelA_apply_entry]
  simp only [channelBn_apply, matrixBn_def, thetaN_two, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, rotMatrixB_apply, realRotMatrixB_apply, fig1DiagState_apply]
  fin_cases i <;> fin_cases j <;> simp [hprod, hsum]

private def fig1Param : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - fig1Param k) / 2

private lemma fig1Param_closed (k : ℕ) :
    fig1Param k = (1 - (-1 / 2 : ℝ) ^ k) / 3 := by
  induction k with
  | zero => simp [fig1Param]
  | succ k ih =>
    rw [fig1Param, ih, pow_succ]
    ring

private lemma fig1Param_injective : Function.Injective fig1Param := by
  intro j k hjk
  rw [fig1Param_closed, fig1Param_closed] at hjk
  have hpow : (-1 / 2 : ℝ) ^ j = (-1 / 2 : ℝ) ^ k := by linarith
  have habs : (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) ^ k := by
    have h := congrArg abs hpow
    rw [abs_pow, abs_pow] at h
    have hhalf : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rwa [hhalf] at h
  exact (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).injective habs

private def fig1Word : ℕ → List QutritLetter
  | 0 => [.letterA]
  | k + 1 => fig1Word k ++ [.letterB, .letterA]

private lemma coe_evalFrom_qutritDA_two_fig1Word (k : ℕ) :
    ((qutritDA 2).evalFrom (qutritDensityState 0) (fig1Word k) : Matrix (Fin 3) (Fin 3) ℂ) =
      fig1DiagState (fig1Param k) := by
  induction k with
  | zero =>
    ext i j
    simp [fig1Word, fig1Param, DFA.evalFrom, List.foldl, fig1DiagState_apply,
      qutritBasisState_apply]
  | succ k ih =>
    rw [fig1Word, DFA.evalFrom_of_append]
    have hstep :
        ((qutritDA 2).evalFrom ((qutritDA 2).evalFrom (qutritDensityState 0) (fig1Word k))
          [.letterB, .letterA] : Matrix (Fin 3) (Fin 3) ℂ) =
          channelA (channelBn 2 ((qutritDA 2).evalFrom (qutritDensityState 0)
            (fig1Word k) : Matrix (Fin 3) (Fin 3) ℂ)) := by
      simp [DFA.evalFrom, List.foldl]
    rw [hstep, ih, fig1Param]
    exact channelA_channelBn_two_fig1DiagState (fig1Param k)

/-- **Infinitude of `𝓜_2'` (`conference_101719.tex:154`)**: the reachable state space
`ReachableState 2` of `𝓜_2'` is infinite (witnessed by the strictly alternating sequence of
diagonal states `(1 - t_k) |e₂⟩⟨e₂| + t_k |e₃⟩⟨e₃|` reached by `A (B₂ A)^k`, where
`t_k = (1 - (-1/2)^k) / 3`). -/
theorem infinite_reachableState_two : Infinite (ReachableState 2) := by
  refine Infinite.of_injective
    (fun k : ℕ ↦ (⟨(qutritDA 2).evalFrom (qutritDensityState 0) (fig1Word k),
      mem_reachableSet_iff.mpr ⟨fig1Word k, rfl⟩⟩ : ReachableState 2)) ?_
  intro j k hjk
  have hmat : ((qutritDA 2).evalFrom (qutritDensityState 0) (fig1Word j) :
      Matrix (Fin 3) (Fin 3) ℂ) =
      ((qutritDA 2).evalFrom (qutritDensityState 0) (fig1Word k) :
      Matrix (Fin 3) (Fin 3) ℂ) :=
    congrArg (fun q : ReachableState 2 ↦ (q.1 : Matrix (Fin 3) (Fin 3) ℂ)) hjk
  rw [coe_evalFrom_qutritDA_two_fig1Word, coe_evalFrom_qutritDA_two_fig1Word] at hmat
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) hmat
  simp only [fig1DiagState_apply, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, zero_add] at h22
  exact fig1Param_injective (Complex.ofReal_injective h22)

/-- Contrast between `𝓜_1` and `𝓜_2`: whereas the length-3 word `A B A` (`wordABA`) is
synchronizing in `𝓜_1`, it is NOT synchronizing in `𝓜_2` (`qutritDA 2`), where `A B_2^2 A` of
length `4` is synchronizing. -/
theorem not_isSynchronizingWord_qutritDA_two_wordABA :
    ¬ (qutritDA 2).IsSynchronizingWord wordABA := by
  rw [isSynchronizingWord_iff_forall_evalFrom_eq]
  intro hsync
  have h12 := congrArg (fun ρ : QutritDensityMatrix ↦ (ρ : Matrix (Fin 3) (Fin 3) ℂ) 2 2)
    (hsync (qutritDensityState 1) (qutritDensityState 2))
  simp only [wordABA_def, DFA.evalFrom, List.foldl, qutritDA_step, coe_qutritStep,
    letterChannel_letterA, letterChannel_letterB, coe_qutritDensityState,
    channelA_qutritBasisState_one, channelA_qutritBasisState_two,
    channelBn_qutritBasisState_two, channelBn_two_qutritBasisState_one,
    channelA_fig1StateMinus, fig1StateMixed23, Matrix.smul_apply, Matrix.add_apply,
    qutritBasisState_apply] at h12
  norm_num at h12

end FigureOneM2

end Papers.arxiv_2603_00861
