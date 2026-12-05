module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Thomas Schürmann, "Non-Simple T-Prescriptions Yield T-Complexity Gains Infinitely Often",
arXiv:2606.13766 (v1), https://arxiv.org/abs/2606.13766.
Original paper copyright (c) 2026 Thomas Schürmann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Words.Bifix
public import Papers.arxiv_2606_13766.Defs

/-!
# Simple T-Prescription Length Thresholds, Word Counting, and Upward Jumps

This file formalizes the simple T-prescription length thresholds $L_m$, threshold increments
$d_m = L_m - L_{m-1}$, word-counting lower bounds $B_{r, H}$ and $D_{r, m}$, the divergence
$D_{r, m} / m \to \infty$ (with $H_m = \lfloor \frac{1}{2} \log_r m \rfloor$), and Lemma 4 of
Thomas Schürmann, "Non-Simple T-Prescriptions Yield T-Complexity Gains Infinitely Often"
(`arXiv:2606.13766v1`, Section 4):

* Finite sets of simple T-prescriptions of arity $m$ (`simpleTPrescriptionsFrom`,
  `simpleTPrescriptionsOfArity`), minimal simple maximum codeword length thresholds
  $L_m$ (`minSimpleLength`), and positive increments $d_m = L_m - L_{m-1} \ge 1$
  (`minSimpleLengthDiff`, `one_le_minSimpleLengthDiff`, `minSimpleLength_eq_one_add_sum_diff`).
* Word-counting quantities $B_{r, H} = \sum_{j=1}^H r^j$ (`boundedNonemptyWordCount`), finite
  sets of nonempty words of length at most $H$ (`nonemptyWordsLe`, reusing canonical
  `List.wordsOfLength`), and the minimum total length $D_{|\alpha|, m}$ of $m$ distinct nonempty
  words (`minDistinctWordLengthSum`), with $(m - B_{r, H})(H + 1) \le D_{r, m}$ and
  $1 + D_{r, m} \le L_m$.
* Asymptotic divergence $D_{r, m} / m \to \infty$ (`tendsto_minDistinctWordLengthSum_div_atTop`)
  and $L_m / m \to \infty$ (`tendsto_minSimpleLength_div_atTop`), unboundedness of $(d_m)_{m \ge 1}$
  (`not_bddAbove_minSimpleLengthDiff`), and Lemma 4 that $d_m < d_{m+1}$
  holds for infinitely many indices $m \ge 1$ (`infinite_minSimpleLengthDiff_lt`).

## Main declarations

* `Papers.arxiv_2606_13766.simpleTPrescriptionsFrom`,
  `Papers.arxiv_2606_13766.simpleTPrescriptionsOfArity`
* `Papers.arxiv_2606_13766.minSimpleLength`,
  `Papers.arxiv_2606_13766.minSimpleLengthDiff`
* `Papers.arxiv_2606_13766.boundedNonemptyWordCount`,
  `Papers.arxiv_2606_13766.nonemptyWordsLe`,
  `Papers.arxiv_2606_13766.minDistinctWordLengthSum`
* `Papers.arxiv_2606_13766.sub_boundedNonemptyWordCount_mul_le_minDistinctWordLengthSum`,
  `Papers.arxiv_2606_13766.one_add_minDistinctWordLengthSum_le_minSimpleLength`
* `Papers.arxiv_2606_13766.tendsto_minDistinctWordLengthSum_div_atTop`,
  `Papers.arxiv_2606_13766.tendsto_minSimpleLength_div_atTop`
* `Papers.arxiv_2606_13766.not_bddAbove_minSimpleLengthDiff`,
  `Papers.arxiv_2606_13766.exists_ge_minSimpleLengthDiff_lt`,
  `Papers.arxiv_2606_13766.infinite_minSimpleLengthDiff_lt`

## Source correspondence

* Section 4, minimal simple thresholds $L_m$ and increments $d_m$:
  `simpleTPrescriptionsFrom`, `simpleTPrescriptionsOfArity`, `minSimpleLength`,
  `minSimpleLength_zero`, `minSimpleLengthDiff`, `one_le_minSimpleLengthDiff`,
  `minSimpleLength_eq_one_add_sum_diff`.
* Section 4, word-counting bounds $B_{r, H}$ and $D_{r, m}$:
  `boundedNonemptyWordCount`, `mul_pred_boundedNonemptyWordCount`, `nonemptyWordsLe`,
  `minDistinctWordLengthSum`, `sub_boundedNonemptyWordCount_mul_le_minDistinctWordLengthSum`,
  `one_add_minDistinctWordLengthSum_le_minSimpleLength`,
  `tendsto_minDistinctWordLengthSum_div_atTop`, `tendsto_minSimpleLength_div_atTop`.
* Section 4, Lemma 4: `not_bddAbove_minSimpleLengthDiff`,
  `exists_ge_minSimpleLengthDiff_lt`, `infinite_minSimpleLengthDiff_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13766

open InformationTheory

variable {α : Type*}

/-! ### Finite set of simple T-prescriptions of arity $m$ -/

/-- The finite set of simple T-prescriptions of arity `m` starting from a finite code `C`. -/
noncomputable def simpleTPrescriptionsFrom : ℕ → Finset (List α) → Finset (List (List α × ℕ))
  | 0, _ => {[]}
  | m + 1, C => by
    classical
    exact C.biUnion fun p ↦
      (simpleTPrescriptionsFrom m (tAugment C p 1)).image fun P ↦ (p, 1) :: P

/-- Definitional expansion of `simpleTPrescriptionsFrom`. -/
theorem simpleTPrescriptionsFrom_def [DecidableEq α] (m : ℕ) (C : Finset (List α)) :
    simpleTPrescriptionsFrom m C =
      match m with
      | 0 => {[]}
      | m + 1 => C.biUnion fun p ↦
          (simpleTPrescriptionsFrom m (tAugment C p 1)).image fun P ↦ (p, 1) :: P := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [simpleTPrescriptionsFrom]
    convert rfl

/-- The finite set of all simple T-prescriptions of arity `m` over a finite alphabet `α`. -/
noncomputable def simpleTPrescriptionsOfArity (α : Type*) [Fintype α] (m : ℕ) :
    Finset (List (List α × ℕ)) :=
  simpleTPrescriptionsFrom m (initialTCode α)

/-- Definitional expansion of `simpleTPrescriptionsOfArity`. -/
theorem simpleTPrescriptionsOfArity_def (α : Type*) [Fintype α] (m : ℕ) :
    simpleTPrescriptionsOfArity α m = simpleTPrescriptionsFrom m (initialTCode α) := by
  rfl

@[simp, grind =]
theorem mem_simpleTPrescriptionsFrom_iff {m : ℕ} {C : Finset (List α)} {P : List (List α × ℕ)} :
    P ∈ simpleTPrescriptionsFrom m C ↔
      IsTPrescriptionFrom C P ∧ (∀ step ∈ P, step.2 = 1) ∧ P.length = m := by
  classical
  induction m generalizing C P with
  | zero =>
    rw [simpleTPrescriptionsFrom_def]
    simp only [Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨isTPrescriptionFrom_nil C, by simp, rfl⟩
    · rintro ⟨-, -, rfl⟩
      rfl
  | succ m ih =>
    rw [simpleTPrescriptionsFrom_def, Finset.mem_biUnion]
    cases P with
    | nil => simp
    | cons step P =>
      rcases step with ⟨p, k⟩
      simp only [Finset.mem_image, List.cons.injEq, Prod.mk.injEq, ih,
        isTPrescriptionFrom_cons, List.mem_cons, forall_eq_or_imp, List.length_cons,
        Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨q, hqC, P', ⟨hvalid, hones, hlen⟩, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨⟨hqC, le_rfl, hvalid⟩, ⟨rfl, hones⟩, hlen⟩
      · rintro ⟨⟨hpC, -, hvalid⟩, ⟨rfl, hones⟩, hlen⟩
        exact ⟨p, hpC, P, ⟨hvalid, hones, hlen⟩, ⟨rfl, rfl⟩, rfl⟩

@[simp, grind =]
theorem mem_simpleTPrescriptionsOfArity_iff [Fintype α] {m : ℕ} {P : List (List α × ℕ)} :
    P ∈ simpleTPrescriptionsOfArity α m ↔ IsSimpleTPrescription P ∧ P.length = m := by
  rw [simpleTPrescriptionsOfArity_def, mem_simpleTPrescriptionsFrom_iff, isSimpleTPrescription_iff,
    isTPrescription_iff, and_assoc]

/-- Starting from any nonempty finite code `C`, there exists at least one simple T-prescription
of arity `m` for every `m : ℕ`. -/
theorem simpleTPrescriptionsFrom_nonempty (m : ℕ) {C : Finset (List α)} (hC : C.Nonempty) :
    (simpleTPrescriptionsFrom m C).Nonempty := by
  classical
  induction m generalizing C with
  | zero =>
    rw [simpleTPrescriptionsFrom_def]
    exact Finset.singleton_nonempty []
  | succ m ih =>
    obtain ⟨p, hp⟩ := hC
    obtain ⟨P, hP⟩ := ih (tAugment_nonempty C p 1)
    rw [simpleTPrescriptionsFrom_def]
    exact ⟨(p, 1) :: P, Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hP⟩⟩

/-- Over a nonempty finite alphabet `α`, the finite set of simple T-prescriptions of arity `m` is
nonempty for every `m : ℕ`. -/
theorem simpleTPrescriptionsOfArity_nonempty (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
    (simpleTPrescriptionsOfArity α m).Nonempty :=
  simpleTPrescriptionsFrom_nonempty m (initialTCode_nonempty α)

/-! ### Minimal simple length thresholds $L_m$ and increments $d_m$ -/

/-- The smallest possible maximum codeword length $L_m$ after exactly $m$ simple T-augmentations:
$L_m = \min\{\ell_{\max}(P) : P \text{ is simple and has arity } m\}$. -/
noncomputable def minSimpleLength (α : Type*) [Fintype α] (m : ℕ) : ℕ :=
  sInf {L : ℕ | ∃ P : List (List α × ℕ),
    IsSimpleTPrescription P ∧ P.length = m ∧ maxCodewordLength P = L}

/-- Definitional expansion of `minSimpleLength`. -/
theorem minSimpleLength_def (α : Type*) [Fintype α] (m : ℕ) :
    minSimpleLength α m =
      sInf {L : ℕ | ∃ P : List (List α × ℕ),
        IsSimpleTPrescription P ∧ P.length = m ∧ maxCodewordLength P = L} := by
  rfl

/-- Over a nonempty finite alphabet `α`, for every `m : ℕ` there exists a simple T-prescription `P`
of arity `m` attaining `maxCodewordLength P = minSimpleLength α m`. -/
theorem exists_isSimpleTPrescription_maxCodewordLength_eq_minSimpleLength
    (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
    ∃ P : List (List α × ℕ),
      IsSimpleTPrescription P ∧ P.length = m ∧ maxCodewordLength P = minSimpleLength α m := by
  obtain ⟨P₀, hP₀⟩ := simpleTPrescriptionsOfArity_nonempty α m
  rw [mem_simpleTPrescriptionsOfArity_iff] at hP₀
  have hne :
      {L : ℕ | ∃ P : List (List α × ℕ),
        IsSimpleTPrescription P ∧ P.length = m ∧ maxCodewordLength P = L}.Nonempty :=
    ⟨maxCodewordLength P₀, P₀, hP₀.1, hP₀.2, rfl⟩
  exact Nat.sInf_mem hne

/-- For any simple T-prescription `P` of arity `m`, `minSimpleLength α m ≤ maxCodewordLength P`. -/
theorem minSimpleLength_le_maxCodewordLength [Fintype α] {P : List (List α × ℕ)} {m : ℕ}
    (hP : IsSimpleTPrescription P) (hm : P.length = m) :
    minSimpleLength α m ≤ maxCodewordLength P := by
  rw [minSimpleLength_def]
  exact Nat.sInf_le ⟨P, hP, hm, rfl⟩

/-- Over a nonempty finite alphabet `α`, `minSimpleLength α m` is the least element of the set of
maximum codeword lengths of simple T-prescriptions of arity `m`. -/
theorem isLeast_minSimpleLength (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
    IsLeast {L : ℕ | ∃ P : List (List α × ℕ),
      IsSimpleTPrescription P ∧ P.length = m ∧ maxCodewordLength P = L}
      (minSimpleLength α m) := by
  refine ⟨exists_isSimpleTPrescription_maxCodewordLength_eq_minSimpleLength α m, ?_⟩
  rintro L ⟨P, hP, hm, rfl⟩
  exact minSimpleLength_le_maxCodewordLength hP hm

@[simp, grind =]
theorem minSimpleLength_zero (α : Type*) [Fintype α] [Nonempty α] :
    minSimpleLength α 0 = 1 := by
  obtain ⟨P, -, hlen, hmax⟩ := exists_isSimpleTPrescription_maxCodewordLength_eq_minSimpleLength α 0
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  rw [← hmax, maxCodewordLength_nil]

/-- The threshold increment $d_m = L_m - L_{m-1}$ for simple T-prescriptions (`m ≥ 1`). -/
noncomputable def minSimpleLengthDiff (α : Type*) [Fintype α] (m : ℕ) : ℕ :=
  minSimpleLength α m - minSimpleLength α (m - 1)

/-- Definitional expansion of `minSimpleLengthDiff`. -/
theorem minSimpleLengthDiff_def (α : Type*) [Fintype α] (m : ℕ) :
    minSimpleLengthDiff α m = minSimpleLength α m - minSimpleLength α (m - 1) := by
  rfl

/-- For a simple T-prescription `P`, decomposing `P` into its prefix `P.take n` and suffix
`P.drop n` splits `maxCodewordLength P` into `maxCodewordLength (P.take n)` plus the sum of the
copy-pattern lengths in `P.drop n`. -/
theorem maxCodewordLength_eq_take_add_drop [Fintype α] [Nonempty α]
    {P : List (List α × ℕ)} (hP : IsSimpleTPrescription P) (n : ℕ) :
    maxCodewordLength P =
      maxCodewordLength (P.take n) + ((P.drop n).map fun step ↦ step.1.length).sum := by
  rw [maxCodewordLength_eq_of_isSimpleTPrescription hP,
    maxCodewordLength_eq_of_isSimpleTPrescription (hP.take n)]
  conv_lhs => rw [← List.take_append_drop n P]
  simp [Nat.add_assoc]

/-- Raising the arity from $m$ to $m + 1$ increases the minimal simple maximum codeword length by
at least $1$: $L_m + 1 \le L_{m+1}$. -/
theorem minSimpleLength_add_one_le_succ (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
    minSimpleLength α m + 1 ≤ minSimpleLength α (m + 1) := by
  obtain ⟨P, hP, hlen, hmax⟩ :=
    exists_isSimpleTPrescription_maxCodewordLength_eq_minSimpleLength α (m + 1)
  have htake_len : (P.take m).length = m := by simp [hlen]
  have hle : minSimpleLength α m ≤ maxCodewordLength (P.take m) :=
    minSimpleLength_le_maxCodewordLength (hP.take m) htake_len
  have hdrop_ne : P.drop m ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop, hlen]
    omega
  obtain ⟨step, tl, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hstep_mem : step ∈ P := by
    have : step ∈ P.drop m := by rw [hdrop]; exact List.mem_cons_self
    exact List.mem_of_mem_drop this
  have hstep_pos : 1 ≤ step.1.length :=
    List.length_pos_iff.mpr (hP.isTPrescription.ne_nil_of_mem hstep_mem)
  have hsum : 1 ≤ ((P.drop m).map fun s ↦ s.1.length).sum := by
    rw [hdrop, List.map_cons, List.sum_cons]
    omega
  have heq := maxCodewordLength_eq_take_add_drop hP m
  omega

/-- For $m \ge 1$, the minimal simple maximum codeword length satisfies $L_{m-1} + 1 \le L_m$. -/
theorem minSimpleLength_pred_add_one_le (α : Type*) [Fintype α] [Nonempty α]
    {m : ℕ} (hm : 1 ≤ m) :
    minSimpleLength α (m - 1) + 1 ≤ minSimpleLength α m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa [Nat.add_comm 1 k] using minSimpleLength_add_one_le_succ α k

/-- Every simple threshold increment is positive: $d_m \ge 1$ for all $m \ge 1$. -/
theorem one_le_minSimpleLengthDiff (α : Type*) [Fintype α] [Nonempty α]
    {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ minSimpleLengthDiff α m := by
  have h := minSimpleLength_pred_add_one_le α hm
  rw [minSimpleLengthDiff_def]
  omega

/-- For $m \ge 1$, $L_{m-1} + d_m = L_m$. -/
theorem minSimpleLength_add_minSimpleLengthDiff (α : Type*) [Fintype α] [Nonempty α]
    {m : ℕ} (hm : 1 ≤ m) :
    minSimpleLength α (m - 1) + minSimpleLengthDiff α m = minSimpleLength α m := by
  have h := minSimpleLength_pred_add_one_le α hm
  rw [minSimpleLengthDiff_def]
  omega

/-- For every $m \ge 0$, $L_{m+1} = L_m + d_{m+1}$. -/
theorem minSimpleLength_succ_eq_add_diff (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
    minSimpleLength α (m + 1) = minSimpleLength α m + minSimpleLengthDiff α (m + 1) := by
  simpa using (minSimpleLength_add_minSimpleLengthDiff α (Nat.le_add_left 1 m)).symm

/-- The minimal simple maximum codeword length decomposes as $L_m = 1 + \sum_{j=1}^m d_j$. -/
theorem minSimpleLength_eq_one_add_sum_diff (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
    minSimpleLength α m = 1 + ∑ j ∈ Finset.Icc 1 m, minSimpleLengthDiff α j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [minSimpleLength_succ_eq_add_diff, ih, Finset.sum_Icc_succ_top (by omega), Nat.add_assoc]

/-- For every $m \ge 0$, the minimal simple maximum codeword length satisfies $1 + m \le L_m$. -/
theorem one_add_le_minSimpleLength (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) :
    1 + m ≤ minSimpleLength α m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := minSimpleLength_add_one_le_succ α m
    omega

/-- The sequence of minimal simple maximum codeword lengths $m \mapsto L_m$ is monotone. -/
theorem minSimpleLength_mono (α : Type*) [Fintype α] [Nonempty α]
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    minSimpleLength α m₁ ≤ minSimpleLength α m₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have hstep := minSimpleLength_add_one_le_succ α (m₁ + k)
    omega

/-! ### Word-counting quantities $B_{r, H}$ and $D_{r, m}$ -/

/-- The number $B_{r, H} = \sum_{j=1}^H r^j$ of nonempty words of length at most $H$ over an
alphabet of size $r$. -/
def boundedNonemptyWordCount (r H : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 H, r ^ j

/-- Definitional expansion of `boundedNonemptyWordCount`. -/
theorem boundedNonemptyWordCount_def (r H : ℕ) :
    boundedNonemptyWordCount r H = ∑ j ∈ Finset.Icc 1 H, r ^ j := by
  rfl

/-- The geometric series identity $(r - 1) B_{r, H} = r^{H+1} - r$ for $r \ge 1$. -/
theorem mul_pred_boundedNonemptyWordCount (r H : ℕ) (hr : 1 ≤ r) :
    (r - 1) * boundedNonemptyWordCount r H = r ^ (H + 1) - r := by
  induction H with
  | zero => simp [boundedNonemptyWordCount_def]
  | succ H ih =>
    rw [boundedNonemptyWordCount_def, Finset.sum_Icc_succ_top (by omega),
      ← boundedNonemptyWordCount_def, Nat.mul_add, ih]
    have hpow : r ≤ r ^ (H + 1) := by
      simpa using Nat.pow_le_pow_right hr (by omega : 1 ≤ H + 1)
    have hstep : (r - 1) * r ^ (H + 1) + r ^ (H + 1) = r ^ (H + 1 + 1) := by
      calc
        (r - 1) * r ^ (H + 1) + r ^ (H + 1) = (r - 1 + 1) * r ^ (H + 1) := by ring
        _ = r * r ^ (H + 1) := by rw [Nat.sub_add_cancel hr]
        _ = r ^ (H + 1 + 1) := by ring
    omega

/-- The finite set of all nonempty words of length at most `H` over a finite alphabet `α`,
built from `List.wordsOfLength`. -/
noncomputable def nonemptyWordsLe (α : Type*) [Fintype α] (H : ℕ) : Finset (List α) := by
  classical
  exact (Finset.Icc 1 H).biUnion (List.wordsOfLength α)

/-- Definitional expansion of `nonemptyWordsLe`. -/
theorem nonemptyWordsLe_def (α : Type*) [Fintype α] [DecidableEq α] (H : ℕ) :
    nonemptyWordsLe α H = (Finset.Icc 1 H).biUnion (List.wordsOfLength α) := by
  classical
  ext w
  simp [nonemptyWordsLe]

@[simp, grind =]
theorem mem_nonemptyWordsLe_iff [Fintype α] {H : ℕ} {w : List α} :
    w ∈ nonemptyWordsLe α H ↔ w ≠ [] ∧ w.length ≤ H := by
  classical
  rw [nonemptyWordsLe_def, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, List.mem_wordsOfLength, ← List.length_pos_iff]
  constructor
  · rintro ⟨j, ⟨hj1, hjH⟩, rfl⟩
    omega
  · rintro ⟨hw1, hwH⟩
    exact ⟨w.length, ⟨hw1, hwH⟩, rfl⟩

/-- The number of nonempty words of length at most `H` over a finite alphabet `α` equals
$B_{|\alpha|, H}$. -/
theorem card_nonemptyWordsLe (α : Type*) [Fintype α] (H : ℕ) :
    (nonemptyWordsLe α H).card = boundedNonemptyWordCount (Fintype.card α) H := by
  classical
  rw [nonemptyWordsLe_def, boundedNonemptyWordCount_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ List.card_wordsOfLength α j
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwi hwj
    rw [List.mem_wordsOfLength] at hwi hwj
    omega

/-- The smallest possible total length $D_{|\alpha|, m}$ of $m$ distinct nonempty words over an
alphabet `α`. -/
noncomputable def minDistinctWordLengthSum (α : Type*) (m : ℕ) : ℕ :=
  sInf {S : ℕ | ∃ W : Finset (List α),
    W.card = m ∧ (∀ w ∈ W, w ≠ []) ∧ (∑ w ∈ W, w.length) = S}

/-- Definitional expansion of `minDistinctWordLengthSum`. -/
theorem minDistinctWordLengthSum_def (α : Type*) (m : ℕ) :
    minDistinctWordLengthSum α m =
      sInf {S : ℕ | ∃ W : Finset (List α),
        W.card = m ∧ (∀ w ∈ W, w ≠ []) ∧ (∑ w ∈ W, w.length) = S} := by
  rfl

/-- For any finite set `W` of `m` distinct nonempty words over `α`,
`minDistinctWordLengthSum α m` is at most the sum of the word lengths in `W`. -/
theorem minDistinctWordLengthSum_le_sum_length {W : Finset (List α)} {m : ℕ}
    (hcard : W.card = m) (hne : ∀ w ∈ W, w ≠ []) :
    minDistinctWordLengthSum α m ≤ ∑ w ∈ W, w.length := by
  rw [minDistinctWordLengthSum_def]
  exact Nat.sInf_le ⟨W, hcard, hne, rfl⟩

/-- For any finite set `W` of `m` distinct nonempty words over `α` and any length bound `H`, at
least `m - boundedNonemptyWordCount (Fintype.card α) H` words in `W` have length at least `H + 1`,
so their total length is at least `(m - B_{|\alpha|, H}) * (H + 1)`. -/
theorem sub_boundedNonemptyWordCount_mul_le_sum_length [Fintype α] {W : Finset (List α)} {m : ℕ}
    (hcard : W.card = m) (hne : ∀ w ∈ W, w ≠ []) (H : ℕ) :
    (m - boundedNonemptyWordCount (Fintype.card α) H) * (H + 1) ≤ ∑ w ∈ W, w.length := by
  classical
  have hsub : ∑ w ∈ W \ nonemptyWordsLe α H, w.length ≤ ∑ w ∈ W, w.length :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hlong : ∀ w ∈ W \ nonemptyWordsLe α H, H + 1 ≤ w.length := by
    intro w hw
    rw [Finset.mem_sdiff, mem_nonemptyWordsLe_iff] at hw
    have hwne : w ≠ [] := hne w hw.1
    have hnotle : ¬ w.length ≤ H := fun hle ↦ hw.2 ⟨hwne, hle⟩
    omega
  have hsum_ge :
      (W \ nonemptyWordsLe α H).card * (H + 1) ≤ ∑ w ∈ W \ nonemptyWordsLe α H, w.length := by
    simpa using Finset.card_nsmul_le_sum (W \ nonemptyWordsLe α H) List.length (H + 1) hlong
  have hcard_ge :
      m - boundedNonemptyWordCount (Fintype.card α) H ≤ (W \ nonemptyWordsLe α H).card := by
    rw [← hcard, ← card_nonemptyWordsLe α H]
    exact Finset.le_card_sdiff (nonemptyWordsLe α H) W
  exact (Nat.mul_le_mul_right (H + 1) hcard_ge).trans (hsum_ge.trans hsub)

/-- Over a nonempty alphabet `α`, for every `m : ℕ` there exists a finite set of `m` distinct
nonempty words over `α`. -/
theorem exists_finset_card_eq_nonempty_words (α : Type*) [Nonempty α] (m : ℕ) :
    ∃ W : Finset (List α), W.card = m ∧ ∀ w ∈ W, w ≠ [] := by
  classical
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨(Finset.range m).image fun i ↦ ([a] : List α).wordPow (i + 1), ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    have hlen := congrArg List.length hij
    simp only [List.length_wordPow, List.length_singleton, Nat.mul_one] at hlen
    omega
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
    rw [Ne, List.wordPow_eq_nil_iff]
    simp

/-- Over a nonempty alphabet `α`, there exists a finite set `W` of `m` distinct nonempty
words whose total length attains `minDistinctWordLengthSum α m`. -/
theorem exists_finset_sum_length_eq_minDistinctWordLengthSum (α : Type*) [Nonempty α]
    (m : ℕ) :
    ∃ W : Finset (List α),
      W.card = m ∧ (∀ w ∈ W, w ≠ []) ∧ (∑ w ∈ W, w.length) = minDistinctWordLengthSum α m := by
  obtain ⟨W₀, hcard, hne⟩ := exists_finset_card_eq_nonempty_words α m
  have hne_set :
      {S : ℕ | ∃ W : Finset (List α),
        W.card = m ∧ (∀ w ∈ W, w ≠ []) ∧ (∑ w ∈ W, w.length) = S}.Nonempty :=
    ⟨∑ w ∈ W₀, w.length, W₀, hcard, hne, rfl⟩
  rw [minDistinctWordLengthSum_def]
  exact Nat.sInf_mem hne_set

/-- For every $m, H \ge 0$ over a nonempty finite alphabet `α`,
$(m - B_{|\alpha|, H})(H + 1) \le D_{|\alpha|, m}$. -/
theorem sub_boundedNonemptyWordCount_mul_le_minDistinctWordLengthSum [Fintype α] [Nonempty α]
    (m H : ℕ) :
    (m - boundedNonemptyWordCount (Fintype.card α) H) * (H + 1) ≤
      minDistinctWordLengthSum α m := by
  obtain ⟨W, hcard, hne, hsum⟩ := exists_finset_sum_length_eq_minDistinctWordLengthSum α m
  rw [← hsum]
  exact sub_boundedNonemptyWordCount_mul_le_sum_length hcard hne H

/-- For any simple T-prescription `P` over a nonempty finite alphabet `α`,
$1 + D_{|\alpha|, |P|} \le \ell_{\max}(P)$. -/
theorem one_add_minDistinctWordLengthSum_le_maxCodewordLength [Fintype α] [Nonempty α]
    {P : List (List α × ℕ)} (hP : IsSimpleTPrescription P) :
    1 + minDistinctWordLengthSum α P.length ≤ maxCodewordLength P := by
  classical
  have hnodup : (P.map Prod.fst).Nodup := isTPrescription_nodup_map_fst hP.isTPrescription
  let W : Finset (List α) := (P.map Prod.fst).toFinset
  have hcard : W.card = P.length := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  have hne : ∀ w ∈ W, w ≠ [] := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    rcases hw with ⟨step, hstep, rfl⟩
    exact hP.isTPrescription.ne_nil_of_mem hstep
  have hsum : ∑ w ∈ W, w.length = (P.map fun step ↦ step.1.length).sum := by
    rw [List.sum_toFinset _ hnodup, List.map_map]
    rfl
  have hle := minDistinctWordLengthSum_le_sum_length hcard hne
  rw [maxCodewordLength_eq_of_isSimpleTPrescription hP, ← hsum]
  omega

/-- For every $m \ge 0$ over a nonempty finite alphabet `α`, $1 + D_{|\alpha|, m} \le L_m$. -/
theorem one_add_minDistinctWordLengthSum_le_minSimpleLength [Fintype α] [Nonempty α] (m : ℕ) :
    1 + minDistinctWordLengthSum α m ≤ minSimpleLength α m := by
  obtain ⟨P, hP, hlen, hmax⟩ :=
    exists_isSimpleTPrescription_maxCodewordLength_eq_minSimpleLength α m
  rw [← hmax, ← hlen]
  exact one_add_minDistinctWordLengthSum_le_maxCodewordLength hP

/-! ### Asymptotic divergence $D_{r, m} / m \to \infty$ and Lemma 4 -/

private theorem boundedNonemptyWordCount_logb_le (r m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m) :
    (boundedNonemptyWordCount r (Nat.floor ((1 / 2 : ℝ) * Real.logb r m)) : ℝ) ≤
      ((r : ℝ) / ((r : ℝ) - 1)) * Real.sqrt m := by
  let H : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.logb r m)
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.logb r m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_nonneg (by positivity) (Real.logb_nonneg hr1 hm1)
  have hH_le : (H : ℝ) ≤ (1 / 2 : ℝ) * Real.logb r m := Nat.floor_le hlog_nn
  have h2H_le : (2 * H : ℝ) ≤ Real.logb r m := by linarith
  have hr_pow : ((r : ℝ) ^ H) ^ 2 ≤ (m : ℝ) := by
    have hpow_le : (r : ℝ) ^ (2 * (H : ℝ)) ≤ (r : ℝ) ^ Real.logb r m :=
      Real.rpow_le_rpow_of_exponent_le hr1.le h2H_le
    rw [Real.rpow_logb (by positivity) hr1.ne' hm0] at hpow_le
    have h2H_eq : (r : ℝ) ^ (2 * (H : ℝ)) = ((r : ℝ) ^ H) ^ 2 := by
      have : (2 : ℝ) * (H : ℝ) = ((2 * H : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast, pow_mul']
    exact h2H_eq ▸ hpow_le
  have hrH_sqrt : (r : ℝ) ^ H ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact hr_pow
  have hgeom : ((r - 1 : ℕ) : ℝ) * (boundedNonemptyWordCount r H : ℝ) =
      ((r ^ (H + 1) - r : ℕ) : ℝ) := by
    exact_mod_cast mul_pred_boundedNonemptyWordCount r H (by omega)
  have hgeom_le : ((r : ℝ) - 1) * (boundedNonemptyWordCount r H : ℝ) ≤
      (r : ℝ) * Real.sqrt m := by
    have hsub_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hr_le_pow : r ≤ r ^ (H + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ r) (by omega : 1 ≤ H + 1)
    have hrpow_sub : ((r ^ (H + 1) - r : ℕ) : ℝ) ≤ (r : ℝ) ^ (H + 1) := by
      rw [Nat.cast_sub hr_le_pow]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [← hsub_cast, hgeom]
    calc
      ((r ^ (H + 1) - r : ℕ) : ℝ) ≤ (r : ℝ) ^ (H + 1) := hrpow_sub
      _ = (r : ℝ) * (r : ℝ) ^ H := by rw [pow_succ']
      _ ≤ (r : ℝ) * Real.sqrt m := mul_le_mul_of_nonneg_left hrH_sqrt (by positivity)
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  calc
    (boundedNonemptyWordCount r H : ℝ)
        ≤ ((r : ℝ) * Real.sqrt m) / ((r : ℝ) - 1) := (le_div_iff₀' hr_sub_pos).mpr hgeom_le
    _ = ((r : ℝ) / ((r : ℝ) - 1)) * Real.sqrt m := by ring

/-- Choosing $H_m = \lfloor \frac{1}{2} \log_r m \rfloor$, we have $D_{r, m} / m \to \infty$ as
$m \to \infty$ whenever $|\alpha| = r \ge 2$. -/
theorem tendsto_minDistinctWordLengthSum_div_atTop (α : Type*) [Fintype α]
    (hα : 2 ≤ Fintype.card α) :
    Filter.Tendsto (fun m : ℕ ↦ (minDistinctWordLengthSum α m : ℝ) / (m : ℝ))
      Filter.atTop Filter.atTop := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let r : ℕ := Fintype.card α
  let H : ℕ → ℕ := fun m ↦ Nat.floor ((1 / 2 : ℝ) * Real.logb r m)
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hB_div_le : ∀ᶠ m in Filter.atTop,
      (boundedNonemptyWordCount r (H m) : ℝ) / (m : ℝ) ≤
        ((r : ℝ) / ((r : ℝ) - 1)) * (Real.sqrt m)⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hbd := boundedNonemptyWordCount_logb_le r m hα hm
    have hdiv := div_le_div_of_nonneg_right hbd hm0.le
    calc
      (boundedNonemptyWordCount r (H m) : ℝ) / (m : ℝ)
          ≤ (((r : ℝ) / ((r : ℝ) - 1)) * Real.sqrt m) / (m : ℝ) := hdiv
      _ = ((r : ℝ) / ((r : ℝ) - 1)) * (Real.sqrt m)⁻¹ := by
          have hsqrt_ne : Real.sqrt m ≠ 0 := by positivity
          field_simp [hsqrt_ne]
          exact Real.sq_sqrt hm0.le
  have hsqrt_atTop : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt m) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨K : ℕ, hK⟩ := exists_nat_ge (max b 0 ^ 2)
    refine ⟨K, fun m hm ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le ?_)⟩
    exact hK.trans (Nat.cast_le.mpr hm)
  have hsqrt_inv : Filter.Tendsto (fun m : ℕ ↦ (Real.sqrt m)⁻¹) Filter.atTop (nhds 0) :=
    hsqrt_atTop.inv_tendsto_atTop
  have hB_div_small : ∀ᶠ m in Filter.atTop,
      (boundedNonemptyWordCount r (H m) : ℝ) / (m : ℝ) ≤ 1 / 2 := by
    have hconst : Filter.Tendsto
        (fun m : ℕ ↦ ((r : ℝ) / ((r : ℝ) - 1)) * (Real.sqrt m)⁻¹) Filter.atTop (nhds 0) := by
      simpa using hsqrt_inv.const_mul ((r : ℝ) / ((r : ℝ) - 1))
    have hlt := hconst.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hB_div_le, hlt] with m hm1 hm2
    exact hm1.trans hm2.le
  have hH_atTop : Filter.Tendsto (fun m : ℕ ↦ ((H m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨K : ℕ, hKb⟩ := exists_nat_ge b
    refine ⟨r ^ (2 * K), fun m hm ↦ ?_⟩
    have hm_real : (r : ℝ) ^ (2 * K : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow_pos : (0 : ℝ) < (r : ℝ) ^ (2 * K : ℕ) := by positivity
    have hlog : (2 * (K : ℝ)) ≤ Real.logb r m := by
      rw [Real.le_logb_iff_rpow_le hr1 (hpow_pos.trans_le hm_real)]
      have hcast : (2 : ℝ) * (K : ℝ) = ((2 * K : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
      exact hm_real
    have hK_le : (K : ℝ) ≤ (1 / 2 : ℝ) * Real.logb r m := by linarith
    have hHK : K ≤ H m := Nat.le_floor hK_le
    have hreal : (K : ℝ) ≤ ((H m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (hHK.trans (Nat.le_succ (H m)))
    exact hKb.trans hreal
  rw [Filter.tendsto_atTop_atTop]
  intro C
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hB_div_small.and
    (hH_atTop.eventually_ge_atTop (max (2 * C) 0)))
  refine ⟨max m₀ 1, fun m hm ↦ ?_⟩
  have hm_ge : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  rcases hm₀ m hm_ge with ⟨hBm, hHm⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hB_le_m : boundedNonemptyWordCount r (H m) ≤ m := by
    have h1 : (boundedNonemptyWordCount r (H m) : ℝ) / (m : ℝ) ≤ 1 := by linarith
    have h2 : (boundedNonemptyWordCount r (H m) : ℝ) ≤ (m : ℝ) := (div_le_one hm0).mp h1
    exact_mod_cast h2
  have hD_nat := sub_boundedNonemptyWordCount_mul_le_minDistinctWordLengthSum (α := α) m (H m)
  have hD_real : (((m : ℝ) - (boundedNonemptyWordCount r (H m) : ℝ)) * ((H m + 1 : ℕ) : ℝ)) ≤
      (minDistinctWordLengthSum α m : ℝ) := by
    have : (((m - boundedNonemptyWordCount r (H m)) * (H m + 1) : ℕ) : ℝ) ≤
        (minDistinctWordLengthSum α m : ℝ) := by exact_mod_cast hD_nat
    simpa [Nat.cast_sub hB_le_m] using this
  have hdiv : (1 - (boundedNonemptyWordCount r (H m) : ℝ) / (m : ℝ)) * ((H m + 1 : ℕ) : ℝ) ≤
      (minDistinctWordLengthSum α m : ℝ) / (m : ℝ) := by
    have hcalc : (1 - (boundedNonemptyWordCount r (H m) : ℝ) / (m : ℝ)) * ((H m + 1 : ℕ) : ℝ) =
        (((m : ℝ) - (boundedNonemptyWordCount r (H m) : ℝ)) * ((H m + 1 : ℕ) : ℝ)) /
          (m : ℝ) := by
      field_simp [hm0.ne']
    rw [hcalc]
    exact div_le_div_of_nonneg_right hD_real hm0.le
  have hhalf : (1 / 2 : ℝ) * ((H m + 1 : ℕ) : ℝ) ≤
      (1 - (boundedNonemptyWordCount r (H m) : ℝ) / (m : ℝ)) * ((H m + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hC : C ≤ (1 / 2 : ℝ) * ((H m + 1 : ℕ) : ℝ) := by
    linarith [le_max_left (2 * C) (0 : ℝ)]
  exact hC.trans (hhalf.trans hdiv)

/-- Over a finite alphabet `α` of size at least $2$, $L_m / m \to \infty$ as $m \to \infty$. -/
theorem tendsto_minSimpleLength_div_atTop (α : Type*) [Fintype α] (hα : 2 ≤ Fintype.card α) :
    Filter.Tendsto (fun m : ℕ ↦ (minSimpleLength α m : ℝ) / (m : ℝ))
      Filter.atTop Filter.atTop := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (tendsto_minDistinctWordLengthSum_div_atTop α hα)
  refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hle : (minDistinctWordLengthSum α m : ℝ) ≤ (minSimpleLength α m : ℝ) := by
    exact_mod_cast (Nat.le_trans (Nat.le_add_left _ 1)
      (one_add_minDistinctWordLengthSum_le_minSimpleLength (α := α) m))
  exact div_le_div_of_nonneg_right hle hm0.le

/-- Over any nonempty finite alphabet `α`, the sequence of simple threshold increments
$d_m = L_m - L_{m-1}$ ($m \ge 1$) is unbounded above. -/
theorem not_bddAbove_minSimpleLengthDiff (α : Type*) [Fintype α] [Nonempty α] (M : ℕ) :
    ∃ m ≥ 1, M < minSimpleLengthDiff α m := by
  by_contra! hle
  let B := boundedNonemptyWordCount (Fintype.card α) M
  let m := B * (M + 1) + 1
  have hupper : minSimpleLength α m ≤ 1 + m * M := by
    rw [minSimpleLength_eq_one_add_sum_diff]
    have hsum : ∑ j ∈ Finset.Icc 1 m, minSimpleLengthDiff α j ≤ ∑ _j ∈ Finset.Icc 1 m, M := by
      refine Finset.sum_le_sum fun j hj ↦ hle j (Finset.mem_Icc.mp hj).1
    simpa [Nat.card_Icc] using Nat.add_le_add_left hsum 1
  have hlower1 : (m - B) * (M + 1) ≤ minDistinctWordLengthSum α m :=
    sub_boundedNonemptyWordCount_mul_le_minDistinctWordLengthSum m M
  have hlower2 : 1 + minDistinctWordLengthSum α m ≤ minSimpleLength α m :=
    one_add_minDistinctWordLengthSum_le_minSimpleLength m
  have halg : (m - B) * (M + 1) = m * M + 1 := by
    have hsub : m - B = B * M + 1 := by
      dsimp [m]
      ring_nf
      omega
    rw [hsub]
    dsimp [m]
    ring
  omega

/-- Over a finite alphabet `α` of size at least $2$, for every $M \in \mathbb{N}$ there exists an
index $m \ge M$ with $m \ge 1$ and $d_m < d_{m+1}$. -/
theorem exists_ge_minSimpleLengthDiff_lt (α : Type*) [Fintype α] (hα : 2 ≤ Fintype.card α)
    (M : ℕ) :
    ∃ m ≥ M, 1 ≤ m ∧ minSimpleLengthDiff α m < minSimpleLengthDiff α (m + 1) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  by_contra! hno
  let m₀ := max M 1
  have hm₀_M : M ≤ m₀ := le_max_left M 1
  have hm₀_pos : 1 ≤ m₀ := le_max_right M 1
  have hmono : ∀ k : ℕ, minSimpleLengthDiff α (m₀ + k) ≤ minSimpleLengthDiff α m₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hno (m₀ + k) (by omega) (by omega)
      exact hstep.trans ih
  let U := (Finset.Icc 1 m₀).sup (minSimpleLengthDiff α)
  have hbound : ∀ m ≥ 1, minSimpleLengthDiff α m ≤ U := by
    intro m hm
    by_cases hmm₀ : m ≤ m₀
    · exact Finset.le_sup (f := minSimpleLengthDiff α) (Finset.mem_Icc.mpr ⟨hm, hmm₀⟩)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m₀ ≤ m)
      have hm₀U : minSimpleLengthDiff α m₀ ≤ U :=
        Finset.le_sup (f := minSimpleLengthDiff α) (Finset.mem_Icc.mpr ⟨hm₀_pos, le_rfl⟩)
      exact (hmono k).trans hm₀U
  obtain ⟨m, hm1, hmU⟩ := not_bddAbove_minSimpleLengthDiff α U
  exact absurd (hbound m hm1) (by omega)

/-- Lemma 4: over a finite alphabet `α` of size at least $2$, there are
infinitely many indices $m \ge 1$ such that $d_m < d_{m+1}$. -/
theorem infinite_minSimpleLengthDiff_lt (α : Type*) [Fintype α] (hα : 2 ≤ Fintype.card α) :
    {m : ℕ | 1 ≤ m ∧ minSimpleLengthDiff α m < minSimpleLengthDiff α (m + 1)}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  obtain ⟨m, hmM, hm1, hlt⟩ := exists_ge_minSimpleLengthDiff_lt α hα (M + 1)
  exact ⟨m, ⟨hm1, hlt⟩, by omega⟩

end Papers.arxiv_2606_13766

end
