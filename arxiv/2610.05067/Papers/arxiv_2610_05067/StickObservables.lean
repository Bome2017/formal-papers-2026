module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_05067.CircleSticks

/-!
# Stick-Breaking Observables, Chain Realization, and Greedy Predicates

This module formalizes under standard Lean axioms finite and infinite stick-breaking sequence
observables, coherent chain realization (`exists_finSeq_of_stickChain`,
`exists_seq_of_stickChain`), geometric broken/child stick decompositions, dyadic-window extremal
observables, and greedy stick-breaking predicates.

## Main declarations

* `Papers.arxiv_2610_05067.seqPrefix`, `Papers.arxiv_2610_05067.finPrefix`,
  `Papers.arxiv_2610_05067.stickLengths`, `Papers.arxiv_2610_05067.stickMax`,
  `Papers.arxiv_2610_05067.stickMin`, `Papers.arxiv_2610_05067.stickRatio`.
* `Papers.arxiv_2610_05067.exists_finSeq_of_stickChain`,
  `Papers.arxiv_2610_05067.exists_seq_of_stickChain`: coherent realization of abstract binary
  stick-splitting chains on `UnitAddCircle`.
* `Papers.arxiv_2610_05067.brokenStick`, `Papers.arxiv_2610_05067.childSticks`,
  `Papers.arxiv_2610_05067.windowScaledMax`, `Papers.arxiv_2610_05067.windowScaledMin`,
  `Papers.arxiv_2610_05067.IsGreedyStickBreaking`,
  `Papers.arxiv_2610_05067.IsGreedyFinStickBreaking`,
  `Papers.arxiv_2610_05067.SatisfiesAllThreeBounds`.

## Source correspondence

* Section 2 (`ineq:all3`): sequence observables, stick-length equivalence, and simultaneous bounds.
* Section 3 (`lem:2` setup): geometric broken/child stick decompositions and greedy stick-breaking.
* Section 4 (opening definitions): finite-sequence prefix observables `prefixScaledMax`,
  `prefixScaledMin`, `prefixMaxRatio`, and `FinStickLengthEquiv`.
-/

public section

namespace Papers.arxiv_2610_05067

/-! ### Observables and predicates for tuples, infinite sequences, and finite sequences -/

/-- The length-`n` prefix of an infinite sequence `a : ℕ → UnitAddCircle`. -/
def seqPrefix (a : ℕ → UnitAddCircle) (n : ℕ) : Fin n → UnitAddCircle := fun i ↦ a i.1

/-- Unfolding identity for `seqPrefix`. -/
theorem seqPrefix_def (a : ℕ → UnitAddCircle) (n : ℕ) : seqPrefix a n = fun i ↦ a i.1 := by rfl

/-- Evaluation of `seqPrefix` at an index `i : Fin n`. -/
@[simp, grind =]
theorem seqPrefix_apply (a : ℕ → UnitAddCircle) (n : ℕ) (i : Fin n) :
    seqPrefix a n i = a i.1 := by rfl

/-- Appending `a n` to `seqPrefix a n` yields `seqPrefix a (n + 1)`. -/
@[simp]
theorem seqPrefix_succ (a : ℕ → UnitAddCircle) (n : ℕ) :
    seqPrefix a (n + 1) = Fin.snoc (seqPrefix a n) (a n) := by
  ext i; exact Fin.lastCases (by simp [seqPrefix]) (fun _ ↦ by simp [seqPrefix]) i

/-- The length-`k` prefix of a finite sequence `a : Fin N → UnitAddCircle` for `k ≤ N`. -/
def finPrefix {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) :
    Fin k → UnitAddCircle := fun i ↦ a ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Unfolding identity for `finPrefix`. -/
theorem finPrefix_def {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) :
    finPrefix a k hk = fun i ↦ a ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by rfl

/-- Evaluation of `finPrefix` at an index `i : Fin k`. -/
@[simp, grind =]
theorem finPrefix_apply {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) (i : Fin k) :
    finPrefix a k hk i = a ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by rfl

/-- The full prefix `finPrefix a N le_rfl` is `a` itself. -/
@[simp]
theorem finPrefix_self {N : ℕ} (a : Fin N → UnitAddCircle) : finPrefix a N le_rfl = a := by rfl

/-- Appending `a ⟨k, hk⟩` to `finPrefix a k _` yields `finPrefix a (k + 1) hk`. -/
theorem finPrefix_succ {N : ℕ} (a : Fin N → UnitAddCircle) {k : ℕ} (hk : k + 1 ≤ N) :
    finPrefix a (k + 1) hk = Fin.snoc (finPrefix a k (Nat.le_of_succ_le hk)) (a ⟨k, hk⟩) := by
  ext i; exact Fin.lastCases (by simp [finPrefix]) (fun _ ↦ by simp [finPrefix]) i

/-- The maximum stick length determined by `pts` (or `0` when `n = 0`). -/
noncomputable def tupleStickMax {n : ℕ} (pts : Fin n → UnitAddCircle) : ℝ :=
  if h : (tupleStickLengths pts).toFinset.Nonempty then
    (tupleStickLengths pts).toFinset.max' h
  else 0

/-- The minimum stick length determined by `pts` (or `0` when `n = 0`). -/
noncomputable def tupleStickMin {n : ℕ} (pts : Fin n → UnitAddCircle) : ℝ :=
  if h : (tupleStickLengths pts).toFinset.Nonempty then
    (tupleStickLengths pts).toFinset.min' h
  else 0

/-- The ratio of the longest to the shortest stick determined by `pts`. -/
noncomputable def tupleStickRatio {n : ℕ} (pts : Fin n → UnitAddCircle) : ℝ :=
  tupleStickMax pts / tupleStickMin pts

/-- Unfolding identity for `tupleStickRatio`. -/
theorem tupleStickRatio_def {n : ℕ} (pts : Fin n → UnitAddCircle) :
    tupleStickRatio pts = tupleStickMax pts / tupleStickMin pts := by rfl

private theorem nonempty_toFinset_tupleStickLengths {n : ℕ} (hn : 1 ≤ n)
    (pts : Fin n → UnitAddCircle) : (tupleStickLengths pts).toFinset.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, Multiset.toFinset_eq_empty, ← Multiset.card_eq_zero,
    card_tupleStickLengths]
  omega

/-- For `1 ≤ n`, `tupleStickMax pts` belongs to `tupleStickLengths pts`. -/
theorem tupleStickMax_mem {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → UnitAddCircle) :
    tupleStickMax pts ∈ tupleStickLengths pts := by
  have hne := nonempty_toFinset_tupleStickLengths hn pts
  simpa [tupleStickMax, hne] using Finset.max'_mem _ hne

/-- Every stick length in `tupleStickLengths pts` is at most `tupleStickMax pts`. -/
theorem le_tupleStickMax_of_mem {n : ℕ} {pts : Fin n → UnitAddCircle} {x : ℝ}
    (hx : x ∈ tupleStickLengths pts) : x ≤ tupleStickMax pts := by
  have hne : (tupleStickLengths pts).toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
  simpa [tupleStickMax, hne] using Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)

/-- Upper-bound characterization for `tupleStickMax pts` when `1 ≤ n`. -/
theorem tupleStickMax_le_iff {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle} {c : ℝ} :
    tupleStickMax pts ≤ c ↔ ∀ x ∈ tupleStickLengths pts, x ≤ c :=
  ⟨fun h _ hx ↦ (le_tupleStickMax_of_mem hx).trans h, fun h ↦ h _ (tupleStickMax_mem hn pts)⟩

/-- For `1 ≤ n`, `tupleStickMin pts` belongs to `tupleStickLengths pts`. -/
theorem tupleStickMin_mem {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → UnitAddCircle) :
    tupleStickMin pts ∈ tupleStickLengths pts := by
  have hne := nonempty_toFinset_tupleStickLengths hn pts
  simpa [tupleStickMin, hne] using Finset.min'_mem _ hne

/-- `tupleStickMin pts` is at most every stick length in `tupleStickLengths pts`. -/
theorem tupleStickMin_le_of_mem {n : ℕ} {pts : Fin n → UnitAddCircle} {x : ℝ}
    (hx : x ∈ tupleStickLengths pts) : tupleStickMin pts ≤ x := by
  have hne : (tupleStickLengths pts).toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
  simpa [tupleStickMin, hne] using Finset.min'_le _ x (Multiset.mem_toFinset.mpr hx)

/-- Lower-bound characterization for `tupleStickMin pts` when `1 ≤ n`. -/
theorem le_tupleStickMin_iff {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle} {c : ℝ} :
    c ≤ tupleStickMin pts ↔ ∀ x ∈ tupleStickLengths pts, c ≤ x :=
  ⟨fun h _ hx ↦ h.trans (tupleStickMin_le_of_mem hx), fun h ↦ h _ (tupleStickMin_mem hn pts)⟩

/-- `tupleStickMin pts` is always nonnegative. -/
theorem tupleStickMin_nonneg {n : ℕ} (pts : Fin n → UnitAddCircle) : 0 ≤ tupleStickMin pts := by
  by_cases hne : (tupleStickLengths pts).toFinset.Nonempty
  · exact nonneg_of_mem_tupleStickLengths
      (by simpa [tupleStickMin, hne] using Finset.min'_mem _ hne)
  · simp [tupleStickMin, hne]

/-- For `1 ≤ n`, the longest stick has length at least `1 / n`. -/
theorem one_div_le_tupleStickMax {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → UnitAddCircle) :
    1 / (n : ℝ) ≤ tupleStickMax pts := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  simpa [sum_tupleStickLengths hn pts, card_tupleStickLengths, nsmul_eq_mul, mul_comm] using
    Multiset.sum_le_card_nsmul (tupleStickLengths pts) (tupleStickMax pts)
      (fun _ hx ↦ le_tupleStickMax_of_mem hx)

/-- For `1 ≤ n`, `tupleStickMax pts` is strictly positive. -/
theorem tupleStickMax_pos {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → UnitAddCircle) :
    0 < tupleStickMax pts :=
  (by positivity : (0 : ℝ) < 1 / n).trans_le (one_div_le_tupleStickMax hn pts)

/-- For `1 ≤ n`, the shortest stick has length at most `1 / n`. -/
theorem tupleStickMin_le_one_div {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → UnitAddCircle) :
    tupleStickMin pts ≤ 1 / (n : ℝ) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa [sum_tupleStickLengths hn pts, card_tupleStickLengths, nsmul_eq_mul, mul_comm] using
    Multiset.card_nsmul_le_sum (s := tupleStickLengths pts) (a := tupleStickMin pts)
      (fun _ hx ↦ tupleStickMin_le_of_mem hx)

/-- If `pts` is injective and `1 ≤ n`, the shortest stick has strictly positive length. -/
theorem tupleStickMin_pos {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) : 0 < tupleStickMin pts :=
  pos_of_mem_tupleStickLengths h_inj (tupleStickMin_mem hn pts)

/-- If `pts` is injective and `1 ≤ n`, the stick ratio is at least `1`. -/
theorem one_le_tupleStickRatio {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) : 1 ≤ tupleStickRatio pts :=
  (one_le_div (tupleStickMin_pos hn h_inj)).mpr (le_tupleStickMax_of_mem (tupleStickMin_mem hn pts))

/-- Tuples with equal stick-length multisets have equal maximum stick length. -/
theorem tupleStickMax_eq_of_tupleStickLengths_eq {m n : ℕ} {p₁ : Fin m → UnitAddCircle}
    {p₂ : Fin n → UnitAddCircle} (h : tupleStickLengths p₁ = tupleStickLengths p₂) :
    tupleStickMax p₁ = tupleStickMax p₂ := by simp [tupleStickMax, h]

/-- Tuples with equal stick-length multisets have equal minimum stick length. -/
theorem tupleStickMin_eq_of_tupleStickLengths_eq {m n : ℕ} {p₁ : Fin m → UnitAddCircle}
    {p₂ : Fin n → UnitAddCircle} (h : tupleStickLengths p₁ = tupleStickLengths p₂) :
    tupleStickMin p₁ = tupleStickMin p₂ := by simp [tupleStickMin, h]

/-- Tuples with equal stick-length multisets have equal stick ratio. -/
theorem tupleStickRatio_eq_of_tupleStickLengths_eq {m n : ℕ} {p₁ : Fin m → UnitAddCircle}
    {p₂ : Fin n → UnitAddCircle} (h : tupleStickLengths p₁ = tupleStickLengths p₂) :
    tupleStickRatio p₁ = tupleStickRatio p₂ := by
  rw [tupleStickRatio, tupleStickRatio, tupleStickMax_eq_of_tupleStickLengths_eq h,
    tupleStickMin_eq_of_tupleStickLengths_eq h]

/-- The multiset of stick lengths after the first `n` points of `a : ℕ → UnitAddCircle`. -/
noncomputable def stickLengths (a : ℕ → UnitAddCircle) (n : ℕ) : Multiset ℝ :=
  tupleStickLengths (seqPrefix a n)

/-- Unfolding identity for `stickLengths`. -/
theorem stickLengths_def (a : ℕ → UnitAddCircle) (n : ℕ) :
    stickLengths a n = tupleStickLengths (seqPrefix a n) := by rfl

/-- The set of circle sticks after the first `n` points of `a : ℕ → UnitAddCircle`. -/
noncomputable def circleSticks (a : ℕ → UnitAddCircle) (n : ℕ) : Finset (Set UnitAddCircle) :=
  tupleCircleSticks (seqPrefix a n)

/-- Unfolding identity for `circleSticks`. -/
theorem circleSticks_def (a : ℕ → UnitAddCircle) (n : ℕ) :
    circleSticks a n = tupleCircleSticks (seqPrefix a n) := by rfl

/-- The longest stick length after `n` points of `a : ℕ → UnitAddCircle`. -/
noncomputable def stickMax (a : ℕ → UnitAddCircle) (n : ℕ) : ℝ :=
  tupleStickMax (seqPrefix a n)

/-- Unfolding identity for `stickMax`. -/
theorem stickMax_def (a : ℕ → UnitAddCircle) (n : ℕ) :
    stickMax a n = tupleStickMax (seqPrefix a n) := by rfl

/-- The shortest stick length after `n` points of `a : ℕ → UnitAddCircle`. -/
noncomputable def stickMin (a : ℕ → UnitAddCircle) (n : ℕ) : ℝ :=
  tupleStickMin (seqPrefix a n)

/-- Unfolding identity for `stickMin`. -/
theorem stickMin_def (a : ℕ → UnitAddCircle) (n : ℕ) :
    stickMin a n = tupleStickMin (seqPrefix a n) := by rfl

/-- The ratio of longest to shortest stick after `n` points of `a : ℕ → UnitAddCircle`. -/
noncomputable def stickRatio (a : ℕ → UnitAddCircle) (n : ℕ) : ℝ :=
  tupleStickRatio (seqPrefix a n)

/-- Unfolding identity for `stickRatio`. -/
theorem stickRatio_def (a : ℕ → UnitAddCircle) (n : ℕ) :
    stickRatio a n = stickMax a n / stickMin a n := by rfl

/-- Cardinality of `stickLengths a n` is `n`. -/
@[simp]
theorem card_stickLengths (a : ℕ → UnitAddCircle) (n : ℕ) : (stickLengths a n).card = n :=
  card_tupleStickLengths (seqPrefix a n)

/-- Sum of `stickLengths a n` is `1` whenever `1 ≤ n`. -/
theorem sum_stickLengths {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) :
    (stickLengths a n).sum = 1 :=
  sum_tupleStickLengths hn (seqPrefix a n)

/-- Every stick length in `stickLengths a n` is at most `stickMax a n`. -/
theorem le_stickMax_of_mem {a : ℕ → UnitAddCircle} {n : ℕ} {x : ℝ} (hx : x ∈ stickLengths a n) :
    x ≤ stickMax a n :=
  le_tupleStickMax_of_mem hx

/-- `stickMin a n` is at most every stick length in `stickLengths a n`. -/
theorem stickMin_le_of_mem {a : ℕ → UnitAddCircle} {n : ℕ} {x : ℝ} (hx : x ∈ stickLengths a n) :
    stickMin a n ≤ x :=
  tupleStickMin_le_of_mem hx

/-- `stickMin a n` is always nonnegative. -/
theorem stickMin_nonneg (a : ℕ → UnitAddCircle) (n : ℕ) : 0 ≤ stickMin a n :=
  tupleStickMin_nonneg (seqPrefix a n)

/-- For `1 ≤ n`, `stickMin a n ≤ 1 / n`. -/
theorem stickMin_le_one_div {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) :
    stickMin a n ≤ 1 / (n : ℝ) :=
  tupleStickMin_le_one_div hn (seqPrefix a n)

/-- For `1 ≤ n`, `stickMin a n` belongs to `stickLengths a n`. -/
theorem stickMin_mem {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) :
    stickMin a n ∈ stickLengths a n :=
  tupleStickMin_mem hn (seqPrefix a n)

/-- For `1 ≤ n`, `stickMin a n ≤ 1`. -/
theorem stickMin_le_one {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) :
    stickMin a n ≤ 1 :=
  le_one_of_mem_tupleStickLengths (stickMin_mem hn)

/-- For `1 ≤ n` and injective `a`, `0 < stickMin a n`. -/
theorem stickMin_pos {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ} (hn : 1 ≤ n) :
    0 < stickMin a n :=
  tupleStickMin_pos hn (fun _ _ h ↦ Fin.ext (ha h))

/-- For `1 ≤ n`, `1 / n ≤ stickMax a n`. -/
theorem one_div_le_stickMax (a : ℕ → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ≤ stickMax a n :=
  one_div_le_tupleStickMax hn (seqPrefix a n)

/-- For `1 ≤ n` and injective `a`, `1 ≤ stickRatio a n`. -/
theorem one_le_stickRatio {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ}
    (hn : 1 ≤ n) : 1 ≤ stickRatio a n :=
  one_le_tupleStickRatio hn (fun _ _ h ↦ Fin.ext (ha h))

private theorem tupleStickLengths_cast {m n : ℕ} (h : m = n) (pts : Fin n → UnitAddCircle) :
    tupleStickLengths (fun i : Fin m ↦ pts ⟨i.1, h ▸ i.2⟩) = tupleStickLengths pts := by
  subst h; rfl

/-- Coherent finite-chain realization: any valid finite chain of `N ≥ 1` positive binary stick
splits starting from `{1}` is realized by an injective tuple `a : Fin N → UnitAddCircle`. -/
theorem exists_finSeq_of_stickChain {N : ℕ} (hN : 1 ≤ N) (S : Fin N → Multiset ℝ)
    (h0 : S ⟨0, hN⟩ = {1})
    (hstep : ∀ (k : ℕ) (hk : k + 1 < N),
      ∃ L ∈ S ⟨k, Nat.lt_of_succ_lt hk⟩, ∃ p₁ > 0, ∃ p₂ > 0,
        p₁ + p₂ = L ∧ S ⟨k + 1, hk⟩ = (S ⟨k, Nat.lt_of_succ_lt hk⟩).erase L + {p₁, p₂}) :
    ∃ a : Fin N → UnitAddCircle, Function.Injective a ∧
      ∀ k : Fin N, tupleStickLengths (fun i : Fin (k.1 + 1) ↦ a ⟨i.1, by omega⟩) = S k := by
  induction N with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · refine ⟨fun _ ↦ 0, fun i j _ ↦ Fin.ext (by have hi := i.2; have hj := j.2; omega),
        fun k ↦ ?_⟩
      obtain rfl : k = ⟨0, hN⟩ := Fin.ext (by have hk := k.2; omega)
      simpa using h0.symm
    · obtain ⟨a₀, ha₀_inj, ha₀_eq⟩ := ih hM (fun j ↦ S ⟨j.1, Nat.lt_succ_of_lt j.2⟩) h0
        (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
      have ha₀_full : tupleStickLengths a₀ = S ⟨M - 1, by omega⟩ := by
        have hlast := ha₀_eq ⟨M - 1, by omega⟩
        rwa [tupleStickLengths_cast (by omega : M - 1 + 1 = M) a₀] at hlast
      obtain ⟨L, hL, p₁, hp₁, p₂, hp₂, hsum, hSM⟩ := hstep (M - 1) (by omega)
      rw [← ha₀_full] at hL hSM
      obtain ⟨q, hsnoc_inj, hsnoc_len⟩ :=
        exists_point_split_tupleStickLengths hM ha₀_inj hL hp₁ hp₂ hsum
      refine ⟨Fin.snoc a₀ q, hsnoc_inj, fun k ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.2) with hkM | hkM
      · have hpref : (fun i : Fin (k.1 + 1) ↦
            (Fin.snoc a₀ q : Fin (M + 1) → UnitAddCircle) ⟨i.1, by have := i.2; omega⟩) =
            fun i : Fin (k.1 + 1) ↦ a₀ ⟨i.1, lt_of_lt_of_le i.2 hkM⟩ := by
          ext i
          have hi : i.1 < M := lt_of_lt_of_le i.2 hkM
          have hidx : (⟨i.1, by have := i.2; omega⟩ : Fin (M + 1)) =
              Fin.castSucc (⟨i.1, hi⟩ : Fin M) := rfl
          rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ UnitAddCircle)]
        rw [hpref]; exact ha₀_eq ⟨k.1, hkM⟩
      · have hk1 : k.1 + 1 = M + 1 := by omega
        have hk_eq : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hkM
        have hM_eq : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = ⟨M - 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [tupleStickLengths_cast hk1 (Fin.snoc a₀ q), hsnoc_len, ← hSM, hk_eq, hM_eq]

/-- Coherent infinite-chain realization: any infinite sequence of positive binary stick splits
starting from `S 0 = {1}` is realized by an injective sequence `a : ℕ → UnitAddCircle`. -/
theorem exists_seq_of_stickChain (S : ℕ → Multiset ℝ) (h0 : S 0 = {1})
    (hstep : ∀ k : ℕ, ∃ L ∈ S k, ∃ p₁ > 0, ∃ p₂ > 0,
      p₁ + p₂ = L ∧ S (k + 1) = (S k).erase L + {p₁, p₂}) :
    ∃ a : ℕ → UnitAddCircle, Function.Injective a ∧ ∀ k : ℕ, stickLengths a (k + 1) = S k := by
  classical
  have hnext : ∀ (k : ℕ) (pts : Fin (k + 1) → UnitAddCircle),
      Function.Injective pts → tupleStickLengths pts = S k →
        ∃ q : UnitAddCircle, Function.Injective (Fin.snoc pts q) ∧
          tupleStickLengths (Fin.snoc pts q) = S (k + 1) := by
    intro k pts hinj hlen
    obtain ⟨L, hL, p₁, hp₁, p₂, hp₂, hsum, hSk⟩ := hstep k
    rw [← hlen] at hL hSk
    obtain ⟨q, hq_inj, hq_len⟩ :=
      exists_point_split_tupleStickLengths (by omega) hinj hL hp₁ hp₂ hsum
    exact ⟨q, hq_inj, hq_len.trans hSk.symm⟩
  let state : (k : ℕ) →
      { pts : Fin (k + 1) → UnitAddCircle //
          Function.Injective pts ∧ tupleStickLengths pts = S k } :=
    Nat.rec
      ⟨fun _ ↦ 0, fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j],
        (tupleStickLengths_one _).trans h0.symm⟩
      (fun k st ↦
        let hq := hnext k st.1 st.2.1 st.2.2
        ⟨Fin.snoc st.1 (Classical.choose hq), (Classical.choose_spec hq).1,
          (Classical.choose_spec hq).2⟩)
  let a : ℕ → UnitAddCircle := fun k ↦ (state k).1 (Fin.last k)
  have hcompat : ∀ (k i : ℕ) (hik : i ≤ k), (state k).1 ⟨i, by omega⟩ = a i := by
    intro k i hik
    induction k with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hik with rfl | hlt
      · rfl
      · have hidx : (⟨i, by omega⟩ : Fin (k + 2)) = Fin.castSucc (⟨i, hlt⟩ : Fin (k + 1)) := rfl
        have hst : (state (k + 1)).1 ⟨i, by omega⟩ =
            (Fin.snoc (state k).1 (Classical.choose (hnext k (state k).1 (state k).2.1
              (state k).2.2)) : Fin (k + 2) → UnitAddCircle) ⟨i, by omega⟩ := rfl
        rw [hst, hidx, Fin.snoc_castSucc (α := fun _ ↦ UnitAddCircle)]
        exact ih (by omega)
  have hpref : ∀ k : ℕ, seqPrefix a (k + 1) = (state k).1 := fun k ↦ by
    ext i; exact (hcompat k i.1 (Nat.le_of_lt_succ i.2)).symm
  refine ⟨a, fun i j hij ↦ ?_, fun k ↦ by rw [stickLengths, hpref k, (state k).2.2]⟩
  let K := max i j
  have hK : (state K).1 ⟨i, by omega⟩ = (state K).1 ⟨j, by omega⟩ := by
    rw [hcompat K i (le_max_left i j), hcompat K j (le_max_right i j), hij]
  exact Fin.mk.inj ((state K).2.1 hK)

/-- The circle stick at step `n` containing the next breakpoint `a n` (or `∅` if none). -/
noncomputable def brokenStick (a : ℕ → UnitAddCircle) (n : ℕ) : Set UnitAddCircle := by
  classical
  exact if h : ∃ S ∈ circleSticks a n, a n ∈ S then Classical.choose h else ∅

/-- The child sticks at step `n + 1` produced by splitting `brokenStick a n`. -/
noncomputable def childSticks (a : ℕ → UnitAddCircle) (n : ℕ) : Finset (Set UnitAddCircle) :=
  circleSticks a (n + 1) \ (circleSticks a n).erase (brokenStick a n)

/-- Complete structural characterization of `brokenStick a n` and `childSticks a n` for an
injective sequence `a` and `1 ≤ n`. -/
theorem brokenStick_and_childSticks_properties {a : ℕ → UnitAddCircle} (ha : Function.Injective a)
    {n : ℕ} (hn : 1 ≤ n) :
    brokenStick a n ∈ circleSticks a n ∧
      a n ∈ brokenStick a n ∧
      (childSticks a n).card = 2 ∧
      circleSticks a (n + 1) = (circleSticks a n).erase (brokenStick a n) ∪ childSticks a n ∧
      Disjoint ((circleSticks a n).erase (brokenStick a n)) (childSticks a n) ∧
      ⋃₀ (childSticks a n : Set (Set UnitAddCircle)) = brokenStick a n ∧
      (∀ C ∈ childSticks a n, 0 < (MeasureTheory.volume C).toReal) ∧
      ∑ C ∈ childSticks a n, (MeasureTheory.volume C).toReal =
        (MeasureTheory.volume (brokenStick a n)).toReal := by
  have hinj_succ : Function.Injective (Fin.snoc (seqPrefix a n) (a n)) := by
    rw [← seqPrefix_succ]; exact fun i j hij ↦ Fin.ext (ha hij)
  obtain ⟨S, hS_mem, han_S, hS_uniq, C₁, C₂, _, _, hne, _, hUnion, hv1, hv2, hvS, hfin, _⟩ :=
    exists_split_tupleCircleSticks_snoc hn hinj_succ
  have hex : ∃ T ∈ circleSticks a n, a n ∈ T := ⟨S, hS_mem, han_S⟩
  have hBS_eq : brokenStick a n = S := by
    classical
    simp only [brokenStick, hex, ↓reduceDIte]
    exact hS_uniq _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  have hDisj_rem : Disjoint ((circleSticks a n).erase S) ({C₁, C₂} : Finset _) := by
    rw [Finset.disjoint_right]
    intro X hX hX_er
    have hinj_n : Function.Injective (seqPrefix a n) := fun i j hij ↦ Fin.ext (ha hij)
    have hXS_disj : Disjoint X S := pairwiseDisjoint_tupleCircleSticks hn hinj_n
      (Finset.mem_of_mem_erase hX_er) hS_mem (Finset.ne_of_mem_erase hX_er)
    have hX_sub : X ⊆ S := by
      rw [← hUnion]
      rcases Finset.mem_insert.mp hX with rfl | hX2
      · exact Set.subset_union_left
      · rw [Finset.mem_singleton.mp hX2]; exact Set.subset_union_right
    have hX_empty : X = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun z hz ↦ Set.disjoint_left.mp hXS_disj hz (hX_sub hz))
    rcases Finset.mem_insert.mp hX with rfl | hX2
    · simp [hX_empty] at hv1
    · rw [Finset.mem_singleton.mp hX2] at hX_empty; simp [hX_empty] at hv2
  have hsucc_eq : circleSticks a (n + 1) = (circleSticks a n).erase S ∪ {C₁, C₂} := by
    rw [circleSticks_def a (n + 1), seqPrefix_succ, hfin, ← circleSticks_def]
  have hchild_eq : childSticks a n = {C₁, C₂} := by
    rw [childSticks, hsucc_eq, hBS_eq, Finset.union_sdiff_cancel_left hDisj_rem]
  rw [hBS_eq, hchild_eq]
  refine ⟨hS_mem, han_S, Finset.card_pair hne, hsucc_eq, hDisj_rem, by simpa using hUnion, ?_,
    by rw [Finset.sum_pair hne, hvS]⟩
  intro C hC
  rcases Finset.mem_insert.mp hC with rfl | hC2
  · exact hv1
  · rwa [Finset.mem_singleton.mp hC2]

/-- `brokenStick a n` belongs to `circleSticks a n` for injective `a` and `1 ≤ n`. -/
theorem brokenStick_mem {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ} (hn : 1 ≤ n) :
    brokenStick a n ∈ circleSticks a n := (brokenStick_and_childSticks_properties ha hn).1

/-- `a n` belongs to `brokenStick a n` for injective `a` and `1 ≤ n`. -/
theorem mem_brokenStick {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ} (hn : 1 ≤ n) :
    a n ∈ brokenStick a n := (brokenStick_and_childSticks_properties ha hn).2.1

/-- `childSticks a n` has cardinality `2` for injective `a` and `1 ≤ n`. -/
theorem card_childSticks {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ} (hn : 1 ≤ n) :
    (childSticks a n).card = 2 := (brokenStick_and_childSticks_properties ha hn).2.2.1

/-- `circleSticks a (n + 1)` replaces `brokenStick a n` by `childSticks a n`. -/
theorem circleSticks_succ_eq {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ}
    (hn : 1 ≤ n) :
    circleSticks a (n + 1) = (circleSticks a n).erase (brokenStick a n) ∪ childSticks a n :=
  (brokenStick_and_childSticks_properties ha hn).2.2.2.1

/-- The union of `childSticks a n` equals `brokenStick a n`. -/
theorem sUnion_childSticks {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ}
    (hn : 1 ≤ n) : ⋃₀ (childSticks a n : Set (Set UnitAddCircle)) = brokenStick a n :=
  (brokenStick_and_childSticks_properties ha hn).2.2.2.2.2.1

/-- Every stick in `childSticks a n` has strictly positive length. -/
theorem volume_pos_of_mem_childSticks {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ}
    (hn : 1 ≤ n) {C : Set UnitAddCircle} (hC : C ∈ childSticks a n) :
    0 < (MeasureTheory.volume C).toReal :=
  (brokenStick_and_childSticks_properties ha hn).2.2.2.2.2.2.1 C hC

/-- The lengths of `childSticks a n` sum to the length of `brokenStick a n`. -/
theorem sum_volume_childSticks {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ C ∈ childSticks a n, (MeasureTheory.volume C).toReal =
      (MeasureTheory.volume (brokenStick a n)).toReal :=
  (brokenStick_and_childSticks_properties ha hn).2.2.2.2.2.2.2

/-- Natural-number division `n / 2 < i` matches real division `(n : ℝ) / 2 < (i : ℝ)`. -/
theorem nat_div_two_lt_iff_real {n i : ℕ} : n / 2 < i ↔ (n : ℝ) / 2 < (i : ℝ) := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast (by omega : n / 2 < i ↔ n < 2 * i)

/-- The dyadic-window rescaled maximum stick length `sup {i * M_i(a) | n / 2 < i ≤ n}`
(or `0` at `n = 0`). -/
noncomputable def windowScaledMax (a : ℕ → UnitAddCircle) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.Ioc (n / 2) n).sup' ⟨n, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
      (fun i : ℕ ↦ (i : ℝ) * stickMax a i)
  else 0

/-- The dyadic-window rescaled minimum stick length `inf {i * m_i(a) | n / 2 < i ≤ n}`
(or `0` at `n = 0`). -/
noncomputable def windowScaledMin (a : ℕ → UnitAddCircle) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.Ioc (n / 2) n).inf' ⟨n, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
      (fun i : ℕ ↦ (i : ℝ) * stickMin a i)
  else 0

/-- Upper bound property of `windowScaledMax` on `Finset.Ioc (n / 2) n`. -/
theorem le_windowScaledMax {a : ℕ → UnitAddCircle} {n i : ℕ} (hi : i ∈ Finset.Ioc (n / 2) n) :
    (i : ℝ) * stickMax a i ≤ windowScaledMax a n := by
  have hn : 1 ≤ n := by have := (Finset.mem_Ioc.mp hi).1; have := (Finset.mem_Ioc.mp hi).2; omega
  simpa [windowScaledMax, hn] using
    Finset.le_sup' (f := fun j : ℕ ↦ (j : ℝ) * stickMax a j) hi

/-- Attainment of `windowScaledMax a n` on `Finset.Ioc (n / 2) n` for `1 ≤ n`. -/
theorem exists_mem_Ioc_eq_windowScaledMax (a : ℕ → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i ∈ Finset.Ioc (n / 2) n, (i : ℝ) * stickMax a i = windowScaledMax a n := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup'
    (⟨n, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩ : (Finset.Ioc (n / 2) n).Nonempty)
    (fun j : ℕ ↦ (j : ℝ) * stickMax a j)
  exact ⟨i, hi, by simpa [windowScaledMax, hn] using heq.symm⟩

/-- Lower bound property of `windowScaledMin` on `Finset.Ioc (n / 2) n`. -/
theorem windowScaledMin_le {a : ℕ → UnitAddCircle} {n i : ℕ} (hi : i ∈ Finset.Ioc (n / 2) n) :
    windowScaledMin a n ≤ (i : ℝ) * stickMin a i := by
  have hn : 1 ≤ n := by have := (Finset.mem_Ioc.mp hi).1; have := (Finset.mem_Ioc.mp hi).2; omega
  simpa [windowScaledMin, hn] using
    Finset.inf'_le (f := fun j : ℕ ↦ (j : ℝ) * stickMin a j) hi

/-- Attainment of `windowScaledMin a n` on `Finset.Ioc (n / 2) n` for `1 ≤ n`. -/
theorem exists_mem_Ioc_eq_windowScaledMin (a : ℕ → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i ∈ Finset.Ioc (n / 2) n, (i : ℝ) * stickMin a i = windowScaledMin a n := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf'
    (⟨n, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩ : (Finset.Ioc (n / 2) n).Nonempty)
    (fun j : ℕ ↦ (j : ℝ) * stickMin a j)
  exact ⟨i, hi, by simpa [windowScaledMin, hn] using heq.symm⟩

/-- Equivalence of infinite sequences producing the same stick lengths at every step `n ≥ 1`. -/
def StickLengthEquiv (a b : ℕ → UnitAddCircle) : Prop :=
  ∀ n ≥ 1, stickLengths a n = stickLengths b n

/-- Unfolding identity for `StickLengthEquiv`. -/
theorem stickLengthEquiv_def (a b : ℕ → UnitAddCircle) :
    StickLengthEquiv a b ↔ ∀ n ≥ 1, stickLengths a n = stickLengths b n := by rfl

/-- Simultaneous strict optimality bounds `ρ_n(a) < 2`, `n M_n(a) < 1 / log 2`, and
`1 / (2 log 2) < n m_n(a)` for all `n ≥ 1`. -/
def SatisfiesAllThreeBounds (a : ℕ → UnitAddCircle) : Prop :=
  ∀ n ≥ 1, stickRatio a n < 2 ∧
    (n : ℝ) * stickMax a n < 1 / Real.log 2 ∧
    1 / (2 * Real.log 2) < (n : ℝ) * stickMin a n

/-- Unfolding identity for `SatisfiesAllThreeBounds`. -/
theorem satisfiesAllThreeBounds_def (a : ℕ → UnitAddCircle) :
    SatisfiesAllThreeBounds a ↔
      ∀ n ≥ 1, stickRatio a n < 2 ∧
        (n : ℝ) * stickMax a n < 1 / Real.log 2 ∧
        1 / (2 * Real.log 2) < (n : ℝ) * stickMin a n := by rfl

/-- An infinite sequence `a` is greedy stick-breaking if it is injective and at every step `n ≥ 1`
breaks a longest stick into two pieces, each at most every remaining stick and at least half of
every remaining stick. -/
def IsGreedyStickBreaking (a : ℕ → UnitAddCircle) : Prop :=
  Function.Injective a ∧
    ∀ n ≥ 1,
      (MeasureTheory.volume (brokenStick a n)).toReal = stickMax a n ∧
        ∀ C ∈ childSticks a n, ∀ R ∈ (circleSticks a n).erase (brokenStick a n),
          (MeasureTheory.volume C).toReal ≤ (MeasureTheory.volume R).toReal ∧
            (MeasureTheory.volume R).toReal / 2 ≤ (MeasureTheory.volume C).toReal

/-- Unfolding identity for `IsGreedyStickBreaking`. -/
theorem isGreedyStickBreaking_def (a : ℕ → UnitAddCircle) :
    IsGreedyStickBreaking a ↔
      Function.Injective a ∧
        ∀ n ≥ 1,
          (MeasureTheory.volume (brokenStick a n)).toReal = stickMax a n ∧
            ∀ C ∈ childSticks a n, ∀ R ∈ (circleSticks a n).erase (brokenStick a n),
              (MeasureTheory.volume C).toReal ≤ (MeasureTheory.volume R).toReal ∧
                (MeasureTheory.volume R).toReal / 2 ≤ (MeasureTheory.volume C).toReal := by rfl

/-- Characterization of `IsGreedyStickBreaking` purely in terms of the stick-length multisets
`stickLengths a n` and `stickLengths a (n + 1)`. -/
private theorem multiset_map_erase' {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {s : Multiset α} {a : α} (ha : a ∈ s) :
    (s.erase a).map f = (s.map f).erase (f a) := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha; simp

theorem isGreedyStickBreaking_iff_stickLengths (a : ℕ → UnitAddCircle) :
    IsGreedyStickBreaking a ↔
      ∀ n ≥ 1, ∃ p₁ > 0, ∃ p₂ > 0,
        p₁ + p₂ = stickMax a n ∧
          stickLengths a (n + 1) = (stickLengths a n).erase (stickMax a n) + {p₁, p₂} ∧
          ∀ r ∈ (stickLengths a n).erase (stickMax a n),
            p₁ ≤ r ∧ p₂ ≤ r ∧ r / 2 ≤ p₁ ∧ r / 2 ≤ p₂ := by
  let vol : Set UnitAddCircle → ℝ := fun A ↦ (MeasureTheory.volume A).toReal
  have hstep_geom : ∀ (ha : Function.Injective a) {n : ℕ} (hn : 1 ≤ n),
      ∃ C₁ C₂ : Set UnitAddCircle,
        childSticks a n = {C₁, C₂} ∧ 0 < vol C₁ ∧ 0 < vol C₂ ∧
          vol C₁ + vol C₂ = vol (brokenStick a n) ∧
          stickLengths a (n + 1) =
            (stickLengths a n).erase (vol (brokenStick a n)) + {vol C₁, vol C₂} ∧
          ((circleSticks a n).erase (brokenStick a n)).val.map vol =
            (stickLengths a n).erase (vol (brokenStick a n)) := by
    intro ha n hn
    obtain ⟨hBS_mem, _, hcard2, hsucc, hdisj, _, hcpos, hcsum⟩ :=
      brokenStick_and_childSticks_properties ha hn
    obtain ⟨C₁, C₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hinj_n : Function.Injective (seqPrefix a n) := fun i j h ↦ Fin.ext (ha h)
    have hinj_s : Function.Injective (seqPrefix a (n + 1)) := fun i j h ↦ Fin.ext (ha h)
    have hrem : ((circleSticks a n).erase (brokenStick a n)).val.map vol =
        (stickLengths a n).erase (vol (brokenStick a n)) := by
      rw [Finset.erase_val, multiset_map_erase' vol hBS_mem, circleSticks,
        map_volume_tupleCircleSticks hn hinj_n, ← stickLengths]
    have hdu : ((circleSticks a n).erase (brokenStick a n) ∪ childSticks a n).val =
        ((circleSticks a n).erase (brokenStick a n)).val + (childSticks a n).val := by
      rw [← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
    have hpval : ({C₁, C₂} : Finset (Set UnitAddCircle)).val = {C₁, C₂} := by
      have hnot : C₁ ∉ ({C₂} : Finset _) := Finset.notMem_singleton.mpr hne
      rw [← Finset.cons_eq_insert C₁ {C₂} hnot, Finset.cons_val, Finset.singleton_val]
      rfl
    refine ⟨C₁, C₂, hpair, hcpos C₁ (by simp [hpair]), hcpos C₂ (by simp [hpair]),
      by simpa [hpair, Finset.sum_pair hne, vol] using hcsum, ?_, hrem⟩
    rw [stickLengths_def a (n + 1), ← map_volume_tupleCircleSticks (by omega) hinj_s,
      ← circleSticks_def, hsucc, hdu, Multiset.map_add, hrem, hpair, hpval]
    simp [vol]
  constructor
  · rintro ⟨ha, hgreedy⟩ n hn
    obtain ⟨C₁, C₂, hpair, hv1, hv2, hvS, hlen, hrem⟩ := hstep_geom ha hn
    obtain ⟨hBS_max, hbounds⟩ := hgreedy n hn
    change vol (brokenStick a n) = stickMax a n at hBS_max
    rw [hBS_max] at hvS hlen hrem
    refine ⟨vol C₁, hv1, vol C₂, hv2, hvS, hlen, fun r hr ↦ ?_⟩
    rw [← hrem, Multiset.mem_map] at hr
    obtain ⟨R, hR, rfl⟩ := hr
    exact ⟨(hbounds C₁ (by simp [hpair]) R hR).1, (hbounds C₂ (by simp [hpair]) R hR).1,
      (hbounds C₁ (by simp [hpair]) R hR).2, (hbounds C₂ (by simp [hpair]) R hR).2⟩
  · intro hcond
    have hall_pos : ∀ m ≥ 1, ∀ L ∈ stickLengths a m, 0 < L := by
      intro m hm; induction m with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [stickLengths]
        · obtain ⟨p₁, hp₁, p₂, hp₂, _, hlen_k, _⟩ := hcond k hk
          rw [hlen_k]; intro x hx
          rcases Multiset.mem_add.mp hx with hx1 | hx2
          · exact ih hk x (Multiset.mem_of_mem_erase hx1)
          · rcases Multiset.mem_cons.mp hx2 with rfl | hx3
            · exact hp₁
            · rwa [Multiset.mem_singleton.mp hx3]
    have ha : Function.Injective a := fun i j hij ↦ by
      let m := max i j + 1
      have hinj_m := (forall_pos_tupleStickLengths_iff_injective (seqPrefix a m)).mp
        (hall_pos m (by omega))
      exact Fin.mk.inj (hinj_m (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij)
    refine ⟨ha, fun n hn ↦ ?_⟩
    obtain ⟨C₁, C₂, hpair, _, _, _, hgeom_len, hrem⟩ := hstep_geom ha hn
    obtain ⟨p₁, hp₁, p₂, hp₂, hsum_M, hhyp_len, hbounds⟩ := hcond n hn
    have hBS_max : vol (brokenStick a n) = stickMax a n := by
      by_contra hne_max
      have hk_pos : 1 ≤ Multiset.count (stickMax a n) (stickLengths a n) :=
        Multiset.count_pos.mpr (tupleStickMax_mem hn (seqPrefix a n))
      have hc := congrArg (Multiset.count (stickMax a n)) (hgeom_len.symm.trans hhyp_len)
      have hp_zero : Multiset.count (stickMax a n) ({p₁, p₂} : Multiset ℝ) = 0 :=
        Multiset.count_eq_zero.mpr (by simp; constructor <;> linarith)
      rw [Multiset.count_add, Multiset.count_erase_of_ne (Ne.symm hne_max),
        Multiset.count_add, Multiset.count_erase_self, hp_zero, add_zero] at hc
      omega
    have hpair_eq : ({vol C₁, vol C₂} : Multiset ℝ) = {p₁, p₂} :=
      add_left_cancel (by rw [← hgeom_len, hhyp_len, hBS_max])
    refine ⟨hBS_max, fun C hC R hR ↦ ?_⟩
    have hR_mem : vol R ∈ (stickLengths a n).erase (stickMax a n) := by
      rw [← hBS_max, ← hrem]; exact Multiset.mem_map_of_mem vol hR
    obtain ⟨h1, h2, h3, h4⟩ := hbounds (vol R) hR_mem
    have hC_vol : vol C = p₁ ∨ vol C = p₂ := by
      have hv_in : vol C ∈ ({p₁, p₂} : Multiset ℝ) := by
        rw [← hpair_eq]; rcases Finset.mem_insert.mp (hpair ▸ hC) with rfl | hC2
        · simp
        · rw [Finset.mem_singleton.mp hC2]; simp
      simpa using hv_in
    rcases hC_vol with hCp1 | hCp2 <;> exact ⟨by linarith, by linarith⟩

/-- Stick lengths of the length-`k` prefix of `a : Fin N → UnitAddCircle`. -/
noncomputable def finStickLengths {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) :
    Multiset ℝ := tupleStickLengths (finPrefix a k hk)

/-- Unfolding identity for `finStickLengths`. -/
theorem finStickLengths_def {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) :
    finStickLengths a k hk = tupleStickLengths (finPrefix a k hk) := by rfl

/-- Longest stick length of the length-`k` prefix of `a : Fin N → UnitAddCircle`. -/
noncomputable def finStickMax {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) : ℝ :=
  tupleStickMax (finPrefix a k hk)

/-- Unfolding identity for `finStickMax`. -/
theorem finStickMax_def {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) :
    finStickMax a k hk = tupleStickMax (finPrefix a k hk) := by rfl

/-- Shortest stick length of the length-`k` prefix of `a : Fin N → UnitAddCircle`. -/
noncomputable def finStickMin {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) : ℝ :=
  tupleStickMin (finPrefix a k hk)

/-- Unfolding identity for `finStickMin`. -/
theorem finStickMin_def {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) :
    finStickMin a k hk = tupleStickMin (finPrefix a k hk) := by rfl

/-- Stick ratio of the length-`k` prefix of `a : Fin N → UnitAddCircle`. -/
noncomputable def finStickRatio {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) : ℝ :=
  tupleStickRatio (finPrefix a k hk)

/-- Unfolding identity for `finStickRatio`. -/
theorem finStickRatio_def {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) :
    finStickRatio a k hk = finStickMax a k hk / finStickMin a k hk := by rfl

/-- Cardinality of `finStickLengths a k hk` is `k`. -/
@[simp]
theorem card_finStickLengths {N : ℕ} (a : Fin N → UnitAddCircle) (k : ℕ) (hk : k ≤ N) :
    (finStickLengths a k hk).card = k :=
  card_tupleStickLengths (finPrefix a k hk)

/-- Sum of `finStickLengths a k hk` is `1` whenever `1 ≤ k`. -/
theorem sum_finStickLengths {N : ℕ} (a : Fin N → UnitAddCircle) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ N) : (finStickLengths a k hk).sum = 1 :=
  sum_tupleStickLengths hk1 (finPrefix a k hk)

/-- Every stick length in `finStickLengths a k hk` is at most `finStickMax a k hk`. -/
theorem le_finStickMax_of_mem {N : ℕ} {a : Fin N → UnitAddCircle} {k : ℕ} {hk : k ≤ N} {x : ℝ}
    (hx : x ∈ finStickLengths a k hk) : x ≤ finStickMax a k hk :=
  le_tupleStickMax_of_mem hx

/-- `finStickMin a k hk` is at most every stick length in `finStickLengths a k hk`. -/
theorem finStickMin_le_of_mem {N : ℕ} {a : Fin N → UnitAddCircle} {k : ℕ} {hk : k ≤ N} {x : ℝ}
    (hx : x ∈ finStickLengths a k hk) : finStickMin a k hk ≤ x :=
  tupleStickMin_le_of_mem hx

/-- Maximum rescaled stick length `max_{1 ≤ i ≤ N} i * M_i(a)` across all prefixes of `a`
(or `0` when `N = 0`). -/
noncomputable def prefixScaledMax {N : ℕ} (a : Fin N → UnitAddCircle) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).attach.sup' ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩, Finset.mem_attach _ _⟩
      (fun x ↦ (x.1 : ℝ) * finStickMax a x.1 (Finset.mem_Icc.mp x.2).2)
  else 0

/-- Minimum rescaled stick length `min_{1 ≤ i ≤ N} i * m_i(a)` across all prefixes of `a`
(or `0` when `N = 0`). -/
noncomputable def prefixScaledMin {N : ℕ} (a : Fin N → UnitAddCircle) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).attach.inf' ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩, Finset.mem_attach _ _⟩
      (fun x ↦ (x.1 : ℝ) * finStickMin a x.1 (Finset.mem_Icc.mp x.2).2)
  else 0

/-- Maximum stick ratio `max_{1 ≤ i ≤ N} ρ_i(a)` across all prefixes of `a`
(or `0` when `N = 0`). -/
noncomputable def prefixMaxRatio {N : ℕ} (a : Fin N → UnitAddCircle) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).attach.sup' ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩, Finset.mem_attach _ _⟩
      (fun x ↦ finStickRatio a x.1 (Finset.mem_Icc.mp x.2).2)
  else 0

/-- Every prefix rescaled maximum `(i : ℝ) * finStickMax a i hiN` (`1 ≤ i ≤ N`) is at most
`prefixScaledMax a`. -/
theorem le_prefixScaledMax {N : ℕ} (a : Fin N → UnitAddCircle) {i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ N) : (i : ℝ) * finStickMax a i hiN ≤ prefixScaledMax a := by
  have hN : 1 ≤ N := hi1.trans hiN
  simpa [prefixScaledMax, hN] using Finset.le_sup'
    (f := fun y : {j // j ∈ Finset.Icc 1 N} ↦
      (y.1 : ℝ) * finStickMax a y.1 (Finset.mem_Icc.mp y.2).2)
    (Finset.mem_attach _ ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiN⟩⟩)

/-- Upper-bound characterization for `prefixScaledMax a` when `1 ≤ N`. -/
theorem prefixScaledMax_le_iff {N : ℕ} (hN : 1 ≤ N) {a : Fin N → UnitAddCircle} {c : ℝ} :
    prefixScaledMax a ≤ c ↔
      ∀ (i : ℕ), 1 ≤ i → (hiN : i ≤ N) → (i : ℝ) * finStickMax a i hiN ≤ c := by
  constructor
  · intro h i hi1 hiN
    exact (le_prefixScaledMax a hi1 hiN).trans h
  · intro h
    simp only [prefixScaledMax, hN, ↓reduceDIte]
    exact Finset.sup'_le _ _ (fun x _ ↦ h x.1 (Finset.mem_Icc.mp x.2).1 (Finset.mem_Icc.mp x.2).2)

/-- `prefixScaledMin a` is at most `(i : ℝ) * finStickMin a i hiN` for every `1 ≤ i ≤ N`. -/
theorem prefixScaledMin_le {N : ℕ} (a : Fin N → UnitAddCircle) {i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ N) : prefixScaledMin a ≤ (i : ℝ) * finStickMin a i hiN := by
  have hN : 1 ≤ N := hi1.trans hiN
  simpa [prefixScaledMin, hN] using Finset.inf'_le
    (f := fun y : {j // j ∈ Finset.Icc 1 N} ↦
      (y.1 : ℝ) * finStickMin a y.1 (Finset.mem_Icc.mp y.2).2)
    (Finset.mem_attach _ ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiN⟩⟩)

/-- Lower-bound characterization for `prefixScaledMin a` when `1 ≤ N`. -/
theorem le_prefixScaledMin_iff {N : ℕ} (hN : 1 ≤ N) {a : Fin N → UnitAddCircle} {c : ℝ} :
    c ≤ prefixScaledMin a ↔
      ∀ (i : ℕ), 1 ≤ i → (hiN : i ≤ N) → c ≤ (i : ℝ) * finStickMin a i hiN := by
  constructor
  · intro h i hi1 hiN
    exact h.trans (prefixScaledMin_le a hi1 hiN)
  · intro h
    simp only [prefixScaledMin, hN, ↓reduceDIte]
    exact Finset.le_inf' _ _ (fun x _ ↦ h x.1 (Finset.mem_Icc.mp x.2).1 (Finset.mem_Icc.mp x.2).2)

/-- Every prefix stick ratio `finStickRatio a i hiN` (`1 ≤ i ≤ N`) is at most `prefixMaxRatio a`. -/
theorem le_prefixMaxRatio {N : ℕ} (a : Fin N → UnitAddCircle) {i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ N) : finStickRatio a i hiN ≤ prefixMaxRatio a := by
  have hN : 1 ≤ N := hi1.trans hiN
  simpa [prefixMaxRatio, hN] using Finset.le_sup'
    (f := fun y : {j // j ∈ Finset.Icc 1 N} ↦ finStickRatio a y.1 (Finset.mem_Icc.mp y.2).2)
    (Finset.mem_attach _ ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiN⟩⟩)

/-- Strict upper-bound characterization for `prefixMaxRatio a` when `1 ≤ N`. -/
theorem prefixMaxRatio_lt_iff {N : ℕ} (hN : 1 ≤ N) {a : Fin N → UnitAddCircle} {c : ℝ} :
    prefixMaxRatio a < c ↔ ∀ (i : ℕ), 1 ≤ i → (hiN : i ≤ N) → finStickRatio a i hiN < c := by
  constructor
  · intro h i hi1 hiN
    exact (le_prefixMaxRatio a hi1 hiN).trans_lt h
  · intro h
    simp only [prefixMaxRatio, hN, ↓reduceDIte]
    exact (Finset.sup'_lt_iff _).mpr
      (fun x _ ↦ h x.1 (Finset.mem_Icc.mp x.2).1 (Finset.mem_Icc.mp x.2).2)

/-- Equivalence of finite sequences producing the same stick-length multisets at every prefix
`1 ≤ k ≤ N`. -/
def FinStickLengthEquiv {N : ℕ} (a b : Fin N → UnitAddCircle) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → (hkN : k ≤ N) → finStickLengths a k hkN = finStickLengths b k hkN

/-- Unfolding identity for `FinStickLengthEquiv`. -/
theorem finStickLengthEquiv_def {N : ℕ} (a b : Fin N → UnitAddCircle) :
    FinStickLengthEquiv a b ↔
      ∀ (k : ℕ), 1 ≤ k → (hkN : k ≤ N) → finStickLengths a k hkN = finStickLengths b k hkN := by
  rfl

/-- Finite greedy stick-breaking predicate on `a : Fin N → UnitAddCircle`: injectivity, ratio
bounded by `2` at all prefixes, and greedy longest-stick splitting at every step `1 ≤ k < N`. -/
def IsGreedyFinStickBreaking {N : ℕ} (a : Fin N → UnitAddCircle) : Prop :=
  Function.Injective a ∧
    (∀ (k : ℕ), 1 ≤ k → (hkN : k ≤ N) → finStickRatio a k hkN ≤ 2) ∧
    ∀ (k : ℕ), 1 ≤ k → (hk : k + 1 ≤ N) →
      ∃ p₁ > 0, ∃ p₂ > 0,
        p₁ + p₂ = finStickMax a k (Nat.le_of_succ_le hk) ∧
          finStickLengths a (k + 1) hk =
            (finStickLengths a k (Nat.le_of_succ_le hk)).erase
              (finStickMax a k (Nat.le_of_succ_le hk)) + {p₁, p₂} ∧
          ∀ r ∈ (finStickLengths a k (Nat.le_of_succ_le hk)).erase
              (finStickMax a k (Nat.le_of_succ_le hk)),
            p₁ ≤ r ∧ p₂ ≤ r ∧ r / 2 ≤ p₁ ∧ r / 2 ≤ p₂

/-- Unfolding identity for `IsGreedyFinStickBreaking`. -/
theorem isGreedyFinStickBreaking_def {N : ℕ} (a : Fin N → UnitAddCircle) :
    IsGreedyFinStickBreaking a ↔
      Function.Injective a ∧
        (∀ (k : ℕ), 1 ≤ k → (hkN : k ≤ N) → finStickRatio a k hkN ≤ 2) ∧
        ∀ (k : ℕ), 1 ≤ k → (hk : k + 1 ≤ N) →
          ∃ p₁ > 0, ∃ p₂ > 0,
            p₁ + p₂ = finStickMax a k (Nat.le_of_succ_le hk) ∧
              finStickLengths a (k + 1) hk =
                (finStickLengths a k (Nat.le_of_succ_le hk)).erase
                  (finStickMax a k (Nat.le_of_succ_le hk)) + {p₁, p₂} ∧
              ∀ r ∈ (finStickLengths a k (Nat.le_of_succ_le hk)).erase
                  (finStickMax a k (Nat.le_of_succ_le hk)),
                p₁ ≤ r ∧ p₂ ≤ r ∧ r / 2 ≤ p₁ ∧ r / 2 ≤ p₂ := by rfl


end Papers.arxiv_2610_05067
