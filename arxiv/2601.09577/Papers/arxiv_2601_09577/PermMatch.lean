module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nazmul Alam Shanto, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Permutation Matching Under Parikh Budgets: Linear-Time Detection,
   Packing, and Disjoint Selection", arXiv:2601.09577, https://arxiv.org/abs/2601.09577.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2601_09577.Prelims

/-!
# Linear-Time Permutation Matching via Parikh-Difference Maintenance

This module formalizes Section 3 (`sec:perm`, `main.tex:272-397`) of Shanto, Rahat, and Hasan,
*Permutation Matching Under Parikh Budgets: Linear-Time Detection, Packing, and Disjoint Selection*
(`arXiv:2601.09577`).

## Main definitions

* `Papers.arxiv_2601_09577.PermState`: maintained state `(Δ, nz)` consisting of the
  Parikh-difference vector `Δ : α → ℤ` and nonzero coordinate counter `nz : ℕ`.
* `Papers.arxiv_2601_09577.permMatchDecide`: Algorithm 1 (`alg:perm`, `main.tex:310-352`)
  deciding whether some length-`m` window of `T` is a permutation of `P`.
* `Papers.arxiv_2601_09577.permMatchAll`: the match-enumeration variant of Algorithm 1
  (Remark, `main.tex:393-396`) returning all match start indices in strictly increasing order.
* `Papers.arxiv_2601_09577.permMatchDecideTimed`: `Cslib.Algorithms.Lean.TimeM ℕ` instrumented
  version of Algorithm 1 recording the abstract operation count `O(n + σ)`.

## Main results

* `permMatchDecide_eq_true_iff` (Theorem 1, `thm:perm-correct`, `main.tex:355-358`): Algorithm 1
  returns `true` if and only if there exists `i` with `0 ≤ i ≤ n - m` and
  `freq (window T i m) = freq P`.
* `permMatchDecide_eq_true_iff_perm`: equivalent formulation in terms of `List.Perm`.
* `mem_permMatchAll_iff`, `permMatchAll_toFinset`, `pairwise_lt_permMatchAll`: correctness and
  strict monotonicity of the all-matches enumeration variant.
-/

public section

namespace Papers.arxiv_2601_09577

open Cslib.Algorithms.Lean

/-- Maintained state `(Δ, nz)` of Algorithm 1 (`main.tex:280-289`): the Parikh-difference vector
`Δ : α → ℤ` and the count `nz` of nonzero coordinates. -/
@[ext]
structure PermState (α : Type*) where
  /-- Current Parikh-difference vector `Δ(c) = freq(W_i)(c) - freq(P)(c)`. -/
  delta : α → ℤ
  /-- Maintained count of symbols `c` with `Δ(c) ≠ 0`. -/
  nz : ℕ

section StepPrimitives

variable {α : Type*} [DecidableEq α]

/-- Single `±1` coordinate update of `(Δ, nz)` using the zero-crossing primitive
(`main.tex:295-302`). -/
def PermState.step (st : PermState α) (c : α) (δ : ℤ) : PermState α where
  delta := updateDelta st.delta c δ
  nz := updateNz st.nz (st.delta c) (st.delta c + δ)

/-- One sliding-window shift from `W_i` to `W_{i+1}` (`main.tex:337-347`): remove outgoing `T[i]`
and insert incoming `T[i + m]`. -/
def permShift (T : List α) (m i : ℕ) (st : PermState α) : PermState α :=
  if h : i + m < T.length then
    (st.step (T[i]'(by omega)) (-1)).step (T[i + m]'h) 1
  else
    st

/-- Decision loop of Algorithm 1 (`main.tex:332-351`): starting at window index `i` with `steps`
remaining shifts, returns `true` iff `nz = 0` at `i` or at some subsequent shifted window. -/
def permSlideDecide (T : List α) (m : ℕ) : ℕ → ℕ → PermState α → Bool
  | 0, _, st => decide (st.nz = 0)
  | steps + 1, i, st =>
    if st.nz = 0 then true
    else permSlideDecide T m steps (i + 1) (permShift T m i st)

/-- Enumeration loop for Algorithm 1 (Remark, `main.tex:393-396`): collects all match indices from
`i` through `i + steps` in strictly increasing order. -/
def permSlideAll (T : List α) (m : ℕ) : ℕ → ℕ → PermState α → List ℕ
  | 0, i, st => if st.nz = 0 then [i] else []
  | steps + 1, i, st =>
    let rest := permSlideAll T m steps (i + 1) (permShift T m i st)
    if st.nz = 0 then i :: rest else rest

/-- `TimeM ℕ`-instrumented version of `permSlideDecide`, charging 2 coordinate updates + 1 check
(3 operations) per shift step (`main.tex:387-388`). -/
def permSlideDecideTimed (T : List α) (m : ℕ) : ℕ → ℕ → PermState α → TimeM ℕ Bool
  | 0, _, st => do
    TimeM.tick 1
    return decide (st.nz = 0)
  | steps + 1, i, st => do
    TimeM.tick 1
    if st.nz = 0 then
      return true
    else
      TimeM.tick 2
      permSlideDecideTimed T m steps (i + 1) (permShift T m i st)

private theorem permSlideDecideTimed_spec (T : List α) (m : ℕ) :
    ∀ (steps i : ℕ) (st : PermState α),
      (permSlideDecideTimed T m steps i st).ret = permSlideDecide T m steps i st ∧
      (permSlideDecideTimed T m steps i st).time ≤ 3 * steps + 1
  | 0, _, st => by
    simp [permSlideDecideTimed, permSlideDecide]
  | steps + 1, i, st => by
    simp only [permSlideDecideTimed, permSlideDecide]
    split_ifs with hnz
    · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure]
      exact ⟨trivial, by omega⟩
    · obtain ⟨hret, htime⟩ := permSlideDecideTimed_spec T m steps (i + 1) (permShift T m i st)
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      exact ⟨hret, by omega⟩

end StepPrimitives

section Algorithm1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Invariant: `st.nz` equals the number of nonzero entries of `st.delta`. -/
def PermState.Valid (st : PermState α) : Prop :=
  st.nz = nonzeroCount st.delta

omit [DecidableEq α] in
theorem PermState.valid_iff (st : PermState α) :
    st.Valid ↔ st.nz = nonzeroCount st.delta := by
  rfl

theorem PermState.Valid.step {st : PermState α} (h : st.Valid) (c : α) (δ : ℤ) :
    (st.step c δ).Valid := by
  rw [PermState.valid_iff] at h ⊢
  simp only [PermState.step]
  rw [h, nonzeroCount_updateDelta]

/-- Initialization of Algorithm 1 (`main.tex:316-323`): set `Δ(c) = -freq(P)(c)` and
`nz = |{c ∈ Σ : freq(P)(c) > 0}|`. -/
def permInitPattern (P : List α) : PermState α where
  delta := fun c ↦ -(freq P c : ℤ)
  nz := (Finset.univ.filter fun c : α ↦ 0 < freq P c).card

theorem permInitPattern_valid (P : List α) : (permInitPattern P).Valid := by
  rw [PermState.valid_iff, nonzeroCount_eq_card]
  simp only [permInitPattern]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, neg_eq_zero,
    Int.natCast_eq_zero]
  constructor <;> intro h <;> omega

/-- Adding the first `k` characters of `T` into `st` (`main.tex:325-331`). -/
def permAddPrefix (T : List α) (st : PermState α) : ℕ → PermState α
  | 0 => st
  | k + 1 =>
    let prev := permAddPrefix T st k
    if hk : k < T.length then prev.step (T[k]'hk) 1 else prev

/-- State after initializing with `-freq(P)` and inserting the first window `W_0`
(`main.tex:316-331`). -/
def permFirstWindow (T P : List α) : PermState α :=
  permAddPrefix T (permInitPattern P) P.length

private theorem permAddPrefix_spec (T P : List α) :
    ∀ k, k ≤ T.length →
      (permAddPrefix T (permInitPattern P) k).Valid ∧
      ∀ c : α,
        (permAddPrefix T (permInitPattern P) k).delta c =
          (freq (T.take k) c : ℤ) - (freq P c : ℤ)
  | 0, _ => by
    refine ⟨permInitPattern_valid P, fun c ↦ ?_⟩
    simp [permAddPrefix, permInitPattern]
  | k + 1, hk => by
    have hklt : k < T.length := by omega
    obtain ⟨hval, hdel⟩ := permAddPrefix_spec T P k (by omega)
    simp only [permAddPrefix, hklt, ↓reduceDIte]
    refine ⟨hval.step _ 1, fun c ↦ ?_⟩
    have htake : T.take (k + 1) = T.take k ++ [T[k]'hklt] :=
      List.take_succ_eq_append_getElem hklt
    rw [htake, freq_append, freq_cons, freq_nil, zero_add]
    simp only [PermState.step]
    by_cases hc : c = T[k]'hklt
    · rw [hc, updateDelta_self, hdel]
      simp only [↓reduceIte]
      omega
    · rw [updateDelta_of_ne _ hc, hdel]
      have hne : (T[k]'hklt = c) ↔ False := ⟨fun h ↦ hc h.symm, False.elim⟩
      simp [hne]

theorem permFirstWindow_valid {T P : List α} (h : P.length ≤ T.length) :
    (permFirstWindow T P).Valid :=
  (permAddPrefix_spec T P P.length h).1

theorem permFirstWindow_delta {T P : List α} (h : P.length ≤ T.length) :
    (permFirstWindow T P).delta = parikhDiff T P 0 := by
  funext c
  rw [parikhDiff_apply, window_zero]
  exact (permAddPrefix_spec T P P.length h).2 c

theorem permShift_spec {T P : List α} {i : ℕ} (h : i + P.length < T.length) {st : PermState α}
    (hval : st.Valid) (hdel : st.delta = parikhDiff T P i) :
    (permShift T P.length i st).Valid ∧
      (permShift T P.length i st).delta = parikhDiff T P (i + 1) := by
  simp only [permShift, h, ↓reduceDIte]
  refine ⟨(hval.step _ (-1)).step _ 1, ?_⟩
  funext c
  simp only [PermState.step]
  rw [parikhDiff_apply, freq_window_succ_int h c]
  have hprev : ∀ a : α, st.delta a = (freq (window T i P.length) a : ℤ) - (freq P a : ℤ) := by
    intro a
    rw [hdel, parikhDiff_apply]
  by_cases h1 : c = T[i + P.length]'h
  · rw [h1, updateDelta_self]
    by_cases h2 : T[i + P.length]'h = T[i]'(by omega)
    · rw [h2, updateDelta_self, hprev]
      simp only [↓reduceIte]
      omega
    · rw [updateDelta_of_ne _ h2, hprev]
      simp only [h2, ↓reduceIte]
      omega
  · rw [updateDelta_of_ne _ h1]
    by_cases h2 : c = T[i]'(by omega)
    · have h1' : T[i]'(by omega) ≠ T[i + P.length]'h := h2 ▸ h1
      rw [h2, updateDelta_self, hprev]
      simp only [h1', ↓reduceIte]
      omega
    · rw [updateDelta_of_ne _ h2, hprev]
      simp only [h1, h2, ↓reduceIte]
      omega

/-- Algorithm 1 (`alg:perm`, `main.tex:310-352`): Permutation Matching by Parikh-Difference
Maintenance. Returns `true` iff some length-`|P|` window of `T` is a permutation of `P`. -/
def permMatchDecide (T P : List α) : Bool :=
  if P.length ≤ T.length then
    permSlideDecide T P.length (T.length - P.length) 0 (permFirstWindow T P)
  else
    false

private theorem permSlideDecide_spec {T P : List α} :
    ∀ (steps i : ℕ) (st : PermState α),
      i + steps + P.length ≤ T.length →
      st.Valid →
      st.delta = parikhDiff T P i →
      (permSlideDecide T P.length steps i st = true ↔
        ∃ j, i ≤ j ∧ j ≤ i + steps ∧ freq (window T j P.length) = freq P)
  | 0, i, st, _, hval, hdel => by
    have hnz : st.nz = 0 ↔ freq (window T i P.length) = freq P := by
      rw [PermState.valid_iff] at hval
      rw [hval, hdel, ← freq_window_eq_iff_nonzeroCount_zero]
    simp only [permSlideDecide, decide_eq_true_eq, hnz]
    constructor
    · intro h
      exact ⟨i, le_rfl, by omega, h⟩
    · rintro ⟨j, hij, hji, hj⟩
      have : j = i := by omega
      rwa [← this]
  | steps + 1, i, st, hbound, hval, hdel => by
    have hnz_iff : st.nz = 0 ↔ freq (window T i P.length) = freq P := by
      rw [PermState.valid_iff] at hval
      rw [hval, hdel, ← freq_window_eq_iff_nonzeroCount_zero]
    simp only [permSlideDecide]
    by_cases hnz : st.nz = 0
    · simp only [hnz, ↓reduceIte, true_iff]
      exact ⟨i, le_rfl, by omega, hnz_iff.mp hnz⟩
    · simp only [hnz, ↓reduceIte]
      have hshift := permShift_spec (T := T) (P := P) (i := i) (by omega) hval hdel
      rw [permSlideDecide_spec steps (i + 1) (permShift T P.length i st) (by omega)
        hshift.1 hshift.2]
      constructor
      · rintro ⟨j, hj1, hj2, hfreq⟩
        exact ⟨j, by omega, by omega, hfreq⟩
      · rintro ⟨j, hj1, hj2, hfreq⟩
        have hne : j ≠ i := by
          intro hji
          subst hji
          exact hnz (hnz_iff.mpr hfreq)
        exact ⟨j, by omega, by omega, hfreq⟩

/-- **Theorem 1** (`thm:perm-correct`, `main.tex:355-358`): Algorithm 1 returns `true` if and only
if there exists an index `i` with `0 ≤ i ≤ n - m` such that `freq (W_i) = freq P`. -/
theorem permMatchDecide_eq_true_iff (T P : List α) :
    permMatchDecide T P = true ↔
      ∃ i, i + P.length ≤ T.length ∧ freq (window T i P.length) = freq P := by
  unfold permMatchDecide
  split_ifs with hmn
  · rw [permSlideDecide_spec (T.length - P.length) 0 (permFirstWindow T P) (by omega)
      (permFirstWindow_valid hmn) (permFirstWindow_delta hmn)]
    constructor
    · rintro ⟨j, _, hj2, hfreq⟩
      exact ⟨j, by omega, hfreq⟩
    · rintro ⟨j, hj, hfreq⟩
      exact ⟨j, Nat.zero_le _, by omega, hfreq⟩
  · constructor
    · intro h
      simp at h
    · rintro ⟨i, hi, _⟩
      omega

/-- Equivalent formulation of Theorem 1 (`thm:perm-correct`) stating directly that Algorithm 1
decides whether some length-`|P|` window `W_i` is a permutation (`List.Perm`) of `P`. -/
theorem permMatchDecide_eq_true_iff_perm (T P : List α) :
    permMatchDecide T P = true ↔
      ∃ i, i + P.length ≤ T.length ∧ (window T i P.length).Perm P := by
  rw [permMatchDecide_eq_true_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, perm_iff_freq_eq.mpr h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, perm_iff_freq_eq.mp h⟩

/-- All-matches enumeration variant of Algorithm 1 (Remark, `main.tex:393-396`). -/
def permMatchAll (T P : List α) : List ℕ :=
  if P.length ≤ T.length then
    permSlideAll T P.length (T.length - P.length) 0 (permFirstWindow T P)
  else
    []

private theorem permSlideAll_spec {T P : List α} :
    ∀ (steps i : ℕ) (st : PermState α),
      i + steps + P.length ≤ T.length →
      st.Valid →
      st.delta = parikhDiff T P i →
      (∀ j, j ∈ permSlideAll T P.length steps i st ↔
        i ≤ j ∧ j ≤ i + steps ∧ freq (window T j P.length) = freq P) ∧
      (permSlideAll T P.length steps i st).Pairwise (· < ·)
  | 0, i, st, _, hval, hdel => by
    have hnz_iff : st.nz = 0 ↔ freq (window T i P.length) = freq P := by
      rw [PermState.valid_iff] at hval
      rw [hval, hdel, ← freq_window_eq_iff_nonzeroCount_zero]
    simp only [permSlideAll]
    split_ifs with hnz
    · refine ⟨fun j ↦ ?_, by simp⟩
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, hnz_iff.mp hnz⟩
      · rintro ⟨h1, h2, _⟩
        omega
    · refine ⟨fun j ↦ ?_, by simp⟩
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨h1, h2, hfreq⟩
      have hji : j = i := by omega
      subst hji
      exact hnz (hnz_iff.mpr hfreq)
  | steps + 1, i, st, hbound, hval, hdel => by
    have hnz_iff : st.nz = 0 ↔ freq (window T i P.length) = freq P := by
      rw [PermState.valid_iff] at hval
      rw [hval, hdel, ← freq_window_eq_iff_nonzeroCount_zero]
    have hshift := permShift_spec (T := T) (P := P) (i := i) (by omega) hval hdel
    obtain ⟨hmem, hpair⟩ :=
      permSlideAll_spec steps (i + 1) (permShift T P.length i st) (by omega) hshift.1 hshift.2
    simp only [permSlideAll]
    split_ifs with hnz
    · refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨h1, h2, hfreq⟩)
          · exact ⟨le_rfl, by omega, hnz_iff.mp hnz⟩
          · exact ⟨by omega, by omega, hfreq⟩
        · rintro ⟨h1, h2, hfreq⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨by omega, by omega, hfreq⟩
      · rw [List.pairwise_cons]
        refine ⟨fun j hj ↦ ?_, hpair⟩
        exact lt_of_lt_of_le (Nat.lt_succ_self i) ((hmem j).mp hj).1
    · refine ⟨fun j ↦ ?_, hpair⟩
      rw [hmem j]
      constructor
      · rintro ⟨h1, h2, hfreq⟩
        exact ⟨by omega, by omega, hfreq⟩
      · rintro ⟨h1, h2, hfreq⟩
        have hne : j ≠ i := by
          intro hji
          subst hji
          exact hnz (hnz_iff.mpr hfreq)
        exact ⟨by omega, by omega, hfreq⟩

/-- Every element of `permMatchAll T P` is a valid permutation match start position, and conversely
(Remark, `main.tex:393-396`). -/
theorem mem_permMatchAll_iff (T P : List α) (i : ℕ) :
    i ∈ permMatchAll T P ↔ i + P.length ≤ T.length ∧ freq (window T i P.length) = freq P := by
  unfold permMatchAll
  split_ifs with hmn
  · have h := (permSlideAll_spec (T.length - P.length) 0 (permFirstWindow T P) (by omega)
      (permFirstWindow_valid hmn) (permFirstWindow_delta hmn)).1 i
    rw [h]
    constructor
    · rintro ⟨_, h2, hfreq⟩
      exact ⟨by omega, hfreq⟩
    · rintro ⟨hi, hfreq⟩
      exact ⟨Nat.zero_le _, by omega, hfreq⟩
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨hi, _⟩
    omega

/-- The match list produced by Algorithm 1's enumeration variant equals the match set `ℳ`. -/
theorem permMatchAll_toFinset (T P : List α) :
    (permMatchAll T P).toFinset = matchSet T P := by
  ext i
  rw [List.mem_toFinset, mem_permMatchAll_iff, mem_matchSet_iff]

/-- The match indices emitted by Algorithm 1 are strictly increasing. -/
theorem pairwise_lt_permMatchAll (T P : List α) :
    (permMatchAll T P).Pairwise (· < ·) := by
  unfold permMatchAll
  split_ifs with hmn
  · exact (permSlideAll_spec (T.length - P.length) 0 (permFirstWindow T P) (by omega)
      (permFirstWindow_valid hmn) (permFirstWindow_delta hmn)).2
  · simp

/-- `TimeM ℕ`-instrumented Algorithm 1 charging `|Σ|` for initialization, `m` for the first window,
and at most `3 * (n - m) + 1` for the sliding phase (`main.tex:386-389`). -/
def permMatchDecideTimed (T P : List α) : TimeM ℕ Bool :=
  if P.length ≤ T.length then do
    TimeM.tick (Fintype.card α)
    TimeM.tick P.length
    permSlideDecideTimed T P.length (T.length - P.length) 0 (permFirstWindow T P)
  else
    pure false

theorem permMatchDecideTimed_ret (T P : List α) :
    (permMatchDecideTimed T P).ret = permMatchDecide T P := by
  unfold permMatchDecideTimed permMatchDecide
  split_ifs with hmn
  · simpa using (permSlideDecideTimed_spec T P.length (T.length - P.length) 0
      (permFirstWindow T P)).1
  · rfl

/-- Abstract `TimeM` operation-count bound for Algorithm 1: at most `3 * n + σ + 1` operations
(see also `WordRAM.PermMatch` for the machine-checked Word RAM proof of Theorem 2). -/
theorem permMatchDecideTimed_time_le (T P : List α) :
    (permMatchDecideTimed T P).time ≤ 3 * T.length + Fintype.card α + 1 := by
  unfold permMatchDecideTimed
  split_ifs with hmn
  · have h := (permSlideDecideTimed_spec T P.length (T.length - P.length) 0
      (permFirstWindow T P)).2
    simp only [TimeM.time_bind, TimeM.time_tick]
    omega
  · simp

end Algorithm1

end Papers.arxiv_2601_09577
