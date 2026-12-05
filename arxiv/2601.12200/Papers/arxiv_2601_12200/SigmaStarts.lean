module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Adiesha Liyanage, Braeden
   Sopp, Binhai Zhu, "Computing Maximal Repeating Subsequences in a String", arXiv:2601.12200,
   https://arxiv.org/abs/2601.12200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2601_12200.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1, Section 4.3 Lemmas, and Appendix A: `σ`-Starts and `σ`-Split Points

This module formalizes the combinatorial machinery for `k`-repeating subsequences from Gong,
Liyanage, Sopp, and Zhu (`arXiv:2601.12200`):

## Main definitions

- `enumPossibleDivisionsM`: Algorithm 4 (`EnumPossibleDivisions`), enumerating all weak
  compositions of `h` into `d + 1` nonnegative parts in `(d + 1) * Nat.choose (h + d) d` steps.
- `enumPotentialSigmaStartsM`: Algorithm 4 (`EnumPotential-σ-Starts`), enumerating every `σ`-start
  for `σ^r` in `S` from the ascending occurrence array `occ`.

## Main results

- `lemma_A_1_enumPotentialSigmaStarts`: Lemma A.1 (`lemma:EnumeratePotentialcorrectness2`),
  proving exact membership, duplicate-freeness, cardinality, and `O(k * choose (R + k) k)` time.
- `lemma_4_1_card_sigmaStarts_le`, `lemma_4_1_card_sigmaStarts_eq`: Lemma 4.1
  (`lemma:EnumeratePotentialcorrectness`), bounding the number of `σ`-starts by `choose (R + k) k`.
- `isSigmaStart_iff_isSigmaSplitPoint`: Section 4.1 equivalence between `σ`-starts for `σ^r` and
  `σ`-split points for `([], σ^{r-1})`.
- `lemma_4_2_isKRepeating_iff_exists_sigmaSplitPoint`: Lemma 4.2 (`lemma:bicond-krep`).
- `lemma_4_3_sigmaSplitPoint_of_sublist`: Lemma 4.3 (`lemma:split-implies-split`).
- `corollary_A_1_enumPotentialSigmaStarts_of_kRepeating`: Corollary A.1
  (`lemma:EnumeratePotentialcorrectnessX`).
-/

namespace Papers.arxiv_2601_12200

open Cslib.Algorithms.Lean
open scoped List

public section

section Algorithm4

/-- Prepends `(x :: s)` for each `s ∈ sols` onto `acc`, charging `1` tick per element. -/
def prependConsM (x : ℕ) : List (List ℕ) → List (List ℕ) → TimeM ℕ (List (List ℕ))
  | [], acc => return acc
  | s :: rest, acc => do
    TimeM.tick 1
    let tl ← prependConsM x rest acc
    return ((x :: s) :: tl)

private theorem prependConsM_ret (x : ℕ) (sols acc : List (List ℕ)) :
    (prependConsM x sols acc).ret = sols.map (x :: ·) ++ acc := by
  induction sols with
  | nil => simp [prependConsM]
  | cons s rest ih => simp [prependConsM, ih]

private theorem prependConsM_time (x : ℕ) (sols acc : List (List ℕ)) :
    (prependConsM x sols acc).time = sols.length := by
  induction sols with
  | nil => simp [prependConsM]
  | cons s rest ih =>
    simp [prependConsM, ih]
    omega

/-- Auxiliary loop for `enumPossibleDivisionsM`: iterates `i` downward from `m` to `0`, prepending
`(i :: sol)` for every `(d + 1)`-composition `sol` of `h - i` onto `acc`. -/
def enumDivisionsLoopM (h : ℕ) (recFn : ℕ → TimeM ℕ (List (List ℕ))) :
    ℕ → List (List ℕ) → TimeM ℕ (List (List ℕ))
  | 0, acc => do
    let sols ← recFn h
    prependConsM 0 sols acc
  | m + 1, acc => do
    let sols ← recFn (h - (m + 1))
    let acc' ← prependConsM (m + 1) sols acc
    enumDivisionsLoopM h recFn m acc'

/-- Algorithm 4 (`EnumPossibleDivisions`): yields every `(d + 1)`-tuple of natural numbers summing
to `h` exactly once, in exact time `(d + 1) * Nat.choose (h + d) d`. -/
def enumPossibleDivisionsM (h : ℕ) : ℕ → TimeM ℕ (List (List ℕ))
  | 0 => do
    TimeM.tick 1
    return [[h]]
  | d + 1 => enumDivisionsLoopM h (fun h' ↦ enumPossibleDivisionsM h' d) h []

private theorem sum_range_choose (h d : ℕ) :
    ((List.range (h + 1)).map (fun m ↦ Nat.choose (m + d) d)).sum =
      Nat.choose (h + d + 1) (d + 1) := by
  induction h with
  | zero => simp [Nat.choose_self]
  | succ h ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 : h + 1 + d + 1 = (h + d + 1) + 1 := by omega
    have h2 : h + 1 + d = h + d + 1 := by omega
    rw [h1, h2, Nat.add_comm]
    exact (Nat.choose_succ_succ (h + d + 1) d).symm

private theorem enumDivisionsLoopM_spec (h d : ℕ)
    (ih_mem : ∀ m δ, δ ∈ (enumPossibleDivisionsM m d).ret ↔ δ.length = d + 1 ∧ δ.sum = m)
    (ih_nodup : ∀ m, (enumPossibleDivisionsM m d).ret.Nodup)
    (ih_len : ∀ m, (enumPossibleDivisionsM m d).ret.length = Nat.choose (m + d) d)
    (ih_time : ∀ m, (enumPossibleDivisionsM m d).time = (d + 1) * Nat.choose (m + d) d) :
    ∀ (m : ℕ) (_hm : m ≤ h) (acc : List (List ℕ)),
      (∀ δ, δ ∈ (enumDivisionsLoopM h (fun h' ↦ enumPossibleDivisionsM h' d) m acc).ret ↔
        (∃ i ≤ m, ∃ tl, δ = i :: tl ∧ tl.length = d + 1 ∧ tl.sum = h - i) ∨ δ ∈ acc) ∧
      (acc.Nodup → (∀ δ ∈ acc, ∀ i ≤ m, δ.head? ≠ some i) →
        (enumDivisionsLoopM h (fun h' ↦ enumPossibleDivisionsM h' d) m acc).ret.Nodup) ∧
      (enumDivisionsLoopM h (fun h' ↦ enumPossibleDivisionsM h' d) m acc).ret.length =
        ((List.range (m + 1)).map (fun i ↦ Nat.choose (h - i + d) d)).sum + acc.length ∧
      (enumDivisionsLoopM h (fun h' ↦ enumPossibleDivisionsM h' d) m acc).time =
        (d + 2) * ((List.range (m + 1)).map (fun i ↦ Nat.choose (h - i + d) d)).sum := by
  intro m
  induction m with
  | zero =>
    intro _ acc
    simp only [enumDivisionsLoopM, TimeM.ret_bind, TimeM.time_bind, prependConsM_ret,
      prependConsM_time, ih_len, ih_time]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro δ
      rw [List.mem_append, List.mem_map]
      constructor
      · rintro (⟨tl, htl, rfl⟩ | hacc)
        · left
          refine ⟨0, le_rfl, tl, rfl, ?_⟩
          simpa using (ih_mem h tl).mp htl
        · exact Or.inr hacc
      · rintro (⟨i, hi, tl, rfl, hlen, hsum⟩ | hacc)
        · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
          subst hi0
          left
          exact ⟨tl, (ih_mem h tl).mpr ⟨hlen, by simpa using hsum⟩, rfl⟩
        · exact Or.inr hacc
    · intro hacc_nd hdisj
      rw [List.nodup_append]
      refine ⟨(ih_nodup h).map (fun _ _ h ↦ List.cons.inj h |>.2), hacc_nd, ?_⟩
      intro δ hδ1 δ2 hδ2 heq
      subst heq
      rw [List.mem_map] at hδ1
      rcases hδ1 with ⟨tl, _, rfl⟩
      exact hdisj (0 :: tl) hδ2 0 le_rfl rfl
    · simp [List.length_append, List.length_map, ih_len]
    · simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.sub_zero, Nat.add_zero]
      ring
  | succ m ih =>
    intro hm acc
    simp only [enumDivisionsLoopM, TimeM.ret_bind, TimeM.time_bind]
    set sols := (enumPossibleDivisionsM (h - (m + 1)) d).ret
    set acc' := (prependConsM (m + 1) sols acc).ret
    have hacc'_eq : acc' = sols.map ((m + 1) :: ·) ++ acc := prependConsM_ret (m + 1) sols acc
    rcases ih (by omega) acc' with ⟨ihm, ihnd, ihlen, ihtime⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro δ
      rw [ihm, hacc'_eq, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨i, hi, tl, rfl, hlen, hsum⟩ | ⟨tl, htl, rfl⟩ | hacc)
        · exact Or.inl ⟨i, by omega, tl, rfl, hlen, hsum⟩
        · exact Or.inl ⟨m + 1, le_rfl, tl, rfl, (ih_mem (h - (m + 1)) tl).mp htl⟩
        · exact Or.inr hacc
      · rintro (⟨i, hi, tl, rfl, hlen, hsum⟩ | hacc)
        · by_cases him : i ≤ m
          · exact Or.inl ⟨i, him, tl, rfl, hlen, hsum⟩
          · have hieq : i = m + 1 := by omega
            subst hieq
            exact Or.inr (Or.inl ⟨tl, (ih_mem (h - (m + 1)) tl).mpr ⟨hlen, hsum⟩, rfl⟩)
        · exact Or.inr (Or.inr hacc)
    · intro hacc_nd hdisj
      apply ihnd
      · rw [hacc'_eq, List.nodup_append]
        refine ⟨(ih_nodup (h - (m + 1))).map (fun _ _ h ↦ (List.cons.inj h).2), hacc_nd, ?_⟩
        intro δ hδ1 δ2 hδ2 heq
        subst heq
        rw [List.mem_map] at hδ1
        rcases hδ1 with ⟨tl, _, rfl⟩
        exact hdisj ((m + 1) :: tl) hδ2 (m + 1) le_rfl rfl
      · intro δ hδ i hi
        rw [hacc'_eq, List.mem_append, List.mem_map] at hδ
        rcases hδ with ⟨tl, _, rfl⟩ | hacc
        · simp; omega
        · exact hdisj δ hacc i (by omega)
    · rw [ihlen, hacc'_eq, List.length_append, List.length_map, ih_len]
      conv_rhs => rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · rw [ihtime, prependConsM_time, ih_len, ih_time]
      conv_rhs => rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      ring

/-- Full combined specification of `enumPossibleDivisionsM`: exact membership, duplicate-freeness,
cardinality `choose (h + d) d`, and exact step count `(d + 1) * choose (h + d) d`. -/
theorem enumPossibleDivisionsM_spec (h d : ℕ) :
    (∀ δ, δ ∈ (enumPossibleDivisionsM h d).ret ↔ δ.length = d + 1 ∧ δ.sum = h) ∧
    (enumPossibleDivisionsM h d).ret.Nodup ∧
    (enumPossibleDivisionsM h d).ret.length = Nat.choose (h + d) d ∧
    (enumPossibleDivisionsM h d).time = (d + 1) * Nat.choose (h + d) d := by
  induction d generalizing h with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro δ
      simp only [enumPossibleDivisionsM, TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, hsum⟩
        cases δ with
        | nil => simp at hlen
        | cons a tl =>
          cases tl with
          | nil =>
            simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
            subst hsum; rfl
          | cons _ _ => simp at hlen
    · simp [enumPossibleDivisionsM]
    · simp [enumPossibleDivisionsM]
    · simp [enumPossibleDivisionsM]
  | succ d ih =>
    have hloop := enumDivisionsLoopM_spec h d (fun m ↦ (ih m).1) (fun m ↦ (ih m).2.1)
      (fun m ↦ (ih m).2.2.1) (fun m ↦ (ih m).2.2.2) h le_rfl []
    have hsum_rev :
        ((List.range (h + 1)).map (fun i ↦ Nat.choose (h - i + d) d)).sum =
          Nat.choose (h + (d + 1)) (d + 1) := by
      have hrev : (List.range (h + 1)).reverse.map (fun i ↦ Nat.choose (h - i + d) d) =
          (List.range (h + 1)).map (fun m ↦ Nat.choose (m + d) d) := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.length_map, List.length_reverse, List.length_range] at hj1
          simp only [List.getElem_map, List.getElem_reverse, List.length_range,
            List.getElem_range]
          have hsub : h - (h + 1 - 1 - j) = j := by omega
          rw [hsub]
      rw [← List.sum_reverse, ← List.map_reverse, hrev, sum_range_choose, Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro δ
      unfold enumPossibleDivisionsM
      rw [hloop.1 δ]
      simp only [List.not_mem_nil, or_false]
      constructor
      · rintro ⟨i, hi, tl, rfl, htl_len, htl_sum⟩
        simp [htl_len, htl_sum, Nat.add_sub_of_le hi]
      · rintro ⟨hδ_len, hδ_sum⟩
        cases δ with
        | nil => simp at hδ_len
        | cons i tl =>
          simp only [List.length_cons, List.sum_cons, Nat.add_right_cancel_iff] at hδ_len hδ_sum
          exact ⟨i, by omega, tl, rfl, hδ_len, by omega⟩
    · unfold enumPossibleDivisionsM
      exact hloop.2.1 List.nodup_nil (fun _ h ↦ absurd h (List.not_mem_nil))
    · unfold enumPossibleDivisionsM
      rw [hloop.2.2.1, hsum_rev, List.length_nil, Nat.add_zero]
    · unfold enumPossibleDivisionsM
      rw [hloop.2.2.2, hsum_rev]

/-- Exact membership specification for `enumPossibleDivisionsM`. -/
theorem mem_enumPossibleDivisionsM_iff (h d : ℕ) (δ : List ℕ) :
    δ ∈ (enumPossibleDivisionsM h d).ret ↔ δ.length = d + 1 ∧ δ.sum = h :=
  (enumPossibleDivisionsM_spec h d).1 δ

/-- Converts a weak composition `δ` into the `m`-tuple of occurrence positions
`t ↦ occ[cur + t * r + ∑_{j ≤ t} δ[j]]`, in exact time `m`. -/
def buildSigmaStartAuxM (r : ℕ) (occ : Array ℕ) :
    (m : ℕ) → ℕ → List ℕ → TimeM ℕ (Fin m → ℕ)
  | 0, _, _ => return Fin.elim0
  | m + 1, cur, δ => do
    TimeM.tick 1
    let idx := cur + δ.headD 0
    let pos := occ.getD idx 0
    let rest ← buildSigmaStartAuxM r occ m (idx + r) δ.tail
    return Fin.cons pos rest

private theorem buildSigmaStartAuxM_time (r : ℕ) (occ : Array ℕ) (m cur : ℕ) (δ : List ℕ) :
    (buildSigmaStartAuxM r occ m cur δ).time = m := by
  induction m generalizing cur δ with
  | zero => simp [buildSigmaStartAuxM]
  | succ m ih =>
    simp [buildSigmaStartAuxM, ih]
    omega

private theorem buildSigmaStartAuxM_ret_apply (r : ℕ) (occ : Array ℕ) :
    ∀ (m cur : ℕ) (δ : List ℕ) (t : Fin m),
      (buildSigmaStartAuxM r occ m cur δ).ret t =
        occ.getD (cur + t.val * r + (δ.take (t.val + 1)).sum) 0 := by
  intro m
  induction m with
  | zero => intro _ _ t; exact Fin.elim0 t
  | succ m ih =>
    intro cur δ t
    unfold buildSigmaStartAuxM
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    refine Fin.cases ?_ ?_ t
    · simp only [Fin.cons_zero, Fin.val_zero, Nat.zero_mul, Nat.add_zero]
      cases δ with
      | nil => simp
      | cons d0 tl => simp
    · intro j
      simp only [Fin.cons_succ, Fin.val_succ]
      rw [ih (cur + δ.headD 0 + r) δ.tail j]
      congr 1
      cases δ with
      | nil =>
        simp only [List.headD_nil, List.tail_nil, List.take_nil, List.sum_nil, Nat.add_zero]
        ring
      | cons d0 tl =>
        simp only [List.headD_cons, List.tail_cons, List.take_succ_cons, List.sum_cons]
        ring

/-- Maps `buildSigmaStartAuxM r occ k 0` over a list of compositions, charging `k` ticks per
composition. -/
def mapBuildSigmaStartM (r k : ℕ) (occ : Array ℕ) :
    List (List ℕ) → TimeM ℕ (List (Fin k → ℕ))
  | [] => return []
  | δ :: rest => do
    let p ← buildSigmaStartAuxM r occ k 0 δ
    let tl ← mapBuildSigmaStartM r k occ rest
    return (p :: tl)

private theorem mapBuildSigmaStartM_ret (r k : ℕ) (occ : Array ℕ) (divs : List (List ℕ)) :
    (mapBuildSigmaStartM r k occ divs).ret =
      divs.map (fun δ ↦ (buildSigmaStartAuxM r occ k 0 δ).ret) := by
  induction divs with
  | nil => simp [mapBuildSigmaStartM]
  | cons δ rest ih => simp [mapBuildSigmaStartM, ih]

private theorem mapBuildSigmaStartM_time (r k : ℕ) (occ : Array ℕ) (divs : List (List ℕ)) :
    (mapBuildSigmaStartM r k occ divs).time = k * divs.length := by
  induction divs with
  | nil => simp [mapBuildSigmaStartM]
  | cons δ rest ih =>
    simp only [mapBuildSigmaStartM, TimeM.time_bind, TimeM.time_pure, Nat.add_zero,
      buildSigmaStartAuxM_time, ih, List.length_cons]
    ring

/-- Algorithm 4 (`EnumPotential-σ-Starts`): given `r`, `k`, and the ascending array `occ` of
0-indexed occurrences of `σ` in `S`, yields every `σ`-start for `σ^r` in `S` exactly once. -/
def enumPotentialSigmaStartsM (r k : ℕ) (occ : Array ℕ) : TimeM ℕ (List (Fin k → ℕ)) :=
  if _ : 0 < k ∧ 0 < r ∧ k * r ≤ occ.size then do
    let divs ← enumPossibleDivisionsM (occ.size - k * r) k
    mapBuildSigmaStartM r k occ divs
  else
    return []

/-- Helper: given a composition `δ` of `occ.size - k * r` into `k + 1` parts, the occurrence index
`t * r + (δ.take (t + 1)).sum` is strictly less than `occ.size` and satisfies all gap bounds. -/
private theorem prefix_idx_lt_and_gap {r k occLen : ℕ} (hr : 0 < r) (hkr : k * r ≤ occLen)
    {δ : List ℕ} (hlen : δ.length = k + 1) (hsum : δ.sum = occLen - k * r) :
    (∀ t : Fin k, t.val * r + (δ.take (t.val + 1)).sum < occLen) ∧
    (∀ (t : Fin k) (ht : t.val + 1 < k),
      (t.val + 1) * r + (δ.take (t.val + 2)).sum =
        (t.val * r + (δ.take (t.val + 1)).sum) + r + δ[t.val + 1]'(by omega)) ∧
    (∀ t : Fin k, t.val + 1 = k →
      occLen - (t.val * r + (δ.take (t.val + 1)).sum) = r + δ[k]'(by omega)) := by
  have htake_le : ∀ n ≤ k, (δ.take n).sum ≤ occLen - k * r := by
    intro n _
    have hsp := congrArg List.sum (List.take_append_drop n δ)
    rw [List.sum_append] at hsp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have h1 := htake_le (t.val + 1) (by omega)
    have h2 : (t.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
    have h3 : t.val * r + r = (t.val + 1) * r := by ring
    omega
  · intro t ht
    have htake : δ.take (t.val + 2) = δ.take (t.val + 1) ++ [δ[t.val + 1]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.sum_append, List.sum_singleton]
    ring
  · intro t ht
    have hsplit : δ = δ.take k ++ [δ[k]'(by omega)] := by
      have := List.take_succ_eq_append_getElem (l := δ) (i := k) (by omega)
      rw [← hlen, List.take_length] at this
      exact this
    have hsum_k : (δ.take k).sum + δ[k]'(by omega) = occLen - k * r := by
      have := congrArg List.sum hsplit
      rw [List.sum_append, List.sum_singleton] at this
      omega
    have hmul : t.val * r + r = k * r := by
      rw [← Nat.add_one_mul, ht]
    rw [ht]
    omega

/-- Helper: if `L` is a list of length `k + 1`, knowing all proper prefix sums `(L.take (t+1)).sum`
for `t < k` and the total sum `L.sum` uniquely determines `L`. -/
private theorem list_eq_of_take_sum_eq {k : ℕ} {δ₁ δ₂ : List ℕ}
    (h1 : δ₁.length = k + 1) (h2 : δ₂.length = k + 1) (hsum : δ₁.sum = δ₂.sum)
    (htake : ∀ t : Fin k, (δ₁.take (t.val + 1)).sum = (δ₂.take (t.val + 1)).sum) :
    δ₁ = δ₂ := by
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  by_cases hik : i < k
  · cases i with
    | zero =>
      have h0 := htake ⟨0, hik⟩
      rw [List.take_succ_eq_append_getElem (by omega), List.take_zero, List.nil_append,
        List.sum_singleton, List.take_succ_eq_append_getElem (by omega), List.take_zero,
        List.nil_append, List.sum_singleton] at h0
      exact h0
    | succ j =>
      have hj1 := htake ⟨j, by omega⟩
      have hj2 := htake ⟨j + 1, hik⟩
      dsimp only at hj1 hj2
      rw [List.take_succ_eq_append_getElem (l := δ₁) (i := j + 1) (by omega),
        List.sum_append, List.sum_singleton,
        List.take_succ_eq_append_getElem (l := δ₂) (i := j + 1) (by omega),
        List.sum_append, List.sum_singleton] at hj2
      omega
  · have hieq : i = k := by omega
    subst hieq
    cases i with
    | zero =>
      have hs1 : δ₁ = [δ₁[0]'hi1] := by
        have := List.take_succ_eq_append_getElem (l := δ₁) (i := 0) hi1
        rw [← h1, List.take_length] at this
        simpa using this
      have hs2 : δ₂ = [δ₂[0]'hi2] := by
        have := List.take_succ_eq_append_getElem (l := δ₂) (i := 0) hi2
        rw [← h2, List.take_length] at this
        simpa using this
      have := hsum
      rw [hs1, hs2, List.sum_singleton, List.sum_singleton] at this
      exact this
    | succ k' =>
      have hs1 : δ₁ = δ₁.take (k' + 1) ++ [δ₁[k' + 1]'hi1] := by
        have := List.take_succ_eq_append_getElem (l := δ₁) (i := k' + 1) hi1
        rwa [← h1, List.take_length] at this
      have hs2 : δ₂ = δ₂.take (k' + 1) ++ [δ₂[k' + 1]'hi2] := by
        have := List.take_succ_eq_append_getElem (l := δ₂) (i := k' + 1) hi2
        rwa [← h2, List.take_length] at this
      have hlast := htake ⟨k', Nat.lt_succ_self k'⟩
      dsimp only at hlast
      have hsum1 := congrArg List.sum hs1
      have hsum2 := congrArg List.sum hs2
      rw [List.sum_append, List.sum_singleton] at hsum1 hsum2
      omega

/-- Lemma A.1 (`lemma:EnumeratePotentialcorrectness2`): for `k > 0` and `r > 0`,
`enumPotentialSigmaStartsM r k (occPositions S σ).toArray` yields every `σ`-start for `σ^r` in `S`
exactly once, with exact count `choose (S.count σ - k * r + k) k` (when `k * r ≤ S.count σ`, and
`0` otherwise) and running time `O(k * choose (R + k) k)`. -/
theorem lemma_A_1_enumPotentialSigmaStarts {α : Type*} [DecidableEq α]
    {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (S : List α) (σ : α) :
    let res := enumPotentialSigmaStartsM r k (occPositions S σ).toArray
    res.ret.Nodup ∧
    (∀ p : Fin k → ℕ, p ∈ res.ret ↔ IsSigmaStart k r S σ p) ∧
    res.ret.length = (if k * r ≤ S.count σ then Nat.choose (S.count σ - k * r + k) k else 0) ∧
    res.time ≤ 4 * k * Nat.choose (S.count σ - k * r + k) k := by
  set pos := occPositions S σ
  set occ := pos.toArray
  have hocc_size : occ.size = S.count σ := by
    rw [List.size_toArray, length_occPositions]
  have hpos_len : pos.length = S.count σ := length_occPositions S σ
  have hocc_get : ∀ i (hi : i < occ.size), occ.getD i 0 = pos[i]'(by rw [hpos_len]; omega) := by
    intro i hi
    have hi' : i < pos.length := by rw [hpos_len]; omega
    simp [Array.getD, hi', occ]
  by_cases hkr : k * r ≤ S.count σ
  · have hcond : 0 < k ∧ 0 < r ∧ k * r ≤ occ.size := ⟨hk, hr, by omega⟩
    have hdivs := enumPossibleDivisionsM_spec (occ.size - k * r) k
    have hret_eq : (enumPotentialSigmaStartsM r k occ).ret =
        (enumPossibleDivisionsM (occ.size - k * r) k).ret.map
          (fun δ ↦ (buildSigmaStartAuxM r occ k 0 δ).ret) := by
      unfold enumPotentialSigmaStartsM
      simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceDIte, TimeM.ret_bind,
        mapBuildSigmaStartM_ret]
    have htime_eq : (enumPotentialSigmaStartsM r k occ).time =
        (2 * k + 1) * Nat.choose (S.count σ - k * r + k) k := by
      unfold enumPotentialSigmaStartsM
      simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceDIte, TimeM.time_bind,
        mapBuildSigmaStartM_time, hdivs.2.2.1, hdivs.2.2.2]
      rw [hocc_size]
      ring
    -- Injectivity of `buildSigmaStartAuxM` on valid compositions
    have hinj : ∀ δ₁ ∈ (enumPossibleDivisionsM (occ.size - k * r) k).ret,
        ∀ δ₂ ∈ (enumPossibleDivisionsM (occ.size - k * r) k).ret,
          (buildSigmaStartAuxM r occ k 0 δ₁).ret = (buildSigmaStartAuxM r occ k 0 δ₂).ret →
            δ₁ = δ₂ := by
      intro δ₁ hδ₁ δ₂ hδ₂ heq
      rcases (hdivs.1 δ₁).mp hδ₁ with ⟨hl1, hs1⟩
      rcases (hdivs.1 δ₂).mp hδ₂ with ⟨hl2, hs2⟩
      have hb1 := (prefix_idx_lt_and_gap hr hcond.2.2 hl1 hs1).1
      have hb2 := (prefix_idx_lt_and_gap hr hcond.2.2 hl2 hs2).1
      apply list_eq_of_take_sum_eq hl1 hl2 (hs1.trans hs2.symm)
      intro t
      have ht := congrFun heq t
      rw [buildSigmaStartAuxM_ret_apply, buildSigmaStartAuxM_ret_apply, Nat.zero_add,
        hocc_get _ (hb1 t), hocc_get _ (hb2 t)] at ht
      have hidx_eq :
          (⟨t.val * r + (δ₁.take (t.val + 1)).sum, by rw [hpos_len]; have := hb1 t; omega⟩ :
            Fin pos.length) =
          ⟨t.val * r + (δ₂.take (t.val + 1)).sum, by rw [hpos_len]; have := hb2 t; omega⟩ :=
        (occPositions_strictMono S σ).injective ht
      have hval := congrArg Fin.val hidx_eq
      dsimp only at hval
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hret_eq]
      exact hdivs.2.1.map_on hinj
    · intro p
      rw [hret_eq, List.mem_map]
      constructor
      · rintro ⟨δ, hδ, rfl⟩
        rcases (hdivs.1 δ).mp hδ with ⟨hlen, hsum⟩
        rcases prefix_idx_lt_and_gap hr hcond.2.2 hlen hsum with ⟨hb, hgap, hlast⟩
        have hw : ∀ t : Fin k, (buildSigmaStartAuxM r occ k 0 δ).ret t =
            pos[t.val * r + (δ.take (t.val + 1)).sum]'(by rw [hpos_len]; have := hb t; omega) := by
          intro t
          rw [buildSigmaStartAuxM_ret_apply, Nat.zero_add, hocc_get _ (hb t)]
        have hidx_strict : StrictMono (fun t : Fin k ↦ t.val * r + (δ.take (t.val + 1)).sum) := by
          intro a b hab
          have hsum_le : (δ.take (a.val + 1)).sum ≤ (δ.take (b.val + 1)).sum := by
            have h1 : δ.take (a.val + 1) = (δ.take (b.val + 1)).take (a.val + 1) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            have hsp := congrArg List.sum (List.take_append_drop (a.val + 1) (δ.take (b.val + 1)))
            rw [List.sum_append, ← h1] at hsp
            omega
          have hmul_lt : a.val * r < b.val * r := Nat.mul_lt_mul_of_pos_right hab hr
          dsimp only
          omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a b hab
          rw [hw a, hw b]
          have ha_lt : a.val * r + (δ.take (a.val + 1)).sum < pos.length := by
            rw [hpos_len]; have := hb a; omega
          have hb_lt : b.val * r + (δ.take (b.val + 1)).sum < pos.length := by
            rw [hpos_len]; have := hb b; omega
          exact occPositions_strictMono S σ
            (show (⟨a.val * r + (δ.take (a.val + 1)).sum, ha_lt⟩ : Fin pos.length) <
              ⟨b.val * r + (δ.take (b.val + 1)).sum, hb_lt⟩ from
              by simp only [Fin.lt_def]; exact hidx_strict hab)
        · intro j
          rw [hw j]
          exact occPositions_getElem_lt S σ _ _
        · intro j
          rw [hw j]
          exact occPositions_getElem_char S σ _ _
        · intro j
          rw [replicate_sublist_iff_le_count]
          by_cases hj : j.val + 1 < k
          · simp only [hj, ↓reduceDIte, hw j, hw ⟨j.val + 1, hj⟩]
            have hle : j.val * r + (δ.take (j.val + 1)).sum ≤
                (j.val + 1) * r + (δ.take (j.val + 2)).sum := by
              have := hgap j hj; omega
            have hbound : (j.val + 1) * r + (δ.take (j.val + 2)).sum < pos.length := by
              rw [hpos_len]
              have hbj := hb ⟨j.val + 1, hj⟩
              dsimp only at hbj
              rw [show j.val + 1 + 1 = j.val + 2 by omega] at hbj
              omega
            rw [count_slice_occPositions_between S σ hle hbound]
            have := hgap j hj; omega
          · simp only [hj, ↓reduceDIte, hw j]
            rw [count_slice_occPositions_from S σ (by rw [hpos_len]; have := hb j; omega)]
            have hj_eq : j.val + 1 = k := by omega
            have hlast_j := hlast j hj_eq
            have hlen_eq : (occPositions S σ).length = occ.size := by
              rw [length_occPositions, hocc_size]
            omega
      · intro hp
        rcases hp with ⟨hstrict, hlt, hchar, hrep⟩
        -- Map each `p t` to its unique index `w t` in `occPositions S σ`
        have hex_w : ∀ t : Fin k, ∃ (idx : ℕ) (hi : idx < pos.length), pos[idx] = p t := by
          intro t
          have hmem : p t ∈ pos := (mem_occPositions_iff S σ (p t)).mpr ⟨hlt t, hchar t⟩
          exact List.mem_iff_getElem.mp hmem
        choose w hw_lt hw_eq using hex_w
        have hw_gap : ∀ (t : Fin k) (ht : t.val + 1 < k),
            w t + r ≤ w ⟨t.val + 1, ht⟩ := by
          intro t ht
          have hrep_t := hrep t
          simp only [ht, ↓reduceDIte] at hrep_t
          rw [replicate_sublist_iff_le_count, ← hw_eq t, ← hw_eq ⟨t.val + 1, ht⟩] at hrep_t
          have hw_le : w t ≤ w ⟨t.val + 1, ht⟩ := by
            by_contra hgt
            have hlt' : pos[w ⟨t.val + 1, ht⟩]'(hw_lt _) < pos[w t]'(hw_lt _) :=
              occPositions_strictMono S σ
                (show (⟨w ⟨t.val + 1, ht⟩, hw_lt _⟩ : Fin pos.length) < ⟨w t, hw_lt t⟩ from
                  by simp only [Fin.lt_def]; omega)
            rw [hw_eq, hw_eq] at hlt'
            have := hstrict (show t < ⟨t.val + 1, ht⟩ from by simp [Fin.lt_def])
            omega
          rw [count_slice_occPositions_between S σ hw_le (hw_lt _)] at hrep_t
          omega
        have hw_last : w ⟨k - 1, by omega⟩ + r ≤ pos.length := by
          have hrep_k := hrep ⟨k - 1, by omega⟩
          have hnot : ¬ ((k - 1) + 1 < k) := by omega
          simp only [hnot, ↓reduceDIte] at hrep_k
          rw [replicate_sublist_iff_le_count, ← hw_eq ⟨k - 1, by omega⟩,
            count_slice_occPositions_from S σ (hw_lt _)] at hrep_k
          have hlt_k : w ⟨k - 1, by omega⟩ < pos.length := hw_lt ⟨k - 1, by omega⟩
          have hadd := Nat.add_le_add_left hrep_k (w ⟨k - 1, by omega⟩)
          rwa [Nat.add_sub_of_le (le_of_lt hlt_k)] at hadd
        let δ : List ℕ := List.ofFn fun i : Fin (k + 1) ↦
          if h0 : i.val = 0 then w ⟨0, hk⟩
          else if hk' : i.val < k then
            w ⟨i.val, hk'⟩ - w ⟨i.val - 1, by omega⟩ - r
          else
            pos.length - w ⟨k - 1, by omega⟩ - r
        have hδ_len : δ.length = k + 1 := List.length_ofFn
        have hδ_take : ∀ m (hm : m < k), (δ.take (m + 1)).sum = w ⟨m, hm⟩ - m * r ∧
            m * r ≤ w ⟨m, hm⟩ := by
          intro m
          induction m with
          | zero =>
            intro hm
            rw [List.take_succ_eq_append_getElem (by omega), List.take_zero, List.nil_append,
              List.sum_singleton]
            simp [δ]
          | succ m ih =>
            intro hm
            rcases ih (by omega) with ⟨ihsum, ihle⟩
            have hgap_m := hw_gap ⟨m, by omega⟩ hm
            dsimp only at hgap_m
            rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton,
              ihsum]
            have hget : δ[m + 1]'(by omega) = w ⟨m + 1, hm⟩ - w ⟨m, by omega⟩ - r := by
              simp [δ, hm]
            rw [hget]
            have hmul : (m + 1) * r = m * r + r := by ring
            rw [hmul]
            omega
        have hδ_sum : δ.sum = occ.size - k * r := by
          have hsplit : δ = δ.take k ++ [δ[k]'(by omega)] := by
            have := List.take_succ_eq_append_getElem (l := δ) (i := k) (by omega)
            rwa [← hδ_len, List.take_length] at this
          have hsum_eq := congrArg List.sum hsplit
          rw [List.sum_append, List.sum_singleton] at hsum_eq
          have hlast_sum := hδ_take (k - 1) (by omega)
          have hkm1 : k - 1 + 1 = k := by omega
          rw [hkm1] at hlast_sum
          have hgetk : δ[k]'(by omega) = pos.length - w ⟨k - 1, by omega⟩ - r := by
            simp only [δ, List.getElem_ofFn, show k ≠ 0 by omega, lt_irrefl, ↓reduceDIte]
          rw [hsum_eq, hlast_sum.1, hgetk]
          have hmul : (k - 1) * r + r = k * r := by
            have : k = (k - 1) + 1 := by omega
            conv_rhs => rw [this]
            ring
          omega
        refine ⟨δ, (hdivs.1 δ).mpr ⟨hδ_len, hδ_sum⟩, ?_⟩
        funext t
        rw [buildSigmaStartAuxM_ret_apply, Nat.zero_add]
        rcases hδ_take t.val t.isLt with ⟨htsum, htle⟩
        have hidx : t.val * r + (δ.take (t.val + 1)).sum = w t := by
          rw [htsum]; exact Nat.add_sub_of_le htle
        rw [hidx, hocc_get (w t) (by have := hw_lt t; omega), hw_eq t]
    · rw [hret_eq, List.length_map, hdivs.2.2.1, hocc_size]
      simp [hkr]
    · rw [htime_eq]
      have hle : 2 * k + 1 ≤ 4 * k := by omega
      exact Nat.mul_le_mul_right _ hle
  · have hcond : ¬ (0 < k ∧ 0 < r ∧ k * r ≤ occ.size) := by omega
    have hret_eq : (enumPotentialSigmaStartsM r k occ).ret = [] := by
      unfold enumPotentialSigmaStartsM
      simp [hcond]
    have htime_eq : (enumPotentialSigmaStartsM r k occ).time = 0 := by
      unfold enumPotentialSigmaStartsM
      simp [hcond]
    refine ⟨by rw [hret_eq]; exact List.nodup_nil, ?_, ?_, ?_⟩
    · intro p
      rw [hret_eq]
      simp only [List.not_mem_nil, false_iff]
      intro hp
      -- Every `σ`-start requires at least `k * r` occurrences of `σ` in `S`
      rcases hp with ⟨hstrict, hlt, hchar, hrep⟩
      have hcnt_sum : ∀ m (hm : m ≤ k), m * r ≤
          (slice S (if h : 0 < m then p ⟨0, by omega⟩ else S.length)
            (if h : m < k then p ⟨m, h⟩ else S.length)).count σ := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          cases m with
          | zero =>
            simp only [Nat.zero_add, Nat.one_mul, Nat.zero_lt_one, ↓reduceDIte]
            have := (replicate_sublist_iff_le_count _ σ r).mp (hrep ⟨0, hm⟩)
            simpa using this
          | succ m' =>
            have ih' := ih (by omega)
            have h0 : 0 < m' + 1 := Nat.zero_lt_succ _
            have h1 : m' + 1 < k := by omega
            simp only [h0, h1, ↓reduceDIte] at ih'
            simp only [Nat.zero_lt_succ, ↓reduceDIte]
            have hrep_m := (replicate_sublist_iff_le_count _ σ r).mp (hrep ⟨m' + 1, h1⟩)
            dsimp only at hrep_m
            have hle1 : p ⟨0, by omega⟩ ≤ p ⟨m' + 1, h1⟩ :=
              le_of_lt (hstrict (show (⟨0, by omega⟩ : Fin k) < ⟨m' + 1, h1⟩ from
                by simp [Fin.lt_def]))
            have hle2 : p ⟨m' + 1, h1⟩ ≤
                if h : m' + 1 + 1 < k then p ⟨m' + 1 + 1, h⟩ else S.length := by
              split_ifs with h2
              · exact le_of_lt (hstrict (show (⟨m' + 1, h1⟩ : Fin k) < ⟨m' + 1 + 1, h2⟩ from
                  by simp [Fin.lt_def]))
              · exact le_of_lt (hlt ⟨m' + 1, h1⟩)
            rw [← slice_append_slice S hle1 hle2, List.count_append]
            have hmul : (m' + 1 + 1) * r = (m' + 1) * r + r := by ring
            omega
      have htot := hcnt_sum k le_rfl
      simp only [hk, lt_irrefl, ↓reduceDIte] at htot
      have hle_S : (slice S (p ⟨0, hk⟩) S.length).count σ ≤ S.count σ :=
        (slice_sublist_self S _ _).count_le σ
      omega
    · rw [hret_eq, List.length_nil]
      simp [hkr]
    · rw [htime_eq]
      exact Nat.zero_le _

end Algorithm4

section Section4Lemmas

variable {α : Type*} [DecidableEq α]

/-- Lemma 4.1 (`lemma:EnumeratePotentialcorrectness`): the set of all `σ`-starts for `σ^r` in `S`
is finite and has cardinality at most `choose (S.count σ - r * k + k) k`. -/
theorem lemma_4_1_card_sigmaStarts_le {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (S : List α) (σ : α) :
    { p : Fin k → ℕ | IsSigmaStart k r S σ p }.Finite ∧
    { p : Fin k → ℕ | IsSigmaStart k r S σ p }.ncard ≤
      Nat.choose (S.count σ - r * k + k) k := by
  have hA1 := lemma_A_1_enumPotentialSigmaStarts hk hr S σ
  set L := (enumPotentialSigmaStartsM r k (occPositions S σ).toArray).ret
  have hset : { p : Fin k → ℕ | IsSigmaStart k r S σ p } = (L.toFinset : Set (Fin k → ℕ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    exact (hA1.2.1 p).symm
  rw [hset]
  refine ⟨L.toFinset.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hA1.1, hA1.2.2.1, Nat.mul_comm r k]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- Exact cardinality refinement of Lemma 4.1 when `r * k ≤ S.count σ`. -/
theorem lemma_4_1_card_sigmaStarts_eq {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (S : List α) (σ : α) (hkr : r * k ≤ S.count σ) :
    { p : Fin k → ℕ | IsSigmaStart k r S σ p }.ncard =
      Nat.choose (S.count σ - r * k + k) k := by
  have hA1 := lemma_A_1_enumPotentialSigmaStarts hk hr S σ
  set L := (enumPotentialSigmaStartsM r k (occPositions S σ).toArray).ret
  have hset : { p : Fin k → ℕ | IsSigmaStart k r S σ p } = (L.toFinset : Set (Fin k → ℕ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    exact (hA1.2.1 p).symm
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hA1.1, hA1.2.2.1]
  have hkr' : k * r ≤ S.count σ := by rwa [Nat.mul_comm]
  simp [hkr', Nat.mul_comm r k]

/-- Section 4.1 (L568): for `r > 0`, a `σ`-start for `σ^r` in `S` is equivalent to a `σ`-split
point for `([], σ^{r - 1})` in `S`. -/
theorem isSigmaStart_iff_isSigmaSplitPoint {k r : ℕ} (hr : 0 < r)
    (S : List α) (σ : α) (p : Fin k → ℕ) :
    IsSigmaStart k r S σ p ↔ IsSigmaSplitPoint k S [] (List.replicate (r - 1) σ) σ p := by
  set B := List.replicate (r - 1) σ
  have hrep_eq : List.replicate r σ = σ :: B := by
    cases r with
    | zero => omega
    | succ r' => rfl
  constructor
  · rintro ⟨hstrict, hlt, hchar, hrep⟩
    have hnext_bound : ∀ i : Fin k, ∃ j,
        nextPt S B (p i) = some j ∧
        j < (if h : i.val + 1 < k then p ⟨i.val + 1, h⟩ else S.length) := by
      intro i
      set e := if h : i.val + 1 < k then p ⟨i.val + 1, h⟩ else S.length
      have hpe : p i < e := by
        dsimp only [e]
        split_ifs with hi
        · exact hstrict (show i < ⟨i.val + 1, hi⟩ from by simp [Fin.lt_def])
        · exact hlt i
      have heS : e ≤ S.length := by
        dsimp only [e]
        split_ifs with hi
        · exact le_of_lt (hlt ⟨i.val + 1, hi⟩)
        · exact le_rfl
      have hS_pi : S[p i]'(hlt i) = σ := by
        have := hchar i
        rw [List.getElem?_eq_getElem (hlt i)] at this
        exact Option.some.inj this
      have hsub_r : σ :: B <+ σ :: slice S (p i + 1) e := by
        have hsl : slice S (p i) e = σ :: slice S (p i + 1) e := by
          rw [slice_cons_left S hpe (hlt i), hS_pi]
        rw [← hrep_eq, ← hsl]
        exact hrep i
      have hsub_B : B <+ slice S (p i + 1) e := by
        cases hsub_r with
        | cons _ h' => exact (List.sublist_cons_self σ B).trans h'
        | cons_cons _ h' => exact h'
      by_cases hB : B = []
      · refine ⟨p i, ?_, hpe⟩
        rw [hB, nextPt_nil S (hlt i)]
      · have hpi1_lt : p i + 1 < e := by
          by_contra hle
          have hnil : slice S (p i + 1) e = [] := slice_eq_nil_of_le S (by omega)
          rw [hnil, List.sublist_nil] at hsub_B
          exact hB hsub_B
        have hB_drop : B <+ S.drop (p i + 1) := by
          rw [← slice_length_end]
          exact hsub_B.trans (slice_sublist_of_le S le_rfl heS)
        cases hj : nextPt S B (p i) with
        | none => exact absurd hB_drop ((nextPt_eq_none_iff S B (hlt i)).mp hj)
        | some j =>
          refine ⟨j, rfl, ?_⟩
          rcases (nextPt_eq_some_iff S B (hlt i)).mp hj with ⟨_, _, _, hmin⟩
          by_contra hge
          have hsub' : B <+ slice S (p i + 1) ((e - 1) + 1) := by
            rwa [Nat.sub_add_cancel (by omega)]
          exact hmin (e - 1) (by omega) (by omega) hsub'
    refine ⟨fun i ↦ ⟨hlt i, hchar i⟩, ?_, ?_⟩
    · intro i
      rcases hnext_bound i with ⟨j, hj, _⟩
      exact ⟨by rw [prevPt_nil S (hlt i)]; rfl, by rw [hj]; rfl⟩
    · intro i hi
      rcases hnext_bound i with ⟨j, hj, hje⟩
      simp only [hi, ↓reduceDIte] at hje
      exact ⟨j, p ⟨i.val + 1, hi⟩, hj, prevPt_nil S (hlt ⟨i.val + 1, hi⟩), hje⟩
  · intro hp
    have hstrict := hp.strictMono
    refine ⟨hstrict, fun i ↦ (hp.1 i).1, fun i ↦ (hp.1 i).2, fun i ↦ ?_⟩
    set e := if h : i.val + 1 < k then p ⟨i.val + 1, h⟩ else S.length
    have hpe : p i < e := by
      dsimp only [e]
      split_ifs with hi
      · exact hstrict (show i < ⟨i.val + 1, hi⟩ from by simp [Fin.lt_def])
      · exact (hp.1 i).1
    have hS_pi : S[p i]'((hp.1 i).1) = σ := by
      have := (hp.1 i).2
      rw [List.getElem?_eq_getElem (hp.1 i).1] at this
      exact Option.some.inj this
    have hsub_B : B <+ slice S (p i + 1) e := by
      by_cases hi : i.val + 1 < k
      · rcases hp.2.2 i hi with ⟨j, l, hj, hl, hjl⟩
        have hl_eq : l = p ⟨i.val + 1, hi⟩ :=
          Option.some.inj (hl.symm.trans (prevPt_nil S (hp.1 ⟨i.val + 1, hi⟩).1))
        subst hl_eq
        rcases (nextPt_eq_some_iff S B (hp.1 i).1).mp hj with ⟨_, _, hBsub, _⟩
        have heq : e = p ⟨i.val + 1, hi⟩ := by simp [e, hi]
        rw [heq]
        exact hBsub.trans (slice_sublist_of_le S le_rfl (by omega))
      · rcases Option.isSome_iff_exists.mp (hp.2.1 i).2 with ⟨j, hj⟩
        rcases (nextPt_eq_some_iff S B (hp.1 i).1).mp hj with ⟨_, hjS, hBsub, _⟩
        have heq : e = S.length := by simp [e, hi]
        rw [heq]
        exact hBsub.trans (slice_sublist_of_le S le_rfl (by omega))
    rw [hrep_eq, slice_cons_left S hpe (hp.1 i).1, hS_pi]
    exact List.Sublist.cons_cons σ hsub_B

/-- Helper: shifting a `σ`-split point in `V` rightward by `U.length` yields a `σ`-split point in
`U ++ V` whose leftmost `prevPt` is at least `U.length`. -/
private theorem prevPt_append_shift (U V A : List α) {i l : ℕ} (hi : i < V.length)
    (hl : prevPt V A i = some l) :
    ∃ l', prevPt (U ++ V) A (U.length + i) = some l' ∧ U.length + l ≤ l' := by
  have hiUV : U.length + i < (U ++ V).length := by rw [List.length_append]; omega
  rcases (prevPt_eq_some_iff V A hi).mp hl with ⟨hli, hsub, _⟩
  have hslice_eq : slice (U ++ V) (U.length + l) (U.length + i) = slice V l i :=
    slice_append_right U V l i
  have hsubUV : A <+ slice (U ++ V) (U.length + l) (U.length + i) := hslice_eq ▸ hsub
  cases h : prevPt (U ++ V) A (U.length + i) with
  | none =>
    rw [prevPt_eq_none_iff (U ++ V) A hiUV] at h
    exact absurd
      (hsubUV.trans
        (by rw [← slice_zero]; exact slice_sublist_of_le (U ++ V) (Nat.zero_le _) le_rfl))
      h
  | some l' =>
    refine ⟨l', rfl, ?_⟩
    rcases (prevPt_eq_some_iff (U ++ V) A hiUV).mp h with ⟨_, _, hmax⟩
    by_contra hlt
    exact hmax (U.length + l) (by omega) (by omega) hsubUV

private theorem nextPt_append_shift (U V B : List α) {i j : ℕ} (hi : i < V.length)
    (hj : nextPt V B i = some j) :
    nextPt (U ++ V) B (U.length + i) = some (U.length + j) := by
  have hiUV : U.length + i < (U ++ V).length := by rw [List.length_append]; omega
  rw [nextPt_eq_some_iff (U ++ V) B hiUV]
  rcases (nextPt_eq_some_iff V B hi).mp hj with ⟨hij, hjV, hsub, hmin⟩
  have hslice_eq : ∀ b, slice (U ++ V) (U.length + i + 1) (U.length + b + 1) =
      slice V (i + 1) (b + 1) := by
    intro b
    simpa [Nat.add_assoc] using slice_append_right U V (i + 1) (b + 1)
  refine ⟨by omega, by rw [List.length_append]; omega, by rwa [hslice_eq j], ?_⟩
  intro j' hj'1 hj'2 hsub'
  have hj'eq : U.length + (j' - U.length) = j' := by omega
  rw [← hj'eq, hslice_eq (j' - U.length)] at hsub'
  exact hmin (j' - U.length) (by omega) (by omega) hsub'

/-- Helper for Lemma 4.2: `repeatList k (A ++ [σ] ++ B) <+ S` iff a `σ`-split point exists,
for any `k : ℕ`. -/
private theorem repeatList_sublist_iff_exists_sigmaSplitPoint {k : ℕ}
    (S A B : List α) (σ : α) :
    repeatList k (A ++ [σ] ++ B) <+ S ↔ ∃ p : Fin k → ℕ, IsSigmaSplitPoint k S A B σ p := by
  constructor
  · intro hkrep
    induction k generalizing S with
    | zero =>
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      rw [repeatList_succ] at hkrep
      rcases append_sublist_split hkrep with ⟨U, V, hUV, hXU, hXV⟩
      rw [List.append_assoc] at hXU
      rcases append_sublist_split hXU with ⟨U₁, U₂, hUeq, hAU1, hσBU2⟩
      have hsplit_σ : ∀ L : List α, σ :: B <+ L →
          ∃ L₁ L₂, L = L₁ ++ [σ] ++ L₂ ∧ B <+ L₂ := by
        intro L hL
        induction L with
        | nil => cases hL
        | cons x L ihL =>
          cases hL with
          | cons _ h' =>
            rcases ihL h' with ⟨L₁, L₂, rfl, hBL2⟩
            exact ⟨x :: L₁, L₂, by simp [List.append_assoc], hBL2⟩
          | cons_cons _ h' => exact ⟨[], L, by simp, h'⟩
      rcases hsplit_σ U₂ (by simpa using hσBU2) with ⟨V₁, V₂, hU2eq, hBV2⟩
      set p0 := (U₁ ++ V₁).length
      have hU_full : U = (U₁ ++ V₁) ++ [σ] ++ V₂ := by
        rw [hUeq, hU2eq]; simp [List.append_assoc]
      have hp0_lt_U : p0 < U.length := by
        rw [hU_full]; simp [p0]
      have hp0_lt_S : p0 < S.length := by
        rw [hUV, List.length_append]; omega
      have hS_p0 : S[p0]? = some σ := by
        rw [hUV, hU_full]
        have h1 : (U₁ ++ V₁ ++ [σ] ++ V₂ ++ V) = (U₁ ++ V₁) ++ (σ :: (V₂ ++ V)) := by
          simp [List.append_assoc]
        rw [h1, List.getElem?_append_right (le_rfl : p0 ≤ p0), Nat.sub_self,
          List.getElem?_cons_zero]
      have hA_take : A <+ S.take p0 := by
        rw [hUV, hU_full]
        have h1 : (U₁ ++ V₁ ++ [σ] ++ V₂ ++ V).take p0 = U₁ ++ V₁ := by
          have h2 : U₁ ++ V₁ ++ [σ] ++ V₂ ++ V = (U₁ ++ V₁) ++ ([σ] ++ V₂ ++ V) := by
            simp [List.append_assoc]
          rw [h2, List.take_left]
        rw [h1]
        exact hAU1.trans (List.sublist_append_left U₁ V₁)
      have hprev0 : (prevPt S A p0).isSome := by
        cases h : prevPt S A p0 with
        | none => exact absurd hA_take ((prevPt_eq_none_iff S A hp0_lt_S).mp h)
        | some _ => rfl
      have hnext0_lt : ∃ j0, nextPt S B p0 = some j0 ∧ j0 < U.length := by
        have hslice_V2 : slice S (p0 + 1) U.length = V₂ := by
          rw [hUV, slice_append_left U V le_rfl, hU_full]
          have h1 : U₁ ++ V₁ ++ [σ] ++ V₂ = (U₁ ++ V₁ ++ [σ]) ++ V₂ := by
            simp [List.append_assoc]
          have hlen1 : (U₁ ++ V₁ ++ [σ]).length = p0 + 1 := by simp [p0]; omega
          rw [h1, List.length_append, hlen1, slice_append_right_of_le _ _ (by omega),
            hlen1, Nat.sub_self, Nat.add_sub_cancel_left, slice_zero_length]
        by_cases hB : B = []
        · exact ⟨p0, by rw [hB, nextPt_nil S hp0_lt_S], hp0_lt_U⟩
        · have hV2_ne : V₂ ≠ [] := by
            intro hnil; rw [hnil, List.sublist_nil] at hBV2; exact hB hBV2
          have hV2_pos : 0 < V₂.length := List.length_pos_of_ne_nil hV2_ne
          have hU_gt : p0 + 1 < U.length := by rw [hU_full]; simp [p0]; omega
          have hB_drop : B <+ S.drop (p0 + 1) := by
            rw [← slice_length_end]
            have hle : U.length ≤ S.length := by rw [hUV, List.length_append]; omega
            exact (hslice_V2 ▸ hBV2).trans (slice_sublist_of_le S le_rfl hle)
          cases hj : nextPt S B p0 with
          | none => exact absurd hB_drop ((nextPt_eq_none_iff S B hp0_lt_S).mp hj)
          | some j0 =>
            refine ⟨j0, rfl, ?_⟩
            rcases (nextPt_eq_some_iff S B hp0_lt_S).mp hj with ⟨_, _, _, hmin⟩
            by_contra hge
            have hsub' : B <+ slice S (p0 + 1) ((U.length - 1) + 1) := by
              rw [Nat.sub_add_cancel (by omega), hslice_V2]
              exact hBV2
            exact hmin (U.length - 1) (by omega) (by omega) hsub'
      rcases ih V hXV with ⟨q, hq⟩
      let p : Fin (k + 1) → ℕ := Fin.cons p0 (fun i ↦ U.length + q i)
      refine ⟨p, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact ⟨hp0_lt_S, hS_p0⟩
        · intro j
          simp only [p, Fin.cons_succ]
          have hjV := (hq.1 j).1
          refine ⟨by rw [hUV, List.length_append]; omega, ?_⟩
          rw [hUV, List.getElem?_append_right (Nat.le_add_right U.length (q j)),
            Nat.add_sub_cancel_left]
          exact (hq.1 j).2
      · intro i
        refine Fin.cases ?_ ?_ i
        · rcases hnext0_lt with ⟨j0, hj0, _⟩
          exact ⟨hprev0, by simp [p, hj0]⟩
        · intro j
          simp only [p, Fin.cons_succ]
          rcases Option.isSome_iff_exists.mp (hq.2.1 j).1 with ⟨l, hl⟩
          rcases Option.isSome_iff_exists.mp (hq.2.1 j).2 with ⟨r', hr'⟩
          rcases prevPt_append_shift U V A (hq.1 j).1 hl with ⟨l', hl', _⟩
          have hr'' := nextPt_append_shift U V B (hq.1 j).1 hr'
          rw [hUV]
          exact ⟨by rw [hl']; rfl, by rw [hr'']; rfl⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · intro hi0
          have hk0 : 0 < k := by omega
          rcases hnext0_lt with ⟨j0, hj0, hj0U⟩
          rcases Option.isSome_iff_exists.mp (hq.2.1 ⟨0, hk0⟩).1 with ⟨l, hl⟩
          rcases prevPt_append_shift U V A (hq.1 ⟨0, hk0⟩).1 hl with ⟨l', hl', hl'ge⟩
          refine ⟨j0, l', ?_, ?_, by omega⟩
          · simpa [p] using hj0
          · have hidx : (⟨(0 : Fin (k + 1)).val + 1, hi0⟩ : Fin (k + 1)) = Fin.succ ⟨0, hk0⟩ := rfl
            rw [hidx]; simp only [p, Fin.cons_succ]; rwa [hUV]
        · intro j hij
          have hj_lt : j.val + 1 < k := by simp only [Fin.val_succ] at hij; omega
          rcases hq.2.2 j hj_lt with ⟨r1, l2, hr1, hl2, hlt12⟩
          have hr1' := nextPt_append_shift U V B (hq.1 j).1 hr1
          rcases prevPt_append_shift U V A (hq.1 ⟨j.val + 1, hj_lt⟩).1 hl2 with ⟨l2', hl2', hl2'ge⟩
          refine ⟨U.length + r1, l2', ?_, ?_, by omega⟩
          · simp only [p, Fin.cons_succ]; rwa [hUV]
          · have hidx : (⟨j.succ.val + 1, hij⟩ : Fin (k + 1)) = Fin.succ ⟨j.val + 1, hj_lt⟩ := by
              ext; simp
            rw [hidx]; simp only [p, Fin.cons_succ]; rwa [hUV]
  · rintro ⟨p, hp⟩
    -- Build `repeatList m (A ++ [σ] ++ B)` inside `S.take (j_{m-1} + 1)` by induction on `m ≤ k`
    have hstep : ∀ i : Fin k, ∃ l j,
        prevPt S A (p i) = some l ∧ nextPt S B (p i) = some j ∧
        l ≤ p i ∧ p i ≤ j ∧ j < S.length ∧ A ++ [σ] ++ B <+ slice S l (j + 1) := by
      intro i
      rcases Option.isSome_iff_exists.mp (hp.2.1 i).1 with ⟨l, hl⟩
      rcases Option.isSome_iff_exists.mp (hp.2.1 i).2 with ⟨j, hj⟩
      rcases (prevPt_eq_some_iff S A (hp.1 i).1).mp hl with ⟨hlp, hAsub, _⟩
      rcases (nextPt_eq_some_iff S B (hp.1 i).1).mp hj with ⟨hpj, hjS, hBsub, _⟩
      have hS_pi : S[p i]'((hp.1 i).1) = σ := by
        have := (hp.1 i).2
        rw [List.getElem?_eq_getElem (hp.1 i).1] at this
        exact Option.some.inj this
      have hslice : slice S l (j + 1) =
          slice S l (p i) ++ [σ] ++ slice S (p i + 1) (j + 1) := by
        rw [← slice_append_slice S hlp (by omega : p i ≤ j + 1),
          slice_cons_left S (by omega : p i < j + 1) (hp.1 i).1, hS_pi]
        simp [List.append_assoc]
      refine ⟨l, j, hl, hj, hlp, hpj, hjS, ?_⟩
      rw [hslice]
      exact (hAsub.append (List.Sublist.refl [σ])).append hBsub
    have hbuild : ∀ m (hm : m ≤ k),
        repeatList m (A ++ [σ] ++ B) <+
          (if h0 : 0 < m then
            S.take ((nextPt S B (p ⟨m - 1, by omega⟩)).getD 0 + 1)
          else []) := by
      intro m
      induction m with
      | zero => intro _; simp [repeatList_zero]
      | succ m ih =>
        intro hm
        rw [repeatList_succ_right]
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
        rcases hstep ⟨m, hm⟩ with ⟨lm, jm, hlm, hjm, _, _, _, hXsub⟩
        simp only [hjm, Option.getD_some]
        cases m with
        | zero =>
          rw [repeatList_zero, List.nil_append]
          rw [← slice_zero]
          exact hXsub.trans (slice_sublist_of_le S (Nat.zero_le lm) le_rfl)
        | succ m' =>
          have ih' := ih (by omega)
          simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at ih'
          rcases hp.2.2 ⟨m', by omega⟩ hm with ⟨jprev, lcurr, hjprev, hlcurr, hjlt⟩
          have hl_eq : lcurr = lm := Option.some.inj (hlcurr.symm.trans hlm)
          subst hl_eq
          simp only [hjprev, Option.getD_some] at ih'
          have hsplit : S.take (jm + 1) = S.take (jprev + 1) ++ slice S (jprev + 1) (jm + 1) := by
            rw [← slice_zero, ← slice_zero, slice_append_slice S (Nat.zero_le _) (by omega)]
          rw [hsplit]
          exact ih'.append (hXsub.trans (slice_sublist_of_le S (by omega) le_rfl))
    have hfinal := hbuild k le_rfl
    split_ifs at hfinal
    · exact hfinal.trans (List.take_sublist _ S)
    · exact hfinal.trans (List.nil_sublist S)

/-- Lemma 4.2 (`lemma:bicond-krep`): for `k > 0`, `A ++ [σ] ++ B` is a `k`-repeating subsequence
of `S` if and only if there exists a `σ`-split point `p : Fin k → ℕ` for `A` and `B` in `S`. -/
theorem lemma_4_2_isKRepeating_iff_exists_sigmaSplitPoint {k : ℕ} (hk : 0 < k)
    (S A B : List α) (σ : α) :
    IsKRepeating k S (A ++ [σ] ++ B) ↔ ∃ p : Fin k → ℕ, IsSigmaSplitPoint k S A B σ p := by
  rw [← repeatList_sublist_iff_exists_sigmaSplitPoint S A B σ]
  constructor
  · exact fun h ↦ h.2
  · intro hrep
    refine ⟨?_, hrep⟩
    cases k with
    | zero => omega
    | succ k' =>
      rw [repeatList_succ] at hrep
      exact (List.sublist_append_left _ _).trans hrep

/-- Lemma 4.3 (`lemma:split-implies-split`): if `A <+ A'` and `B <+ B'`, then every `σ`-split
point for `(A', B')` in `S` is also a `σ`-split point for `(A, B)` in `S`. -/
theorem lemma_4_3_sigmaSplitPoint_of_sublist {k : ℕ} {S A A' B B' : List α} {σ : α}
    {p : Fin k → ℕ} (hAA' : A <+ A') (hBB' : B <+ B')
    (hp : IsSigmaSplitPoint k S A' B' σ p) :
    IsSigmaSplitPoint k S A B σ p := by
  refine ⟨hp.1, ?_, ?_⟩
  · intro i
    rcases Option.isSome_iff_exists.mp (hp.2.1 i).1 with ⟨l', hl'⟩
    rcases Option.isSome_iff_exists.mp (hp.2.1 i).2 with ⟨j', hj'⟩
    rcases prevPt_antitone (hp.1 i).1 hAA' hl' with ⟨l, hl, _⟩
    rcases nextPt_mono (hp.1 i).1 hBB' hj' with ⟨j, hj, _⟩
    exact ⟨by rw [hl]; rfl, by rw [hj]; rfl⟩
  · intro i hi
    rcases hp.2.2 i hi with ⟨j', l', hj', hl', hj'l'⟩
    rcases nextPt_mono (hp.1 i).1 hBB' hj' with ⟨j, hj, hjj'⟩
    rcases prevPt_antitone (hp.1 ⟨i.val + 1, hi⟩).1 hAA' hl' with ⟨l, hl, hl'l⟩
    exact ⟨j, l, hj, hl, by omega⟩

/-- Every `σ`-split point for `(A, B)` with `σ ∉ A` is a `σ`-start for `σ^{(A ++ [σ] ++ B).count σ}`
in `S`. -/
theorem sigmaSplitPoint_isSigmaStart {k : ℕ} {S A B : List α} {σ : α} {p : Fin k → ℕ}
    (hp : IsSigmaSplitPoint k S A B σ p) (hA : σ ∉ A) :
    IsSigmaStart k ((A ++ [σ] ++ B).count σ) S σ p := by
  have hcnt : (A ++ [σ] ++ B).count σ = 1 + B.count σ := by
    rw [List.count_append, List.count_append, List.count_eq_zero.mpr hA, List.count_singleton_self,
      Nat.zero_add]
  rw [hcnt, isSigmaStart_iff_isSigmaSplitPoint (by omega : 0 < 1 + B.count σ)]
  simp only [Nat.add_sub_cancel_left]
  exact lemma_4_3_sigmaSplitPoint_of_sublist (List.nil_sublist A)
    ((replicate_sublist_iff_le_count B σ (B.count σ)).mpr le_rfl) hp

/-- Corollary A.1 (`lemma:EnumeratePotentialcorrectnessX`): for `k > 0`, a `k`-repeating
subsequence `X` of `S`, and `σ ∈ X`,
`enumPotentialSigmaStartsM (X.count σ) k (occPositions S σ).toArray`
yields every `σ`-start for `σ^{X.count σ}` in `S`, and in particular every `σ`-split point for any
extension `(A', B')` of the first-`σ` split `(A₀, B₀)` of `X`. -/
theorem corollary_A_1_enumPotentialSigmaStarts_of_kRepeating {k : ℕ} (hk : 0 < k)
    {S X : List α} {σ : α} (_hX : IsKRepeating k S X) (hσ : σ ∈ X) :
    (∀ p : Fin k → ℕ,
      IsSigmaStart k (X.count σ) S σ p ↔
        p ∈ (enumPotentialSigmaStartsM (X.count σ) k (occPositions S σ).toArray).ret) ∧
    (∀ A₀ B₀ A' B' : List α, X = A₀ ++ [σ] ++ B₀ → σ ∉ A₀ → A₀ <+ A' → B₀ <+ B' →
      ∀ p : Fin k → ℕ, IsSigmaSplitPoint k S A' B' σ p →
        p ∈ (enumPotentialSigmaStartsM (X.count σ) k (occPositions S σ).toArray).ret) := by
  have hr : 0 < X.count σ := List.count_pos_iff.mpr hσ
  have hA1 := lemma_A_1_enumPotentialSigmaStarts hk hr S σ
  refine ⟨fun p ↦ (hA1.2.1 p).symm, ?_⟩
  intro A₀ B₀ A' B' hXeq hA0 hAA' hBB' p hp'
  have hp0 : IsSigmaSplitPoint k S A₀ B₀ σ p :=
    lemma_4_3_sigmaSplitPoint_of_sublist hAA' hBB' hp'
  have hstart : IsSigmaStart k (X.count σ) S σ p := by
    rw [hXeq]
    exact sigmaSplitPoint_isSigmaStart hp0 hA0
  exact (hA1.2.1 p).mpr hstart

end Section4Lemmas

end

end Papers.arxiv_2601_12200
