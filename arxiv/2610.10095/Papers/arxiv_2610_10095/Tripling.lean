module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Lesmana, Theodore Tjugiarto, "Making
   Every Number from 1 to N Under a Fixed Cycle of $+$, $\times$, $-$, $\div$", arXiv:2610.10095,
   https://arxiv.org/abs/2610.10095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10095.Rules

/-!
# Tripling Construction for AMSD Number Sequences

Formalizes the block tripling extension (`P` to `3 * P` for `P ≡ 2 [MOD 4]` with `10 ≤ P`) from
`amsd_v2_revised.tex` (`arXiv:2610.10095v2`, Sections 6.2–6.5)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_10095.triplingAnchor`: anchor value `3 * (P - j)` for round `j`.
- `Papers.arxiv_2610_10095.triplingRound`: the four `(M, S, D, A)` moves in round `j`.
- `Papers.arxiv_2610_10095.triplingPrefix`, `triplingMoves`: prefix of `k` rounds and full
  `P / 2`-round tripling sequence of length `2 * P`.
- `Papers.arxiv_2610_10095.triplingDiv_mod3_zero`, `triplingDiv_mod3_one`,
  `triplingDiv_mod3_two`: modulo-3 division numerator identities.
- `Papers.arxiv_2610_10095.table_p10_example`: move-by-move verification of `triplingMoves 10`.
- `Papers.arxiv_2610_10095.triplingState`: closed-form invariant after `k ≥ 3` tripling rounds.
- `Papers.arxiv_2610_10095.runMoves_triplingPrefix`, `runMoves_triplingMoves`: soundness of the
  tripling prefix and full tripling extension.
- `Papers.arxiv_2610_10095.triplingState_full`, `triplingState_drop_one`,
  `triplingState_drop_two`, `triplingPrefix_drop_one`, `triplingPrefix_drop_two`: kept-prefix
  states after deleting zero, one, or two final rounds.
- `Papers.arxiv_2610_10095.tripling_append`, `tripling`, `tripling_append_from`,
  `tripling_from`: extending a perfect sequence for `P` to `3 * P`.

## Source correspondence

-  &  (Sections 6.2–6.3): `triplingAnchor`,
  `triplingState`.
- , , , `tab:rounds`,
  `tab:divisions`, `tab:p10` (Sections 6.4–6.5): `triplingRound`, `triplingPrefix`,
  `triplingMoves`, `triplingDiv_mod3_zero`, `triplingDiv_mod3_one`, `triplingDiv_mod3_two`,
  `table_p10_example`.
-  (Lemma 2) &  (Section 12): `tripling`,
  `tripling_append`, `tripling_from`, `tripling_append_from`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10095

/-- Anchor value `3 * (P - j)` produced by multiplication in round `j` of the tripling
construction. -/
def triplingAnchor (P j : ℕ) : ℤ := 3 * ((P : ℤ) - j)

theorem triplingAnchor_def (P j : ℕ) :
    triplingAnchor P j = 3 * ((P : ℤ) - j) := rfl

/-- Decrementing the round index increases the anchor value by `3` from `triplingAnchor P (j + 1)`
to `triplingAnchor P j`. -/
theorem triplingAnchor_succ (P j : ℕ) :
    triplingAnchor P (j + 1) = triplingAnchor P j - 3 := by
  simp only [triplingAnchor]
  push_cast
  omega

/-- Every anchor `triplingAnchor P j` for `j < P / 2` (`P` even) lies strictly above `3 * P / 2`
and at most `3 * P`. -/
theorem triplingAnchor_bounds {P j : ℕ} (heven : P % 2 = 0) (hj : j < P / 2) :
    3 * (P : ℤ) / 2 < triplingAnchor P j ∧ triplingAnchor P j ≤ 3 * (P : ℤ) := by
  simp only [triplingAnchor]
  omega

/-- The four moves `(M, S, D, A)` in round `j` of the tripling extension from `P` to `3 * P`. -/
def triplingRound (P j : ℕ) : List (ℤ × ℤ) :=
  let divMove : ℤ × ℤ :=
    if j = 0 then (3 * (P : ℤ), 2)
    else if j = 1 then (3 * (P : ℤ) - 4, 2)
    else if j = 2 then (3 * (P : ℤ) - 2, 2)
    else (3 * (P : ℤ) - 2 * j, 2)
  let addMove : ℤ × ℤ :=
    if j = 0 then (3 * (P : ℤ) / 2, 1)
    else (triplingAnchor P j, 1)
  [(3, (P : ℤ) - j), (triplingAnchor P j, 1), divMove, addMove]

theorem triplingRound_zero (P : ℕ) :
    triplingRound P 0 =
      [(3, (P : ℤ)), (3 * (P : ℤ), 1), (3 * (P : ℤ), 2), (3 * (P : ℤ) / 2, 1)] := by
  simp [triplingRound, triplingAnchor]

theorem triplingRound_one (P : ℕ) :
    triplingRound P 1 =
      [(3, (P : ℤ) - 1), (triplingAnchor P 1, 1), (3 * (P : ℤ) - 4, 2),
        (triplingAnchor P 1, 1)] := by
  simp [triplingRound]

theorem triplingRound_two (P : ℕ) :
    triplingRound P 2 =
      [(3, (P : ℤ) - 2), (triplingAnchor P 2, 1), (3 * (P : ℤ) - 2, 2),
        (triplingAnchor P 2, 1)] := by
  simp [triplingRound]

/-- Explicit move list for round `j` when `3 ≤ j`. -/
theorem triplingRound_of_three_le {P j : ℕ} (hj : 3 ≤ j) :
    triplingRound P j =
      [(3, (P : ℤ) - j), (triplingAnchor P j, 1), (3 * (P : ℤ) - 2 * j, 2),
        (triplingAnchor P j, 1)] := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 2 := by omega
  simp [triplingRound, h0, h1, h2]

@[simp]
theorem triplingRound_length (P j : ℕ) : (triplingRound P j).length = 4 := by
  simp [triplingRound]

/-- First `k` rounds (`0 ≤ j < k`) of the tripling construction for `P`. -/
def triplingPrefix (P k : ℕ) : List (ℤ × ℤ) :=
  (List.range k).flatMap (triplingRound P)

/-- Complete `P / 2`-round tripling sequence extending `{1, ..., P}` to `{1, ..., 3 * P}`. -/
def triplingMoves (P : ℕ) : List (ℤ × ℤ) :=
  triplingPrefix P (P / 2)

theorem triplingMoves_eq (P : ℕ) : triplingMoves P = triplingPrefix P (P / 2) := rfl

@[simp]
theorem triplingPrefix_zero (P : ℕ) : triplingPrefix P 0 = [] := by
  simp [triplingPrefix]

/-- Appending round `k` extends `triplingPrefix P k` to `triplingPrefix P (k + 1)`. -/
theorem triplingPrefix_succ (P k : ℕ) :
    triplingPrefix P (k + 1) = triplingPrefix P k ++ triplingRound P k := by
  simp [triplingPrefix, List.range_succ, List.flatMap_append]

@[simp]
theorem triplingPrefix_length (P k : ℕ) : (triplingPrefix P k).length = 4 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [triplingPrefix_succ, List.length_append, ih, triplingRound_length]
    omega

/-- Length of `triplingMoves P` is `2 * P` whenever `P` is even. -/
theorem triplingMoves_length {P : ℕ} (heven : P % 2 = 0) :
    (triplingMoves P).length = 2 * P := by
  rw [triplingMoves, triplingPrefix_length]
  omega

/-- Division numerator identity for rounds `j = 3 * t`. -/
theorem triplingDiv_mod3_zero (P t : ℕ) :
    3 * (P : ℤ) - 2 * (3 * t) = triplingAnchor P (2 * t) := by
  simp only [triplingAnchor]
  push_cast
  omega

/-- Division numerator identity for rounds `j = 3 * t + 1`. -/
theorem triplingDiv_mod3_one (P t : ℕ) :
    3 * (P : ℤ) - 2 * (3 * t + 1) = triplingAnchor P (2 * t + 1) + 1 := by
  simp only [triplingAnchor]
  push_cast
  omega

/-- Division numerator identity for rounds `j = 3 * t + 2`. -/
theorem triplingDiv_mod3_two (P t : ℕ) :
    3 * (P : ℤ) - 2 * (3 * t + 2) = triplingAnchor P (2 * t + 1) - 1 := by
  simp only [triplingAnchor]
  push_cast
  omega

/-- Explicit move-by-move verification of the tripling sequence from `P = 10` to `30`. -/
theorem table_p10_example :
    triplingMoves 10 =
      [ (3, 10), (30, 1), (30, 2), (15, 1)
      , (3, 9), (27, 1), (26, 2), (27, 1)
      , (3, 8), (24, 1), (28, 2), (24, 1)
      , (3, 7), (21, 1), (24, 2), (21, 1)
      , (3, 6), (18, 1), (22, 2), (18, 1)
      ] := by
  decide

/-- Available set of integers after `k` rounds (`k ≥ 3`) of the tripling construction from
`{1, ..., P}`. -/
def triplingState (P k : ℕ) : Finset ℤ :=
  Finset.Icc (1 : ℤ) P ∪
    Finset.Icc (3 * (P : ℤ) / 2 - ((k : ℤ) - 1)) (3 * (P : ℤ) / 2 + 1) ∪
    Finset.Icc (3 * (P : ℤ) - 3 * ((k : ℤ) - 1) - 1) (3 * (P : ℤ))

private lemma runMoves_extRound {step : ℕ} (hstep : step % 4 = 0) (s : Finset ℤ)
    {m1 m2 s1 s2 d1 d2 q a1 a2 : ℤ}
    (hm1 : m1 ∈ s) (hm2 : m2 ∈ s)
    (hs1 : s1 ∈ insert (m1 * m2) s) (hs2 : s2 ∈ insert (m1 * m2) s)
    (hd1 : d1 ∈ insert (s1 - s2) (insert (m1 * m2) s))
    (hd2 : d2 ∈ insert (s1 - s2) (insert (m1 * m2) s))
    (hd0 : d2 ≠ 0) (hq : 0 < q) (hd_eq : d1 = d2 * q)
    (ha1 : a1 ∈ insert q (insert (s1 - s2) (insert (m1 * m2) s)))
    (ha2 : a2 ∈ insert q (insert (s1 - s2) (insert (m1 * m2) s))) :
    runMoves 1 step s [(m1, m2), (s1, s2), (d1, d2), (a1, a2)] =
      some (insert (a1 + a2) (insert q (insert (s1 - s2) (insert (m1 * m2) s)))) := by
  obtain ⟨hM, hS, hD, hA⟩ := Op.cycle_extPhase_round hstep
  have hD' : Op.cycle 1 (step + 1 + 1) = .div := by
    rw [Nat.add_assoc]
    exact hD
  have hA' : Op.cycle 1 (step + 1 + 1 + 1) = .add := by
    rw [Nat.add_assoc]
    exact hA
  have r1 : stepMove (Op.cycle 1 step) s (m1, m2) = some (insert (m1 * m2) s) := by
    rw [hM]
    exact stepMove_mul_of_mem hm1 hm2
  have r2 : stepMove (Op.cycle 1 (step + 1)) (insert (m1 * m2) s) (s1, s2) =
      some (insert (s1 - s2) (insert (m1 * m2) s)) := by
    rw [hS]
    exact stepMove_sub_of_mem hs1 hs2
  have r3 : stepMove (Op.cycle 1 (step + 1 + 1))
        (insert (s1 - s2) (insert (m1 * m2) s)) (d1, d2) =
      some (insert q (insert (s1 - s2) (insert (m1 * m2) s))) := by
    rw [hD']
    exact stepMove_div_exact_of_mem hd1 hd2 hd0 hq hd_eq
  have r4 : stepMove (Op.cycle 1 (step + 1 + 1 + 1))
        (insert q (insert (s1 - s2) (insert (m1 * m2) s))) (a1, a2) =
      some (insert (a1 + a2) (insert q (insert (s1 - s2) (insert (m1 * m2) s)))) := by
    rw [hA']
    exact stepMove_add_of_mem ha1 ha2
  rw [runMoves_cons_of_step r1, runMoves_cons_of_step r2, runMoves_cons_of_step r3,
    runMoves_cons_of_step r4, runMoves_nil]

private lemma runMoves_triplingPrefix_three {P : ℕ} (heven : P % 2 = 0) (hP : 10 ≤ P) :
    runMoves 1 0 (Finset.Icc (1 : ℤ) P) (triplingPrefix P 3) = some (triplingState P 3) := by
  let s0 : Finset ℤ := Finset.Icc (1 : ℤ) P
  let H : ℤ := 3 * (P : ℤ) / 2
  have h2H : 3 * (P : ℤ) = 2 * H := by omega
  have hm1_0 : (1 : ℤ) ∈ s0 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hm2_0 : (2 : ℤ) ∈ s0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm3_0 : (3 : ℤ) ∈ s0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmP_0 : (P : ℤ) ∈ s0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hmP1_0 : (P : ℤ) - 1 ∈ s0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmP2_0 : (P : ℤ) - 2 ∈ s0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hround0 :
      runMoves 1 0 s0 (triplingRound P 0) =
        some (insert (H + 1) (insert H (insert (3 * (P : ℤ) - 1)
          (insert (3 * (P : ℤ)) s0)))) := by
    rw [triplingRound_zero]
    exact runMoves_extRound (by omega) s0 hm3_0 hmP_0
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hm1_0)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm2_0))
      (by omega) (by omega) h2H
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm1_0)))
  let s1 := insert (H + 1) (insert H (insert (3 * (P : ℤ) - 1) (insert (3 * (P : ℤ)) s0)))
  have hm1_1 : (1 : ℤ) ∈ s1 := by simp [s1, hm1_0]
  have hm2_1 : (2 : ℤ) ∈ s1 := by simp [s1, hm2_0]
  have hm3_1 : (3 : ℤ) ∈ s1 := by simp [s1, hm3_0]
  have hmP1_1 : (P : ℤ) - 1 ∈ s1 := by simp [s1, hmP1_0]
  have hC1 : (3 : ℤ) * ((P : ℤ) - 1) = triplingAnchor P 1 := by
    simp [triplingAnchor]
  have hround1 :
      runMoves 1 4 s1 (triplingRound P 1) =
        some (insert (triplingAnchor P 1 + 1) (insert (H - 2)
          (insert (triplingAnchor P 1 - 1) (insert (triplingAnchor P 1) s1)))) := by
    rw [triplingRound_one]
    refine runMoves_extRound (by omega) s1 hm3_1 hmP1_1 ?_ ?_ ?_ ?_ (by omega) (by omega) ?_ ?_ ?_
    · rw [hC1]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hm1_1
    · rw [hC1]
      have heq : 3 * (P : ℤ) - 4 = triplingAnchor P 1 - 1 := by
        simp [triplingAnchor]; omega
      rw [heq]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm2_1)
    · omega
    · rw [hC1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm1_1))
  let s2 := insert (triplingAnchor P 1 + 1) (insert (H - 2)
    (insert (triplingAnchor P 1 - 1) (insert (triplingAnchor P 1) s1)))
  have hm1_2 : (1 : ℤ) ∈ s2 := by simp [s2, hm1_1]
  have hm2_2 : (2 : ℤ) ∈ s2 := by simp [s2, hm2_1]
  have hm3_2 : (3 : ℤ) ∈ s2 := by simp [s2, hm3_1]
  have hmP2_2 : (P : ℤ) - 2 ∈ s2 := by simp [s2, hmP2_0, s1]
  have h3P2_in : 3 * (P : ℤ) - 2 ∈ s2 := by
    have heq : 3 * (P : ℤ) - 2 = triplingAnchor P 1 + 1 := by
      simp [triplingAnchor]; omega
    rw [heq]
    exact Finset.mem_insert_self _ _
  have hC2 : (3 : ℤ) * ((P : ℤ) - 2) = triplingAnchor P 2 := by
    simp [triplingAnchor]
  have hround2 :
      runMoves 1 8 s2 (triplingRound P 2) =
        some (insert (triplingAnchor P 2 + 1) (insert (H - 1)
          (insert (triplingAnchor P 2 - 1) (insert (triplingAnchor P 2) s2)))) := by
    rw [triplingRound_two]
    refine runMoves_extRound (by omega) s2 hm3_2 hmP2_2 ?_ ?_ ?_ ?_ (by omega) (by omega) ?_ ?_ ?_
    · rw [hC2]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hm1_2
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h3P2_in)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm2_2)
    · omega
    · rw [hC2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm1_2))
  have hstate :
      insert (triplingAnchor P 2 + 1) (insert (H - 1)
        (insert (triplingAnchor P 2 - 1) (insert (triplingAnchor P 2) s2))) =
      triplingState P 3 := by
    ext x
    simp only [s2, s1, s0, H, triplingState, triplingAnchor,
      Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hpre : triplingPrefix P 3 =
      triplingRound P 0 ++ triplingRound P 1 ++ triplingRound P 2 := by
    simp [triplingPrefix, List.range_succ]
  change runMoves 1 0 s0 (triplingPrefix P 3) = some (triplingState P 3)
  rw [hpre, runMoves_append, runMoves_append, hround0, Option.bind_some, Nat.zero_add,
    List.length_append, triplingRound_length, triplingRound_length, hround1, Option.bind_some,
    show 0 + (4 + 4) = 8 from rfl, hround2, hstate]

/-- Running the first `k` tripling rounds (`3 ≤ k ≤ P / 2`) from `{1, ..., P}` produces
`triplingState P k`. -/
theorem runMoves_triplingPrefix {P k : ℕ} (hmod : P % 4 = 2) (hP : 10 ≤ P)
    (hk3 : 3 ≤ k) (hk : k ≤ P / 2) :
    runMoves 1 0 (Finset.Icc (1 : ℤ) P) (triplingPrefix P k) = some (triplingState P k) := by
  have heven : P % 2 = 0 := by omega
  induction k, hk3 using Nat.le_induction with
  | base => exact runMoves_triplingPrefix_three heven hP
  | succ k hk3 ih =>
    have hk_lt : k < P / 2 := by omega
    have hih := ih (by omega)
    rw [triplingPrefix_succ, runMoves_append, hih, Option.bind_some, Nat.zero_add,
      triplingPrefix_length, triplingRound_of_three_le hk3]
    have h3 : (3 : ℤ) ∈ triplingState P k := by
      simp only [triplingState, Finset.mem_union, Finset.mem_Icc]
      left; left; omega
    have hPk : (P : ℤ) - k ∈ triplingState P k := by
      simp only [triplingState, Finset.mem_union, Finset.mem_Icc]
      left; left; omega
    have h1 : (1 : ℤ) ∈ triplingState P k := by
      simp only [triplingState, Finset.mem_union, Finset.mem_Icc]
      left; left; omega
    have h2 : (2 : ℤ) ∈ triplingState P k := by
      simp only [triplingState, Finset.mem_union, Finset.mem_Icc]
      left; left; omega
    have hdiv_mem : 3 * (P : ℤ) - 2 * k ∈ triplingState P k := by
      simp only [triplingState, Finset.mem_union, Finset.mem_Icc]
      right; omega
    have hC : (3 : ℤ) * ((P : ℤ) - k) = triplingAnchor P k := rfl
    have hround :
        runMoves 1 (4 * k) (triplingState P k)
            [(3, (P : ℤ) - k), (triplingAnchor P k, 1), (3 * (P : ℤ) - 2 * k, 2),
              (triplingAnchor P k, 1)] =
          some (insert (triplingAnchor P k + 1) (insert (3 * (P : ℤ) / 2 - k)
            (insert (triplingAnchor P k - 1)
              (insert (triplingAnchor P k) (triplingState P k))))) := by
      refine runMoves_extRound (by omega) (triplingState P k) h3 hPk ?_ ?_ ?_ ?_
        (by omega) (by omega) (by omega) ?_ ?_
      · rw [hC]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem h1
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hdiv_mem)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2)
      · rw [hC]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1))
    rw [hround]
    congr 1
    ext x
    simp only [triplingState, triplingAnchor, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    push_cast
    omega

/-- After all `P / 2` rounds (`P` even, `2 ≤ P`), `triplingState` equals `{1, ..., 3 * P}`. -/
theorem triplingState_full {P : ℕ} (heven : P % 2 = 0) (hP : 2 ≤ P) :
    triplingState P (P / 2) = Finset.Icc (1 : ℤ) (3 * P) := by
  ext x
  simp only [triplingState, Finset.mem_union, Finset.mem_Icc]
  omega

/-- Running the full tripling sequence from `{1, ..., P}` constructs `{1, ..., 3 * P}`. -/
theorem runMoves_triplingMoves {P : ℕ} (hmod : P % 4 = 2) (hP : 10 ≤ P) :
    runMoves 1 0 (Finset.Icc (1 : ℤ) P) (triplingMoves P) =
      some (Finset.Icc (1 : ℤ) (3 * P)) := by
  rw [triplingMoves, runMoves_triplingPrefix hmod hP (by omega) le_rfl,
    triplingState_full (by omega) (by omega)]

/-- State after dropping the final tripling round (`k = P / 2 - 1`) for `P = 4 * q + 2` with
`2 ≤ q`. -/
theorem triplingState_drop_one {P q : ℕ} (hP : P = 4 * q + 2) (hq : 2 ≤ q) :
    triplingState P (P / 2 - 1) =
      Finset.Icc (1 : ℤ) (3 * P) \
        {(P : ℤ) + 1, 6 * (q : ℤ) + 5, 6 * (q : ℤ) + 6, 6 * (q : ℤ) + 7} := by
  have hdiv : P / 2 - 1 = 2 * q := by omega
  rw [hdiv]
  ext x
  simp only [triplingState, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  push_cast
  omega

/-- State after dropping the final two tripling rounds (`k = P / 2 - 2`) for `P = 4 * q + 2` with
`2 ≤ q`. -/
theorem triplingState_drop_two {P q : ℕ} (hP : P = 4 * q + 2) (hq : 2 ≤ q) :
    triplingState P (P / 2 - 2) =
      Finset.Icc (1 : ℤ) (3 * P) \
        {(P : ℤ) + 1, (P : ℤ) + 2, 6 * (q : ℤ) + 5, 6 * (q : ℤ) + 6,
          6 * (q : ℤ) + 7, 6 * (q : ℤ) + 8, 6 * (q : ℤ) + 9, 6 * (q : ℤ) + 10} := by
  have hdiv : P / 2 - 2 = 2 * q - 1 := by omega
  rw [hdiv]
  ext x
  simp only [triplingState, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  have hsub : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by omega
  rw [hsub]
  omega

/-- Running the tripling prefix with the final round dropped (`P / 2 - 1` rounds) from
`{1, ..., P}`. -/
theorem triplingPrefix_drop_one {P q : ℕ} (hP : P = 4 * q + 2) (hq : 2 ≤ q) :
    runMoves 1 0 (Finset.Icc (1 : ℤ) P) (triplingPrefix P (P / 2 - 1)) =
      some (Finset.Icc (1 : ℤ) (3 * P) \
        {(P : ℤ) + 1, 6 * (q : ℤ) + 5, 6 * (q : ℤ) + 6, 6 * (q : ℤ) + 7}) := by
  have hmod : P % 4 = 2 := by omega
  have h10 : 10 ≤ P := by omega
  rw [runMoves_triplingPrefix hmod h10 (by omega) (by omega), triplingState_drop_one hP hq]

/-- Running the tripling prefix with the final two rounds dropped (`P / 2 - 2` rounds) from
`{1, ..., P}`. -/
theorem triplingPrefix_drop_two {P q : ℕ} (hP : P = 4 * q + 2) (hq : 2 ≤ q) :
    runMoves 1 0 (Finset.Icc (1 : ℤ) P) (triplingPrefix P (P / 2 - 2)) =
      some (Finset.Icc (1 : ℤ) (3 * P) \
        {(P : ℤ) + 1, (P : ℤ) + 2, 6 * (q : ℤ) + 5, 6 * (q : ℤ) + 6,
          6 * (q : ℤ) + 7, 6 * (q : ℤ) + 8, 6 * (q : ℤ) + 9, 6 * (q : ℤ) + 10}) := by
  have hmod : P % 4 = 2 := by omega
  have h10 : 10 ≤ P := by omega
  rw [runMoves_triplingPrefix hmod h10 (by omega) (by omega), triplingState_drop_two hP hq]

/-- Extending an explicit perfect sequence `base` for `P` from any starting integer `s` by
`triplingMoves P` produces a perfect sequence from `s` for `3 * P`. -/
theorem tripling_append_from {s : ℤ} {P : ℕ} (hmod : P % 4 = 2) (hP : 10 ≤ P)
    {base : List (ℤ × ℤ)} (hbase : IsPerfect s P base) :
    IsPerfect s (3 * P) (base ++ triplingMoves P) := by
  rw [isPerfect_eq, isPerfectCycle_iff_eq_Icc] at hbase ⊢
  rcases hbase with ⟨hs1, hsP, hlen, hrun⟩
  refine ⟨hs1, by omega, ?_, ?_⟩
  · rw [List.length_append, hlen, triplingMoves_length (by omega)]
    omega
  · rw [runMoves_append, hrun, Option.bind_some, Nat.zero_add, hlen]
    rw [← Nat.zero_add (P - 1), ← runMoves_shift_add]
    rw [runMoves_shift_mod4 (show (0 + (P - 1)) % 4 = 1 % 4 by omega)]
    exact runMoves_triplingMoves hmod hP

/-- If `P ≡ 2 [MOD 4]` with `10 ≤ P` has a perfect sequence from `s`, then so does `3 * P`. -/
theorem tripling_from {s : ℤ} {P : ℕ} (hmod : P % 4 = 2) (hP : 10 ≤ P)
    (hex : ∃ moves, IsPerfect s P moves) :
    ∃ moves, IsPerfect s (3 * P) moves :=
  let ⟨base, hbase⟩ := hex
  ⟨base ++ triplingMoves P, tripling_append_from hmod hP hbase⟩

/-- Extending an explicit perfect sequence `base` for `P` from `2` by `triplingMoves P` produces
a perfect sequence for `3 * P`. -/
theorem tripling_append {P : ℕ} (hmod : P % 4 = 2) (hP : 10 ≤ P)
    {base : List (ℤ × ℤ)} (hbase : IsPerfect 2 P base) :
    IsPerfect 2 (3 * P) (base ++ triplingMoves P) :=
  tripling_append_from hmod hP hbase

/-- If `P ≡ 2 [MOD 4]` with `10 ≤ P` has a perfect sequence from `2`, then so does `3 * P`. -/
theorem tripling {P : ℕ} (hmod : P % 4 = 2) (hP : 10 ≤ P)
    (hex : ∃ moves, IsPerfect 2 P moves) :
    ∃ moves, IsPerfect 2 (3 * P) moves :=
  tripling_from hmod hP hex

end Papers.arxiv_2610_10095

end
