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

public import Papers.arxiv_2610_10095.MoveBudgets

/-!
# Failure of One-at-a-Time Induction, Timing Condition, and Expansion Factor Bound

Formalizes Sections 4, 5, and 6.1 of `amsd_v2_revised.tex`
(`arXiv:2610.10095v2`) under standard Lean axioms:
- Section 4: division cannot leave a completed interval `{1, ..., P}`,
  preventing any perfect sequence for `N > P` with `P ≡ 0 (mod 4)` from passing through
  `{1, ..., P}` after `P - 1` moves.
- Section 5: when `P ≡ 2 (mod 4)`, a perfect sequence for `P` ends on
  addition, and the extension starts on multiplication in the shifted cycle `(×, -, ÷, +)`.
- Section 6.1: counting non-division moves against the upper block forces
  any block-extension factor `k ≥ 2` for `P ≥ 10`, `P ≡ 2 (mod 4)` to satisfy `k ≥ 3`, causes
  doubling (`k = 2`) to fall short by `q` moves for `P = 4q + 2` (`q ≥ 1`), and shows exact
  budget balance at `k = 3` while preserving `3P ≡ 2 (mod 4)`.

## Main declarations

- `Papers.arxiv_2610_10095.div_closed_on_Icc`: division of two numbers in `{1, ..., P}` stays
  in `{1, ..., P}`.
- `Papers.arxiv_2610_10095.div_step_no_new_from_Icc`: a division step from `{1, ..., P}`
  leaves `{1, ..., P}` unchanged.
- `Papers.arxiv_2610_10095.one_at_a_time_fails`, `one_at_a_time_fails_take`: no perfect
  sequence for `N > P` with `1 ≤ P` and `P % 4 = 0` completes `{1, ..., P}` at move `P - 1`.
- `Papers.arxiv_2610_10095.timing_condition`: characterization of the `(P - 1)`-th and `P`-th
  AMSD operations and shifted `runMoves` equivalence for `P % 4 = 2`.
- `Papers.arxiv_2610_10095.factor_ge_three`: any valid `(k - 1) * P`-move extension from
  `{1, ..., P}` to `{1, ..., k * P}` with `10 ≤ P`, `P % 4 = 2`, and `2 ≤ k` requires `3 ≤ k`.
- `Papers.arxiv_2610_10095.doubling_shortfall`: exact shortfall and impossibility of doubling
  (`k = 2`) for `P = 4 * q + 2` with `1 ≤ q`.
- `Papers.arxiv_2610_10095.tripling_budget_exact`: exact non-division budget equality and
  residue preservation at `k = 3` for `P = 4 * q + 2`.

## Source correspondence

-  (Section 4): `div_closed_on_Icc`, `div_step_no_new_from_Icc`,
  `one_at_a_time_fails`, `one_at_a_time_fails_take`.
-  (Section 5): `timing_condition`.
-  (Section 6.1): `factor_ge_three`, `doubling_shortfall`,
  `tripling_budget_exact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10095

/-- Any valid division of two integers in `{1, ..., P}` produces an integer in `{1, ..., P}`. -/
theorem div_closed_on_Icc {P a b c : ℤ}
    (ha : a ∈ Finset.Icc (1 : ℤ) P) (hb : b ∈ Finset.Icc (1 : ℤ) P)
    (hc : Op.apply? .div a b = some c) :
    c ∈ Finset.Icc (1 : ℤ) P := by
  have ha_bounds := Finset.mem_Icc.mp ha
  have hb_bounds := Finset.mem_Icc.mp hb
  have hc_pos : 0 < c := Op.apply?_div_pos hc
  refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
  rcases Op.apply?_div_le_self_or_half hc hb_bounds.1 with ⟨_, rfl⟩ | ⟨_, h2c⟩
  · exact ha_bounds.2
  · omega

/-- A division step starting from `{1, ..., P}` cannot add a new element. -/
theorem div_step_no_new_from_Icc {P : ℤ} {m : ℤ × ℤ} {s' : Finset ℤ}
    (hstep : stepMove .div (Finset.Icc (1 : ℤ) P) m = some s') :
    s' = Finset.Icc (1 : ℤ) P := by
  obtain ⟨hm1, hm2, c, hc, rfl⟩ := stepMove_eq_some_iff.mp hstep
  exact Finset.insert_eq_of_mem (div_closed_on_Icc hm1 hm2 hc)

/-- If `1 ≤ P`, `P < N`, and `P % 4 = 0`, then no perfect AMSD sequence for `N` starting from `s`
can complete `{1, ..., P}` after its first `P - 1` moves. -/
theorem one_at_a_time_fails {P N : ℕ} (hP1 : 1 ≤ P) (hPN : P < N) (hP4 : P % 4 = 0)
    {s : ℤ} {moves ms₁ ms₂ : List (ℤ × ℤ)}
    (hperf : IsPerfectCycle 0 s N moves)
    (hsplit : moves = ms₁ ++ ms₂)
    (hlen1 : ms₁.length = P - 1) :
    runMoves 0 0 {s} ms₁ ≠ some (Finset.Icc (1 : ℤ) P) := by
  intro hmid
  obtain ⟨_, _, hlen, hrun⟩ := isPerfectCycle_iff_eq_Icc.mp hperf
  rw [hsplit] at hlen hrun
  have hms2_pos : 0 < ms₂.length := by
    rw [List.length_append, hlen1] at hlen
    omega
  rcases ms₂ with _ | ⟨m, ms₂'⟩
  · simp at hms2_pos
  · obtain ⟨mid, hrun1, hrun2⟩ := runMoves_append_eq_some.mp hrun
    rw [hmid] at hrun1
    cases hrun1
    rw [Nat.zero_add, hlen1] at hrun2
    obtain ⟨s', hstep, htail⟩ := runMoves_cons_eq_some.mp hrun2
    have hop : Op.cycle 0 (P - 1) = .div := Op.cycle_eq_div_of_mod (by omega)
    rw [hop] at hstep
    have hs'_eq : s' = Finset.Icc (1 : ℤ) P := div_step_no_new_from_Icc hstep
    rw [hs'_eq] at htail
    have hcard := runMoves_card_le htail
    rw [Int.card_Icc, Int.card_Icc] at hcard
    simp only [List.length_append, List.length_cons, hlen1] at hlen
    omega

/-- Corollary of `one_at_a_time_fails` phrased directly with `moves.take (P - 1)`. -/
theorem one_at_a_time_fails_take {P N : ℕ} (hP1 : 1 ≤ P) (hPN : P < N) (hP4 : P % 4 = 0)
    {s : ℤ} {moves : List (ℤ × ℤ)} (hperf : IsPerfectCycle 0 s N moves) :
    runMoves 0 0 {s} (moves.take (P - 1)) ≠ some (Finset.Icc (1 : ℤ) P) := by
  obtain ⟨_, _, hlen, _⟩ := isPerfectCycle_iff_eq_Icc.mp hperf
  have htake_len : (moves.take (P - 1)).length = P - 1 := by
    rw [List.length_take, hlen]
    omega
  exact one_at_a_time_fails hP1 hPN hP4 hperf (List.take_append_drop (P - 1) moves).symm htake_len

/-- Timing condition: when `P % 4 = 2`, move `P - 1` (0-indexed `P - 2`) is `.add`, move `P`
(0-indexed `P - 1`) is `.mul`, and running moves from `(0, P - 1)` coincides with the shifted
extension phase `(1, 0)`. -/
theorem timing_condition {P : ℕ} (hP : P % 4 = 2) :
    (P - 1) % 4 = 1 ∧
      Op.amsd (P - 2) = .add ∧
      Op.amsd (P - 1) = .mul ∧
      ∀ (s : Finset ℤ) (ms : List (ℤ × ℤ)),
        runMoves 0 (P - 1) s ms = runMoves 1 0 s ms := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hadd := (Op.amsd_one_based (m := P - 1) (by omega)).1 (by omega)
    rwa [Nat.sub_sub] at hadd
  · exact (Op.amsd_one_based (m := P) (by omega)).2.1 hP
  · intro s ms
    calc
      runMoves 0 (P - 1) s ms = runMoves 0 (0 + (P - 1)) s ms := by rw [Nat.zero_add]
      _ = runMoves (0 + (P - 1)) 0 s ms := (runMoves_shift_add 0 (P - 1) 0 s ms).symm
      _ = runMoves 1 0 s ms := runMoves_shift_mod4 (by omega) 0 s ms

private theorem ext_upper_block_le_nonDivCount {P k : ℕ} (hP : P % 4 = 2) (hk : 2 ≤ k)
    {ms : List (ℤ × ℤ)} (hlen : ms.length = (k - 1) * P)
    (hreach : ReachesFrom 0 (P - 1) (Finset.Icc 1 (P : ℤ)) ms (Finset.Icc 1 ((k * P : ℕ) : ℤ))) :
    k * P / 2 ≤ nonDivCount 1 0 ((k - 1) * P) := by
  obtain ⟨final, hrun, hcov⟩ := reachesFrom_iff.mp hreach
  have hrun1 : runMoves 1 0 (Finset.Icc 1 (P : ℤ)) ms = some final := by
    rw [← (timing_condition hP).2.2.2]
    exact hrun
  have hk_split : P + (k - 1) * P = k * P := by
    calc
      P + (k - 1) * P = 1 * P + (k - 1) * P := by rw [one_mul]
      _ = (1 + (k - 1)) * P := (Nat.add_mul 1 (k - 1) P).symm
      _ = k * P := by rw [show 1 + (k - 1) = k by omega]
  have hcard_eq : (Finset.Icc 1 (P : ℤ)).card + ms.length =
      (Finset.Icc 1 ((k * P : ℕ) : ℤ)).card := by
    rw [Int.card_Icc, Int.card_Icc, hlen]
    omega
  have hfinal : final = Finset.Icc 1 ((k * P : ℕ) : ℤ) :=
    runMoves_tight_eq hcard_eq hrun1 hcov
  have hP2 : P = 2 * (P / 2) := by omega
  have hH_mul : 2 * (k * (P / 2)) = k * P := by
    rw [Nat.mul_left_comm, ← hP2]
  have hH : 2 * (k * P / 2) = k * P := by
    rw [← hH_mul, Nat.mul_div_cancel_left _ (by omega)]
  let U : Finset ℤ := Finset.Icc (((k * P / 2 : ℕ) : ℤ) + 1) ((k * P : ℕ) : ℤ)
  have hpos : ∀ x ∈ final, 1 ≤ x := by
    intro x hx
    rw [hfinal] at hx
    exact (Finset.mem_Icc.mp hx).1
  have hle : ∀ x ∈ final, x ≤ ((k * P : ℕ) : ℤ) := by
    intro x hx
    rw [hfinal] at hx
    exact (Finset.mem_Icc.mp hx).2
  have hH_int : 2 * ((k * P / 2 : ℕ) : ℤ) = ((k * P : ℕ) : ℤ) := by exact_mod_cast hH
  have hU : ∀ x ∈ U, ((k * P : ℕ) : ℤ) < 2 * x := by
    intro x hx
    have hx' := (Finset.mem_Icc.mp hx).1
    omega
  have hbound := upper_block_card_le_nonDivCount hrun1 hpos hle hU
  have hP_le_H : P ≤ k * P / 2 := by
    have h2P : 2 * P ≤ 2 * (k * P / 2) := by
      rw [hH]
      exact Nat.mul_le_mul_right P hk
    omega
  have hsU : Finset.Icc 1 (P : ℤ) ∩ U = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxs, hxU⟩
    have hxs2 := (Finset.mem_Icc.mp hxs).2
    have hxU1 := (Finset.mem_Icc.mp hxU).1
    omega
  have hU_sub : U ⊆ final := by
    intro x hx
    rw [hfinal]
    have hx_bounds := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, hx_bounds.2⟩
  have hU_card : U.card = k * P / 2 := by
    dsimp [U]
    rw [Int.card_Icc]
    omega
  rw [Finset.inter_eq_right.mpr hU_sub, hsU, Finset.card_empty, Nat.zero_add,
    hU_card, hlen] at hbound
  exact hbound

/-- Any valid `(k - 1) * P`-move extension from `{1, ..., P}` to `{1, ..., k * P}` with
`10 ≤ P`, `P % 4 = 2`, and `2 ≤ k` must have factor `3 ≤ k`. -/
theorem factor_ge_three {P k : ℕ} (hP10 : 10 ≤ P) (hP4 : P % 4 = 2) (hk2 : 2 ≤ k)
    {ms : List (ℤ × ℤ)} (hlen : ms.length = (k - 1) * P)
    (hreach : ReachesFrom 0 (P - 1) (Finset.Icc 1 (P : ℤ)) ms (Finset.Icc 1 ((k * P : ℕ) : ℤ))) :
    3 ≤ k := by
  have hbound := ext_upper_block_le_nonDivCount hP4 hk2 hlen hreach
  rw [nonDivCount_extPhase] at hbound
  by_contra hk3
  have hk_eq : k = 2 := by omega
  subst hk_eq
  omega

/-- Concrete shortfall for doubling (`k = 2`): for `P = 4 * q + 2` with `1 ≤ q`, the `P`-move
extension provides `3 * q + 2` non-division moves while `(P, 2 * P]` has `4 * q + 2` elements,
so no `P`-move extension can reach `{1, ..., 2 * P}`. -/
theorem doubling_shortfall {P q : ℕ} (hq : 1 ≤ q) (hP : P = 4 * q + 2) :
    nonDivCount 1 0 P = 3 * q + 2 ∧
      (Finset.Icc ((P : ℤ) + 1) (2 * P)).card = 4 * q + 2 ∧
      ¬ ∃ ms : List (ℤ × ℤ), ms.length = P ∧
        ReachesFrom 0 (P - 1) (Finset.Icc 1 (P : ℤ)) ms (Finset.Icc 1 ((2 * P : ℕ) : ℤ)) := by
  have hnd : nonDivCount 1 0 P = 3 * q + 2 := by
    rw [nonDivCount_extPhase, hP]
    omega
  have hcard : (Finset.Icc ((P : ℤ) + 1) (2 * P)).card = 4 * q + 2 := by
    rw [Int.card_Icc]
    omega
  refine ⟨hnd, hcard, ?_⟩
  rintro ⟨ms, hlen, hreach⟩
  have hP4 : P % 4 = 2 := by omega
  have hlen2 : ms.length = (2 - 1) * P := by omega
  have hbound := ext_upper_block_le_nonDivCount hP4 (k := 2) (by omega) hlen2 hreach
  rw [show (2 - 1) * P = P by omega, hnd] at hbound
  omega

/-- Exact budget balance at `k = 3`: for `P = 4 * q + 2`, the `2 * P` extension moves give
`3 * (2 * q + 1)` non-division moves, matching `|{H + 1, ..., 3 * P}|` where `H = 3 * (2 * q + 1)`,
and `(3 * P) % 4 = 2`. -/
theorem tripling_budget_exact {P q : ℕ} (hP : P = 4 * q + 2) :
    nonDivCount 1 0 (2 * P) = 3 * (2 * q + 1) ∧
      (Finset.Icc ((3 * (2 * q + 1) : ℕ) + 1 : ℤ) (3 * P)).card = 3 * (2 * q + 1) ∧
      (3 * P) % 4 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nonDivCount_extPhase, hP]
    omega
  · rw [Int.card_Icc]
    omega
  · omega

end Papers.arxiv_2610_10095

end
