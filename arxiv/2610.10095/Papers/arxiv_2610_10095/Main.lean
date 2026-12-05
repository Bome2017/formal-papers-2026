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

public import Papers.arxiv_2610_10095.SmallCases
public import Papers.arxiv_2610_10095.Patches

/-!
# Downward `q`-Reduction, Modulo-12 Assembly, and Main Theorem for AMSD Sequences

Completes the constructive proof from `amsd_v2_revised.tex`
(`arXiv:2610.10095v2`, Sections 1, 7.1, 7.3, 8, 8.1, 8.2, 9, and 11) under standard Lean axioms:
every integer interval `{1, ..., N}` with `9 ≤ N` can be constructed starting from `2` under the
fixed repeating AMSD cycle (`+`, `×`, `-`, `÷`) in `N - 1` moves, no fewer moves can reach
`{1, ..., N}`, and the bound `9 ≤ N` is sharp.

## Main declarations

- `Papers.arxiv_2610_10095.q_reduction_step`, `modFourTwoSeq`, `isPerfect_modFourTwoSeq`,
  `isPerfect_modFourTwoSeq_of_mod`, `every_mod_four_two`: downward `q`-reduction to base cases
  `P ∈ {10, 14, 18, 22, 26}` and constructive sequences for all `P ≡ 2 [MOD 4]` with `10 ≤ P`.
- `Papers.arxiv_2610_10095.mod12Offset`, `table_offset_values`, `mod12_decomposition`,
  `smallestN_for_mod12`, `table_smallestN`, `mod12_base_mono`, `mod12_base_strictMono`:
  modulo-12 residue offsets and base-interval bounds for `34 ≤ N`.
- `Papers.arxiv_2610_10095.largeSeq`, `isPerfect_largeSeq`, `large_perfect`: constructive
  sequences and existence for all `34 ≤ N`.
- `Papers.arxiv_2610_10095.applyExtensionStep`, `qReductionBase`, `qReductionSteps`,
  `foldl_qReductionSteps`, `foldl_largeSeq`, `chain_100000`, `isPerfect_100000`: recorded
  bottom-up step assembly and explicit verification of the `N = 100000` reduction chain.
- `Papers.arxiv_2610_10095.seq30`, `isPerfect_thirty`, `seq32`, `isPerfect_thirtyTwo`,
  `perfectSeq`, `isPerfect_perfectSeq`, `perfectSeq_length`: complete constructive generator for
  all `9 ≤ N`.
- `Papers.arxiv_2610_10095.lower_bound_reachesFrom`, `lower_bound_amsd_mem`, `main_theorem`,
  `exists_isPerfect_iff`, `exists_optimal_reachesFrom_iff`: main optimality theorem and sharp
  `9 ≤ N` characterizations.

## Source correspondence

-  (Section 1) &  (Section 3): `lower_bound_reachesFrom`,
  `lower_bound_amsd_mem`, `main_theorem`.
-  (Section 7.1) &  (Section 7.3): `q_reduction_step`,
  `modFourTwoSeq`, `isPerfect_modFourTwoSeq`, `isPerfect_modFourTwoSeq_of_mod`,
  `every_mod_four_two`.
- , , , ,
   (Section 8 & Section 8.1): `mod12Offset`, `table_offset_values`,
  `mod12_decomposition`, `smallestN_for_mod12`, `table_smallestN`, `mod12_base_mono`,
  `mod12_base_strictMono`, `largeSeq`, `isPerfect_largeSeq`, `large_perfect`.
-  (Section 8.2): `chain_100000`, `isPerfect_100000`.
-  (Section 9): `seq30`, `isPerfect_thirty`, `seq32`, `isPerfect_thirtyTwo`,
  `exists_isPerfect_iff`, `exists_optimal_reachesFrom_iff`.
-  (Section 11): `applyExtensionStep`, `qReductionBase`,
  `qReductionSteps`, `foldl_qReductionSteps`, `foldl_largeSeq`, `perfectSeq`,
  `isPerfect_perfectSeq`, `perfectSeq_length`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10095

/-! ### Downward `q`-Reduction and `P ≡ 2 (mod 4)` Sequences -/

/-- Downward reduction step for parameters `7 ≤ q`: writing `q = 3 * r + a` with
`a ∈ {1, 2, 3}` produces a strictly smaller parameter `2 ≤ r < q` such that `4 * q + 2` extends
`4 * r + 2` by tripling plus offset `0`, `4`, or `8`. -/
theorem q_reduction_step {q : ℕ} (hq : 7 ≤ q) :
    ∃ r a : ℕ, (a = 1 ∨ a = 2 ∨ a = 3) ∧ q = 3 * r + a ∧ 2 ≤ r ∧ r < q ∧
      4 * q + 2 = 3 * (4 * r + 2) + 4 * (a - 1) := by
  refine ⟨(q - 1) / 3, (q - 1) % 3 + 1, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Constructive move sequence building `{1, ..., 4 * q + 2}` from `2` for `2 ≤ q` by downward
recursion on `q` to the five base cases `2 ≤ q ≤ 6` (`P ∈ {10, 14, 18, 22, 26}`). -/
def modFourTwoSeq (q : ℕ) : List (ℤ × ℤ) :=
  if hq : q ≤ 6 then
    baseSeq (4 * q + 2)
  else
    let r := (q - 1) / 3
    let a := (q - 1) % 3 + 1
    if a = 1 then
      modFourTwoSeq r ++ triplingMoves (4 * r + 2)
    else if a = 2 then
      modFourTwoSeq r ++ triplingPrefix (4 * r + 2) ((4 * r + 2) / 2 - 1) ++ patchMoves 4 r
    else
      modFourTwoSeq r ++ triplingPrefix (4 * r + 2) ((4 * r + 2) / 2 - 1) ++ patchMoves 8 r
termination_by q
decreasing_by
  all_goals omega

/-- On base parameters `q ≤ 6`, `modFourTwoSeq q` returns `baseSeq (4 * q + 2)`. -/
theorem modFourTwoSeq_of_le_six {q : ℕ} (hq : q ≤ 6) :
    modFourTwoSeq q = baseSeq (4 * q + 2) := by
  rw [modFourTwoSeq]
  simp [hq]

/-- Recursive branch of `modFourTwoSeq` when `7 ≤ q` and `(q - 1) % 3 = 0` (`a = 1`). -/
theorem modFourTwoSeq_of_seven_le_mod_zero {q : ℕ} (hq : 7 ≤ q) (hm : (q - 1) % 3 = 0) :
    modFourTwoSeq q =
      modFourTwoSeq ((q - 1) / 3) ++ triplingMoves (4 * ((q - 1) / 3) + 2) := by
  have hnot : ¬ q ≤ 6 := by omega
  rw [modFourTwoSeq]
  simp [hnot, hm]

/-- Recursive branch of `modFourTwoSeq` when `7 ≤ q` and `(q - 1) % 3 = 1` (`a = 2`). -/
theorem modFourTwoSeq_of_seven_le_mod_one {q : ℕ} (hq : 7 ≤ q) (hm : (q - 1) % 3 = 1) :
    modFourTwoSeq q =
      modFourTwoSeq ((q - 1) / 3) ++
        triplingPrefix (4 * ((q - 1) / 3) + 2) ((4 * ((q - 1) / 3) + 2) / 2 - 1) ++
        patchMoves 4 ((q - 1) / 3 : ℕ) := by
  have hnot : ¬ q ≤ 6 := by omega
  rw [modFourTwoSeq]
  simp [hnot, hm]

/-- Recursive branch of `modFourTwoSeq` when `7 ≤ q` and `(q - 1) % 3 = 2` (`a = 3`). -/
theorem modFourTwoSeq_of_seven_le_mod_two {q : ℕ} (hq : 7 ≤ q) (hm : (q - 1) % 3 = 2) :
    modFourTwoSeq q =
      modFourTwoSeq ((q - 1) / 3) ++
        triplingPrefix (4 * ((q - 1) / 3) + 2) ((4 * ((q - 1) / 3) + 2) / 2 - 1) ++
        patchMoves 8 ((q - 1) / 3 : ℕ) := by
  have hnot : ¬ q ≤ 6 := by omega
  rw [modFourTwoSeq]
  simp [hnot, hm]

/-- For every `2 ≤ q`, `modFourTwoSeq q` is a perfect AMSD sequence from `2` for `4 * q + 2`. -/
theorem isPerfect_modFourTwoSeq {q : ℕ} (hq : 2 ≤ q) :
    IsPerfect 2 (4 * q + 2) (modFourTwoSeq q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq6 : q ≤ 6
    · rw [modFourTwoSeq_of_le_six hq6]
      have hmem : 4 * q + 2 ∈ ([10, 14, 18, 22, 26] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      exact isPerfect_baseSeq hmem
    · have hq7 : 7 ≤ q := by omega
      let r := (q - 1) / 3
      have hr_lt : r < q := by omega
      have hr_ge : 2 ≤ r := by omega
      have hrec : IsPerfect 2 (4 * r + 2) (modFourTwoSeq r) := ih r hr_lt hr_ge
      have hrem : (q - 1) % 3 = 0 ∨ (q - 1) % 3 = 1 ∨ (q - 1) % 3 = 2 := by omega
      rcases hrem with hm0 | hm1 | hm2
      · rw [modFourTwoSeq_of_seven_le_mod_zero hq7 hm0]
        have heq : 4 * q + 2 = 3 * (4 * r + 2) := by omega
        rw [heq]
        exact tripling_append (by omega) (by omega) hrec
      · rw [modFourTwoSeq_of_seven_le_mod_one hq7 hm1]
        have heq : 4 * q + 2 = 3 * (4 * r + 2) + 4 := by omega
        rw [heq]
        have hp := patch_append (q := r) (c := 4) (by decide) hr_ge hrec
        rwa [patchDeletedRounds_four] at hp
      · rw [modFourTwoSeq_of_seven_le_mod_two hq7 hm2]
        have heq : 4 * q + 2 = 3 * (4 * r + 2) + 8 := by omega
        rw [heq]
        have hp := patch_append (q := r) (c := 8) (by decide) hr_ge hrec
        rwa [patchDeletedRounds_eight] at hp

/-- Move count of `modFourTwoSeq q` is `4 * q + 1` for every `2 ≤ q`. -/
theorem modFourTwoSeq_length {q : ℕ} (hq : 2 ≤ q) :
    (modFourTwoSeq q).length = 4 * q + 1 := by
  have hperf := isPerfect_modFourTwoSeq hq
  rw [isPerfect_eq, isPerfectCycle_iff] at hperf
  exact hperf.2.2.1

/-- Constructive perfect AMSD sequence from `2` for any `10 ≤ P` satisfying `P % 4 = 2`. -/
theorem isPerfect_modFourTwoSeq_of_mod {P : ℕ} (hP : 10 ≤ P) (hmod : P % 4 = 2) :
    IsPerfect 2 P (modFourTwoSeq ((P - 2) / 4)) := by
  have hq : 2 ≤ (P - 2) / 4 := by omega
  have heq : 4 * ((P - 2) / 4) + 2 = P := by omega
  have hperf := isPerfect_modFourTwoSeq hq
  rwa [heq] at hperf

/-- Every integer `10 ≤ P` with `P ≡ 2 (mod 4)` admits a perfect AMSD sequence from `2`. -/
theorem every_mod_four_two {P : ℕ} (hP : 10 ≤ P) (hmod : P % 4 = 2) :
    ∃ moves, IsPerfect 2 P moves :=
  ⟨modFourTwoSeq ((P - 2) / 4), isPerfect_modFourTwoSeq_of_mod hP hmod⟩

/-! ### Modulo-12 Residue Offsets, Base-Interval Sizes, and `34 ≤ N` Assembly -/

/-- Residue offset `c` assigned to each remainder `r = N % 12` so that `N - c ≡ 6 (mod 12)` and
`c` is either `0` or one of the eleven verified patch offsets (`0` outside `0..11`). -/
def mod12Offset (r : ℕ) : ℕ :=
  match r with
  | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | 5 => 11
  | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 15 | 10 => 4 | 11 => 5
  | _ => 0

theorem mod12Offset_def (r : ℕ) :
    mod12Offset r =
      match r with
      | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | 5 => 11
      | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 15 | 10 => 4 | 11 => 5
      | _ => 0 := rfl

/-- Tabulated offset values `mod12Offset r` across all twelve residue classes `0 ≤ r < 12`. -/
theorem table_offset_values :
    (List.range 12).map mod12Offset = [6, 7, 8, 9, 10, 11, 0, 1, 2, 15, 4, 5] := by
  decide

/-- Decomposition `N = 3 * P + c` for every `34 ≤ N`: setting `c = mod12Offset (N % 12)` and
`P = (N - c) / 3` gives `P % 4 = 2`, `10 ≤ P` (with `14 ≤ P` when `c = 1`), and `c = 0` or `c` in
the eleven valid patch offsets. -/
theorem mod12_decomposition {N : ℕ} (hN : 34 ≤ N) :
    let c := mod12Offset (N % 12)
    let P := (N - c) / 3
    N = 3 * P + c ∧ P % 4 = 2 ∧ 10 ≤ P ∧ (c = 1 → 14 ≤ P) ∧
      (c = 0 ∨ c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ)) := by
  dsimp only
  have hrem :
      N % 12 = 0 ∨ N % 12 = 1 ∨ N % 12 = 2 ∨ N % 12 = 3 ∨ N % 12 = 4 ∨ N % 12 = 5 ∨
      N % 12 = 6 ∨ N % 12 = 7 ∨ N % 12 = 8 ∨ N % 12 = 9 ∨ N % 12 = 10 ∨ N % 12 = 11 := by
    omega
  rcases hrem with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> simp only [mod12Offset] <;>
    refine ⟨by omega, by omega, by omega, by omega, by decide⟩

/-- Smallest integer `N ≥ 34` satisfying `N % 12 = r` (for `0 ≤ r < 12`). -/
def smallestN_for_mod12 (r : ℕ) : ℕ := 34 + (r + 2) % 12

theorem smallestN_for_mod12_def (r : ℕ) :
    smallestN_for_mod12 r = 34 + (r + 2) % 12 := rfl

/-- Every representative `smallestN_for_mod12 r` is at least `34` and has residue `r` modulo `12`
when `r < 12`. -/
theorem smallestN_for_mod12_ge_and_mod {r : ℕ} (hr : r < 12) :
    34 ≤ smallestN_for_mod12 r ∧ smallestN_for_mod12 r % 12 = r := by
  rw [smallestN_for_mod12_def]
  omega

/-- Minimality of `smallestN_for_mod12 r` among all integers `34 ≤ N` in residue class `r`
modulo `12`. -/
theorem smallestN_for_mod12_le {N r : ℕ} (hN : 34 ≤ N) (hmod : N % 12 = r) :
    smallestN_for_mod12 r ≤ N := by
  rw [smallestN_for_mod12_def]
  omega

/-- Tabulated `(smallestN_for_mod12 r, P)` pairs across all twelve residues `0 ≤ r < 12`. -/
theorem table_smallestN :
    (List.range 12).map
      (fun r => (smallestN_for_mod12 r, (smallestN_for_mod12 r - mod12Offset r) / 3)) =
      [ (36, 10), (37, 10), (38, 10), (39, 10), (40, 10), (41, 10),
        (42, 14), (43, 14), (44, 14), (45, 10), (34, 10), (35, 10) ] := by
  decide

/-- Weak monotonicity of the base parameter `P = (N - mod12Offset (N % 12)) / 3` within any fixed
modulo-12 residue class. -/
theorem mod12_base_mono {M N : ℕ} (hle : M ≤ N) (hmod : M % 12 = N % 12) :
    (M - mod12Offset (M % 12)) / 3 ≤ (N - mod12Offset (N % 12)) / 3 := by
  rw [hmod]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right hle _)

/-- Strict monotonicity of the base parameter `P = (N - mod12Offset (N % 12)) / 3` for larger `N`
in the same modulo-12 residue class (`34 ≤ M < N`). -/
theorem mod12_base_strictMono {M N : ℕ} (hM : 34 ≤ M) (hlt : M < N) (hmod : M % 12 = N % 12) :
    (M - mod12Offset (M % 12)) / 3 < (N - mod12Offset (N % 12)) / 3 := by
  have hdecompM := (mod12_decomposition hM).1
  have hdecompN := (mod12_decomposition (show 34 ≤ N by omega)).1
  rw [hmod] at hdecompM ⊢
  omega

/-- Constructive AMSD move sequence from `2` for `34 ≤ N`, combining `modFourTwoSeq` with either
full tripling (`c = 0`) or kept tripling rounds plus `patchMoves c q` (`c ≠ 0`). -/
def largeSeq (N : ℕ) : List (ℤ × ℤ) :=
  let c := mod12Offset (N % 12)
  let P := (N - c) / 3
  let q := (P - 2) / 4
  if c = 0 then
    modFourTwoSeq q ++ triplingMoves P
  else
    modFourTwoSeq q ++ triplingPrefix P (P / 2 - patchDeletedRounds c) ++ patchMoves c q

theorem largeSeq_def (N : ℕ) :
    largeSeq N =
      let c := mod12Offset (N % 12)
      let P := (N - c) / 3
      let q := (P - 2) / 4
      if c = 0 then
        modFourTwoSeq q ++ triplingMoves P
      else
        modFourTwoSeq q ++ triplingPrefix P (P / 2 - patchDeletedRounds c) ++
          patchMoves c q := rfl

/-- For every `34 ≤ N`, `largeSeq N` is a perfect AMSD sequence starting from `2`. -/
theorem isPerfect_largeSeq {N : ℕ} (hN : 34 ≤ N) : IsPerfect 2 N (largeSeq N) := by
  obtain ⟨hNeq, hPmod, hP10, hc1, hccases⟩ := mod12_decomposition hN
  let c := mod12Offset (N % 12)
  let P := (N - c) / 3
  let q := (P - 2) / 4
  have hPq : P = 4 * q + 2 := by omega
  have hq2 : 2 ≤ q := by omega
  have hbase : IsPerfect 2 P (modFourTwoSeq q) := isPerfect_modFourTwoSeq_of_mod hP10 hPmod
  rw [largeSeq_def]
  change IsPerfect 2 N
    (if c = 0 then modFourTwoSeq q ++ triplingMoves P
     else modFourTwoSeq q ++ triplingPrefix P (P / 2 - patchDeletedRounds c) ++ patchMoves c q)
  split_ifs with hc0
  · have hN3P : N = 3 * P := by omega
    rw [hN3P]
    exact tripling_append hPmod hP10 hbase
  · have hcmem : c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ) := by
      rcases hccases with h0 | hm
      · exact False.elim (hc0 h0)
      · exact hm
    have hq_bound : (if c = 1 then 3 else 2) ≤ q := by
      split_ifs with h1
      · have h14 : 14 ≤ P := hc1 h1
        omega
      · exact hq2
    rw [hNeq]
    exact patch_append_eq hPq hcmem hq_bound hbase

/-- Move count of `largeSeq N` is `N - 1` for every `34 ≤ N`. -/
theorem largeSeq_length {N : ℕ} (hN : 34 ≤ N) : (largeSeq N).length = N - 1 := by
  have hperf := isPerfect_largeSeq hN
  rw [isPerfect_eq, isPerfectCycle_iff] at hperf
  exact hperf.2.2.1

/-- Every integer `34 ≤ N` has a perfect AMSD sequence starting from `2`. -/
theorem large_perfect {N : ℕ} (hN : 34 ≤ N) : ∃ moves, IsPerfect 2 N moves :=
  ⟨largeSeq N, isPerfect_largeSeq hN⟩

/-! ### Recorded Bottom-Up Step Assembly and the `N = 100000` Reduction Chain -/

/-- Applies one recorded `(P, c)` extension step (`× 3` when `c = 0`, or kept tripling rounds
plus patch `c` when `c ≠ 0`) to a move list for `P`. -/
def applyExtensionStep (moves : List (ℤ × ℤ)) (step : ℕ × ℕ) : List (ℤ × ℤ) :=
  if step.2 = 0 then moves ++ triplingMoves step.1
  else moves ++ triplingPrefix step.1 (step.1 / 2 - patchDeletedRounds step.2) ++
    patchMoves step.2 ((step.1 - 2) / 4 : ℕ)

theorem applyExtensionStep_def (moves : List (ℤ × ℤ)) (step : ℕ × ℕ) :
    applyExtensionStep moves step =
      if step.2 = 0 then moves ++ triplingMoves step.1
      else moves ++ triplingPrefix step.1 (step.1 / 2 - patchDeletedRounds step.2) ++
        patchMoves step.2 ((step.1 - 2) / 4 : ℕ) := rfl

/-- Terminal base-case interval size `4 * q₀ + 2` reached by downward `q`-reduction from `q`. -/
def qReductionBase (q : ℕ) : ℕ :=
  if q ≤ 6 then 4 * q + 2 else qReductionBase ((q - 1) / 3)
termination_by q
decreasing_by omega

/-- Bottom-up list of `(P', offset)` transitions (`offset ∈ {0, 4, 8}`) recorded while reducing
`q` down to `q ≤ 6`. -/
def qReductionSteps (q : ℕ) : List (ℕ × ℕ) :=
  if q ≤ 6 then []
  else qReductionSteps ((q - 1) / 3) ++ [(4 * ((q - 1) / 3) + 2, 4 * ((q - 1) % 3))]
termination_by q
decreasing_by omega

/-- Starting from `baseSeq (qReductionBase q)` and folding `applyExtensionStep` across the
recorded steps `qReductionSteps q` reproduces `modFourTwoSeq q`. -/
theorem foldl_qReductionSteps (q : ℕ) :
    (qReductionSteps q).foldl applyExtensionStep (baseSeq (qReductionBase q)) =
      modFourTwoSeq q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq6 : q ≤ 6
    · have hb : qReductionBase q = 4 * q + 2 := by rw [qReductionBase]; simp [hq6]
      have hs : qReductionSteps q = [] := by rw [qReductionSteps]; simp [hq6]
      rw [hb, hs, List.foldl_nil, modFourTwoSeq_of_le_six hq6]
    · have hq7 : 7 ≤ q := by omega
      let r := (q - 1) / 3
      have hb : qReductionBase q = qReductionBase r := by rw [qReductionBase]; simp [hq6, r]
      have hs : qReductionSteps q = qReductionSteps r ++ [(4 * r + 2, 4 * ((q - 1) % 3))] := by
        rw [qReductionSteps]; simp [hq6, r]
      rw [hb, hs, List.foldl_append, ih r (by omega), List.foldl_cons, List.foldl_nil]
      have hrem : (q - 1) % 3 = 0 ∨ (q - 1) % 3 = 1 ∨ (q - 1) % 3 = 2 := by omega
      rcases hrem with hm0 | hm1 | hm2
      · rw [modFourTwoSeq_of_seven_le_mod_zero hq7 hm0, applyExtensionStep_def]
        simp [hm0, r]
      · rw [modFourTwoSeq_of_seven_le_mod_one hq7 hm1, applyExtensionStep_def]
        simp [hm1, patchDeletedRounds_four, r]
      · rw [modFourTwoSeq_of_seven_le_mod_two hq7 hm2, applyExtensionStep_def]
        simp [hm2, patchDeletedRounds_eight, r]

/-- Starting from `baseSeq (qReductionBase q)` and folding the recorded `q`-reduction steps
followed by the final `(P, c)` step produces `largeSeq N`. -/
theorem foldl_largeSeq (N : ℕ) :
    let c := mod12Offset (N % 12)
    let P := (N - c) / 3
    let q := (P - 2) / 4
    (qReductionSteps q ++ [(P, c)]).foldl applyExtensionStep (baseSeq (qReductionBase q)) =
      largeSeq N := by
  dsimp only
  rw [List.foldl_append, foldl_qReductionSteps, List.foldl_cons, List.foldl_nil,
    applyExtensionStep_def, largeSeq_def]

/-- Explicit verification of the complete reduction chain
`14 → 42 → 134 → 410 → 1234 → 3702 → 11110 → 33330 → 100000` for `N = 100000`. -/
theorem chain_100000 :
    100000 % 12 = 4 ∧
    mod12Offset (100000 % 12) = 10 ∧
    (100000 - 10) / 3 = 33330 ∧
    qReductionBase ((33330 - 2) / 4) = 14 ∧
    qReductionSteps ((33330 - 2) / 4) ++ [(33330, 10)] =
      [ (14, 0), (42, 8), (134, 8), (410, 4),
        (1234, 0), (3702, 4), (11110, 0), (33330, 10) ] ∧
    ([ (14, 0), (42, 8), (134, 8), (410, 4),
       (1234, 0), (3702, 4), (11110, 0), (33330, 10) ] : List (ℕ × ℕ)).map
      (fun step => 3 * step.1 + step.2) =
      [42, 134, 410, 1234, 3702, 11110, 33330, 100000] := by
  simp [mod12Offset, qReductionBase, qReductionSteps]

/-- Soundness and exact `99999`-move length of the constructed sequence `largeSeq 100000` for
`N = 100000`. -/
theorem isPerfect_100000 :
    IsPerfect 2 100000 (largeSeq 100000) ∧ (largeSeq 100000).length = 99999 :=
  ⟨isPerfect_largeSeq (by omega), largeSeq_length (by omega)⟩

/-! ### Boundary Constructions (`N = 30, 32`), Complete Generator, and Main Theorem -/

/-- Constructive AMSD sequence for `N = 30` obtained by tripling `P = 10` (`c = 0`). -/
def seq30 : List (ℤ × ℤ) := seq10 ++ triplingMoves 10

theorem seq30_def : seq30 = seq10 ++ triplingMoves 10 := rfl

/-- Verification that `seq30` is a perfect AMSD sequence from `2` for `N = 30`. -/
theorem isPerfect_thirty : IsPerfect 2 30 seq30 := by
  rw [seq30_def]
  exact tripling_append (P := 10) (by omega) (by omega) isPerfect_ten

/-- Constructive AMSD sequence for `N = 32` from `P = 10` (`q = 2`) with patch `c = 2`. -/
def seq32 : List (ℤ × ℤ) := seq10 ++ triplingPrefix 10 4 ++ patchMoves 2 2

theorem seq32_def : seq32 = seq10 ++ triplingPrefix 10 4 ++ patchMoves 2 2 := rfl

/-- Verification that `seq32` is a perfect AMSD sequence from `2` for `N = 32`. -/
theorem isPerfect_thirtyTwo : IsPerfect 2 32 seq32 := by
  rw [seq32_def]
  have hp := patch_append (q := 2) (c := 2) (by decide) (by decide) isPerfect_ten
  rwa [patchDeletedRounds_two] at hp

/-- Complete constructive AMSD sequence generator for every `9 ≤ N` (returning `largeSeq N` for
`34 ≤ N`, `seq30` for `N = 30`, `seq32` for `N = 32`, and `smallSeq N` otherwise). -/
def perfectSeq (N : ℕ) : List (ℤ × ℤ) :=
  if 34 ≤ N then largeSeq N
  else if N = 30 then seq30
  else if N = 32 then seq32
  else smallSeq N

theorem perfectSeq_def (N : ℕ) :
    perfectSeq N =
      if 34 ≤ N then largeSeq N
      else if N = 30 then seq30
      else if N = 32 then seq32
      else smallSeq N := rfl

@[simp] theorem perfectSeq_thirty : perfectSeq 30 = seq30 := rfl
@[simp] theorem perfectSeq_thirtyTwo : perfectSeq 32 = seq32 := rfl

theorem perfectSeq_of_ge_thirtyFour {N : ℕ} (hN : 34 ≤ N) :
    perfectSeq N = largeSeq N := by
  rw [perfectSeq_def, ite_eq_left_iff.mpr (fun h => False.elim (h hN))]

/-- For every `9 ≤ N`, `perfectSeq N` is a perfect AMSD sequence starting from `2`. -/
theorem isPerfect_perfectSeq {N : ℕ} (hN : 9 ≤ N) : IsPerfect 2 N (perfectSeq N) := by
  rw [perfectSeq_def]
  split_ifs with h34 h30 h32
  · exact isPerfect_largeSeq h34
  · subst h30; exact isPerfect_thirty
  · subst h32; exact isPerfect_thirtyTwo
  · exact isPerfect_smallSeq hN (by omega) h30 h32

/-- For every `9 ≤ N`, `perfectSeq N` uses `N - 1` moves. -/
theorem perfectSeq_length {N : ℕ} (hN : 9 ≤ N) : (perfectSeq N).length = N - 1 := by
  have hperf := isPerfect_perfectSeq hN
  rw [isPerfect_eq, isPerfectCycle_iff] at hperf
  exact hperf.2.2.1

/-- Reaching `{1, ..., N}` from any singleton `{s}` under `Op.cycle shift` requires at least
`N - 1` moves. -/
theorem lower_bound_reachesFrom {shift : ℕ} {s : ℤ} {N : ℕ} {moves : List (ℤ × ℤ)}
    (hreach : ReachesFrom shift 0 {s} moves (Finset.Icc (1 : ℤ) N)) :
    N - 1 ≤ moves.length := by
  obtain ⟨final, hrun, hcov⟩ := reachesFrom_iff.mp hreach
  exact lower_bound shift s N moves final hrun hcov

/-- Starting from `s ∈ {1, ..., N}`, making all of `{1, ..., N}` under the AMSD cycle takes at
least `N - 1` moves, since `N - 1` elements of `{1, ..., N} \ {s}` must be newly constructed. -/
theorem lower_bound_amsd_mem {s : ℤ} {N : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N)
    {moves : List (ℤ × ℤ)} (hreach : ReachesFrom 0 0 {s} moves (Finset.Icc (1 : ℤ) N)) :
    N - 1 ≤ moves.length := by
  obtain ⟨final, hrun, hcov⟩ := reachesFrom_iff.mp hreach
  have hs_sub : ({s} : Finset ℤ) ⊆ Finset.Icc (1 : ℤ) N :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hs1, hsN⟩)
  have hmissing : (Finset.Icc (1 : ℤ) N \ {s}).card = N - 1 := by
    rw [Finset.card_sdiff_of_subset hs_sub, Int.card_Icc, Finset.card_singleton]
    omega
  have hs_fin : ({s} : Finset ℤ) ⊆ final :=
    Finset.singleton_subset_iff.mpr (runMoves_mono hrun (Finset.mem_singleton_self s))
  have hsub_sdiff : Finset.Icc (1 : ℤ) N \ {s} ⊆ final \ {s} :=
    Finset.sdiff_subset_sdiff hcov Finset.Subset.rfl
  have hle_missing : (Finset.Icc (1 : ℤ) N \ {s}).card ≤ (final \ {s}).card :=
    Finset.card_le_card hsub_sdiff
  have hcard_fin : final.card ≤ ({s} : Finset ℤ).card + moves.length :=
    runMoves_card_le hrun
  rw [Finset.card_sdiff_of_subset hs_fin] at hle_missing
  rw [hmissing, Finset.card_singleton] at hle_missing
  rw [Finset.card_singleton] at hcard_fin
  omega

/-- For every `9 ≤ N`, starting from `2` under the AMSD cycle (`+`, `×`, `-`, `÷`), all of
`{1, ..., N}` can be constructed in `N - 1` moves, and no shorter sequence of moves can reach
`{1, ..., N}`. -/
theorem main_theorem {N : ℕ} (hN : 9 ≤ N) :
    (∃ moves : List (ℤ × ℤ),
      moves.length = N - 1 ∧ ReachesFrom 0 0 {2} moves (Finset.Icc (1 : ℤ) N)) ∧
    ∀ moves : List (ℤ × ℤ),
      ReachesFrom 0 0 {2} moves (Finset.Icc (1 : ℤ) N) → N - 1 ≤ moves.length := by
  refine ⟨⟨perfectSeq N, ?_⟩, fun _ hreach => lower_bound_reachesFrom hreach⟩
  have hperf := isPerfect_perfectSeq hN
  rw [isPerfect_eq, isPerfectCycle_iff] at hperf
  exact ⟨hperf.2.2.1, hperf.2.2.2⟩

/-- Sharp characterization of AMSD perfection starting from `2`: a perfect sequence for `N`
starting from `2` exists if and only if `9 ≤ N`. -/
theorem exists_isPerfect_iff {N : ℕ} : (∃ moves, IsPerfect 2 N moves) ↔ 9 ≤ N := by
  constructor
  · rintro ⟨moves, hperf⟩
    by_contra hlt
    have hperf' := hperf
    rw [isPerfect_eq, isPerfectCycle_iff] at hperf'
    have hN2 : 2 ≤ N := by omega
    exact no_perfect_amsd_le_eight hN2 (by omega) ⟨moves, hperf⟩
  · intro hN
    exact ⟨perfectSeq N, isPerfect_perfectSeq hN⟩

/-- Sharp characterization of `(N - 1)`-move reachability from `{2}` for positive `N`: a sequence
of `N - 1` AMSD moves starting from `{2}` reaches `{1, ..., N}` if and only if `9 ≤ N`. -/
theorem exists_optimal_reachesFrom_iff {N : ℕ} (hN1 : 1 ≤ N) :
    (∃ moves : List (ℤ × ℤ),
      moves.length = N - 1 ∧ ReachesFrom 0 0 {2} moves (Finset.Icc (1 : ℤ) N)) ↔
    9 ≤ N := by
  rw [← exists_isPerfect_iff]
  exact exists_congr fun moves => by rw [isPerfect_eq, isPerfectCycle_iff_of_pos hN1]

end Papers.arxiv_2610_10095

end
