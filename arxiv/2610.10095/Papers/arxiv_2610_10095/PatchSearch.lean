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

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2610_10095.MoveBudgets
public import Papers.arxiv_2610_10095.Patches
import Mathlib.Tactic.NormNum.Prime

/-!
# Exhaustive Patch Search Obstructions and Existence Classification

Formalizes the residue-offset patch existence and impossibility results from
`amsd_v2_revised.tex` (`arXiv:2610.10095v2`, Section 10.2
 and Table 8 ) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_10095.IsRoundPatch`, `isRoundPatch_iff`, `isRoundPatch_iff_eq_Icc`,
  `IsRoundPatch.to_two`: round-replacement patch predicate and 1-to-2 round lifting.
- `Papers.arxiv_2610_10095.keptTriplingList`, `hasRoundPatchBool`, `hasRoundPatchBool_iff`:
  verified missing-target decision procedure for `IsRoundPatch`.
- `Papers.arxiv_2610_10095.exists_isRoundPatch_other`, `exists_isRoundPatch_two_fifteen`,
  `exists_isRoundPatch_two_one`: existence of patches for all `2 ≤ q`.
- `Papers.arxiv_2610_10095.not_exists_isRoundPatch_three`,
  `not_exists_isRoundPatch_one_fifteen`: impossibility for `c = 3` (`d ∈ {1, 2}`) and
  `(d = 1, c = 15)` across all `2 ≤ q`.
- `Papers.arxiv_2610_10095.exists_isRoundPatch_one_one_iff`,
  `prime_triple_iff_mem_exceptions`, `exists_isRoundPatch_one_one_iff_not_mem`,
  `roundPatch_counts_summary`: prime-triple characterization and exact counts on `2 ≤ q ≤ 40`.

## Source correspondence

- Section 10.2: `IsRoundPatch`, `hasRoundPatchBool_iff`,
  `not_exists_isRoundPatch_three`, `not_exists_isRoundPatch_one_fifteen`,
  `exists_isRoundPatch_one_one_iff`, `prime_triple_iff_mem_exceptions`,
  `exists_isRoundPatch_one_one_iff_not_mem`.
- Table 8: `card_Icc_two_forty`, `card_hasRoundPatch_one_one`,
  `card_hasRoundPatch_two_one`, `card_hasRoundPatch_one_three`, `card_hasRoundPatch_two_three`,
  `card_hasRoundPatch_one_fifteen`, `card_hasRoundPatch_two_fifteen`, `card_hasRoundPatch_other`,
  `roundPatch_counts_summary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10095

/-- A move sequence `ms` is a `d`-round replacement patch of residue offset `c` at parameter `q`
(`P = 4 * q + 2`) if it has length `4 * d + c` and reaches `{1, ..., 12 * q + 6 + c}` in the
extension phase (`shift = 1, step = 0`) from the kept tripling state after dropping `d` rounds. -/
def IsRoundPatch (q d c : ℕ) (ms : List (ℤ × ℤ)) : Prop :=
  ms.length = 4 * d + c ∧
    ReachesFrom 1 0 (triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)) ms
      (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6 + (c : ℤ)))

theorem isRoundPatch_def (q d c : ℕ) (ms : List (ℤ × ℤ)) :
    IsRoundPatch q d c ms =
      (ms.length = 4 * d + c ∧
        ReachesFrom 1 0 (triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)) ms
          (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6 + (c : ℤ)))) := by rfl

@[simp]
theorem isRoundPatch_iff {q d c : ℕ} {ms : List (ℤ × ℤ)} :
    IsRoundPatch q d c ms ↔
      ms.length = 4 * d + c ∧
        ReachesFrom 1 0 (triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)) ms
          (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6 + (c : ℤ))) := by rfl

/-- Tightness of `IsRoundPatch` for `2 ≤ q` and `d ∈ {1, 2}`: reaching `{1, ..., 12 * q + 6 + c}`
in `4 * d + c` moves is equivalent to terminating at that exact interval. -/
theorem isRoundPatch_iff_eq_Icc {q d c : ℕ} (hq : 2 ≤ q) (hd : d = 1 ∨ d = 2)
    {ms : List (ℤ × ℤ)} :
    IsRoundPatch q d c ms ↔
      ms.length = 4 * d + c ∧
        runMoves 1 0 (triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)) ms =
          some (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6 + (c : ℤ))) := by
  rw [isRoundPatch_iff, reachesFrom_iff]
  obtain ⟨_, hcard_init, _⟩ := triplingState_drop_props hq hd
  refine ⟨fun ⟨hlen, final, hrun, hcov⟩ => ⟨hlen, ?_⟩,
    fun ⟨hlen, hrun⟩ => ⟨hlen, _, hrun, Finset.Subset.rfl⟩⟩
  have hcard : (triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)).card + ms.length =
      (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6 + (c : ℤ))).card := by rw [Int.card_Icc, hlen]; omega
  exact runMoves_tight_eq hcard hrun hcov ▸ hrun

private def nextPatchTargets (op : Op) (N : ℕ) (xs : List ℤ) : List ℤ :=
  ((List.range N).map (fun k : ℕ => (k : ℤ) + 1)).filter fun c =>
    !xs.contains c && xs.any (fun a => xs.any fun b => op.apply? a b == some c)

private def canExtendPatchBool (shift N step : ℕ) (xs : List ℤ) : ℕ → Bool
  | 0 => true
  | rem + 1 => (nextPatchTargets (Op.cycle shift step) N xs).any fun c =>
      canExtendPatchBool shift N (step + 1) (c :: xs) rem

/-- Ordered list of integers in the kept tripling state after deleting `d` final rounds for
`P = 4 * q + 2`. -/
def keptTriplingList (q d : ℕ) : List ℤ :=
  ((List.range (12 * q + 6)).map (fun k : ℕ => (k : ℤ) + 1)).filter
    (fun x => decide (x ∈ triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)))

/-- Exhaustive missing-target search deciding whether a `d`-round replacement patch of offset `c`
exists at parameter `q` (`2 ≤ q` and `d ∈ {1, 2}`). -/
def hasRoundPatchBool (q d c : ℕ) : Bool :=
  if 2 ≤ q ∧ (d = 1 ∨ d = 2) then
    canExtendPatchBool 1 (12 * q + 6 + c) 0 (keptTriplingList q d) (4 * d + c)
  else false

private theorem mem_nextPatchTargets_iff {op : Op} {N : ℕ} {xs : List ℤ} {c : ℤ} :
    c ∈ nextPatchTargets op N xs ↔
      1 ≤ c ∧ c ≤ N ∧ c ∉ xs ∧ ∃ a ∈ xs, ∃ b ∈ xs, op.apply? a b = some c := by
  have hnot : (!xs.contains c) = true ↔ c ∉ xs := by simp
  simp only [nextPatchTargets, List.mem_filter, List.mem_map, List.mem_range,
    Bool.and_eq_true, hnot, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨k, hk, hkc⟩, hc_not, hpair⟩ => ⟨by omega, by omega, hc_not, hpair⟩,
    fun ⟨hc1, hcN, hc_not, hpair⟩ => ⟨⟨(c - 1).toNat, by omega, by omega⟩, hc_not, hpair⟩⟩

private theorem canExtendPatchBool_iff {shift N : ℕ} :
    ∀ (rem step : ℕ) (xs : List ℤ),
      xs.Nodup → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ N) → xs.length + rem = N →
      (canExtendPatchBool shift N step xs rem = true ↔
        ∃ moves : List (ℤ × ℤ), moves.length = rem ∧
          runMoves shift step xs.toFinset moves = some (Finset.Icc (1 : ℤ) N)) := by
  intro rem; induction rem with
  | zero =>
    intro step xs hnodup hsub hlen
    simp only [canExtendPatchBool, Nat.add_zero] at hlen ⊢
    have heq : xs.toFinset = Finset.Icc (1 : ℤ) N := Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_Icc.mpr (hsub x (List.mem_toFinset.mp hx)))
      (by rw [List.toFinset_card_of_nodup hnodup, hlen, Int.card_Icc]; omega)
    exact ⟨fun _ => ⟨[], rfl, by simp [heq]⟩, fun _ => trivial⟩
  | succ rem ih =>
    intro step xs hnodup hsub hlen
    simp only [canExtendPatchBool, List.any_eq_true]
    constructor
    · rintro ⟨c, hc_mem, hrec⟩
      obtain ⟨hc1, hcN, hc_not, a, ha, b, hb, happly⟩ := mem_nextPatchTargets_iff.mp hc_mem
      have hsub' : ∀ x ∈ c :: xs, 1 ≤ x ∧ x ≤ N := fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨hc1, hcN⟩) (hsub x)
      obtain ⟨moves, hmlen, hmrun⟩ := (ih (step + 1) (c :: xs)
        (List.nodup_cons.mpr ⟨hc_not, hnodup⟩) hsub' (by simp; omega)).mp hrec
      refine ⟨(a, b) :: moves, by simp [hmlen], ?_⟩
      rw [runMoves_cons_of_step
        (stepMove_eq_some_of_apply (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) happly)]
      simpa only [List.toFinset_cons] using hmrun
    · rintro ⟨moves, hmlen, hmrun⟩
      cases moves with
      | nil => cases hmlen
      | cons m moves =>
        have hxs_sub : xs.toFinset ⊆ Finset.Icc (1 : ℤ) N := fun x hx =>
          Finset.mem_Icc.mpr (hsub x (List.mem_toFinset.mp hx))
        have hxs_card : xs.toFinset.card + (m :: moves).length = (Finset.Icc (1 : ℤ) N).card := by
          rw [List.toFinset_card_of_nodup hnodup, hmlen, Int.card_Icc]; omega
        obtain ⟨c, _, happly, hm1, hm2, hc_not, hc_target, rfl, _, _, htail⟩ :=
          runMoves_tight_cons hxs_sub hxs_card hmrun Finset.Subset.rfl
        have hc_icc := Finset.mem_Icc.mp hc_target
        have hc_not_xs : c ∉ xs := fun h => hc_not (List.mem_toFinset.mpr h)
        have hsub' : ∀ x ∈ c :: xs, 1 ≤ x ∧ x ≤ N := fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h ▸ hc_icc) (hsub x)
        exact ⟨c, mem_nextPatchTargets_iff.mpr ⟨hc_icc.1, hc_icc.2, hc_not_xs,
          m.1, List.mem_toFinset.mp hm1, m.2, List.mem_toFinset.mp hm2, happly⟩,
          (ih (step + 1) (c :: xs) (List.nodup_cons.mpr ⟨hc_not_xs, hnodup⟩) hsub'
            (by simp; omega)).mpr ⟨moves, Nat.succ.inj hmlen,
              by simpa only [List.toFinset_cons] using htail⟩⟩

/-- Soundness and completeness of `hasRoundPatchBool`: for `2 ≤ q` and `d ∈ {1, 2}`, the
missing-target search returns `true` if and only if a `d`-round replacement patch exists. -/
theorem hasRoundPatchBool_iff {q d c : ℕ} (hq : 2 ≤ q) (hd : d = 1 ∨ d = 2) :
    hasRoundPatchBool q d c = true ↔ ∃ ms, IsRoundPatch q d c ms := by
  simp only [hasRoundPatchBool, hq, hd, and_self, ↓reduceIte]
  obtain ⟨hsub_init, hcard_init, _⟩ := triplingState_drop_props hq hd
  have hnodup : (keptTriplingList q d).Nodup := List.Nodup.filter _
    (List.Nodup.map (fun a b (hab : (a : ℤ) + 1 = (b : ℤ) + 1) => by omega) List.nodup_range)
  have htoFinset :
      (keptTriplingList q d).toFinset = triplingState (4 * q + 2) ((4 * q + 2) / 2 - d) := by
    ext x; simp only [keptTriplingList, List.mem_toFinset, List.mem_filter, List.mem_map,
      List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx =>
      have hx_b := Finset.mem_Icc.mp (hsub_init hx)
      ⟨⟨(x - 1).toNat, by omega, by omega⟩, hx⟩⟩
  have hsub : ∀ x ∈ keptTriplingList q d, 1 ≤ x ∧ x ≤ ((12 * q + 6 + c : ℕ) : ℤ) := fun x hx =>
    have hx_b := Finset.mem_Icc.mp (hsub_init (htoFinset ▸ List.mem_toFinset.mpr hx))
    ⟨hx_b.1, by omega⟩
  have hlen : (keptTriplingList q d).length + (4 * d + c) = 12 * q + 6 + c := by
    have hcard_eq := List.toFinset_card_of_nodup hnodup; rw [htoFinset] at hcard_eq; omega
  rw [canExtendPatchBool_iff (4 * d + c) 0 (keptTriplingList q d) hnodup hsub hlen, htoFinset,
    show ((12 * q + 6 + c : ℕ) : ℤ) = 12 * (q : ℤ) + 6 + (c : ℤ) by push_cast; rfl]
  exact exists_congr (fun _ => (isRoundPatch_iff_eq_Icc hq hd).symm)

/-- Prepending the penultimate tripling round `triplingRound (4 * q + 2) (2 * q - 1)` lifts any
1-round replacement patch to a 2-round replacement patch with the same offset `c`. -/
theorem IsRoundPatch.to_two {q c : ℕ} (hq : 2 ≤ q) {ms : List (ℤ × ℤ)}
    (h : IsRoundPatch q 1 c ms) :
    IsRoundPatch q 2 c (triplingRound (4 * q + 2) (2 * q - 1) ++ ms) := by
  obtain ⟨hlen, hrun⟩ := (isRoundPatch_iff_eq_Icc hq (Or.inl rfl)).mp h
  rw [isRoundPatch_iff_eq_Icc hq (Or.inr rfl)]
  refine ⟨by rw [List.length_append, triplingRound_length, hlen]; omega, ?_⟩
  let P : ℕ := 4 * q + 2
  have hk1 : P / 2 - 1 = 2 * q := by omega
  have hk2 : P / 2 - 2 = 2 * q - 1 := by omega
  have hsucc : 2 * q - 1 + 1 = 2 * q := by omega
  have hpre1 := runMoves_triplingPrefix (P := P) (k := 2 * q - 1)
    (by omega) (by omega) (by omega) (by omega)
  have hpre2 := runMoves_triplingPrefix (P := P) (k := 2 * q)
    (by omega) (by omega) (by omega) (by omega)
  rw [← hsucc, triplingPrefix_succ, runMoves_append, hpre1, Option.bind_some, Nat.zero_add,
    triplingPrefix_length, ← Nat.zero_add (4 * (2 * q - 1)), ← runMoves_shift_add,
    runMoves_shift_mod4 (show (1 + 4 * (2 * q - 1)) % 4 = 1 % 4 by omega), hsucc] at hpre2
  change runMoves 1 0 (triplingState P (P / 2 - 2)) (triplingRound P (2 * q - 1) ++ ms) = _
  rw [hk2, runMoves_append, hpre2, Option.bind_some, Nat.zero_add, triplingRound_length,
    ← Nat.zero_add 4, ← runMoves_shift_add,
    runMoves_shift_mod4 (show (1 + 4) % 4 = 1 % 4 by omega)]
  dsimp only [P] at hk1 ⊢; rwa [← hk1]

private theorem isRoundPatch_of_checked {qMin : ℤ} {q d c : ℕ} {specs : List PatchStep}
    (hcheck : checkPatchSpec qMin c d specs = true) (hq : qMin ≤ (q : ℤ)) :
    IsRoundPatch q d c (specs.map (fun s => (s.a.eval q, s.b.eval q))) := by
  have hd : d = 1 ∨ d = 2 := deletedRounds_of_checkPatchSpec hcheck
  have hqMin : 2 ≤ qMin := qMin_le_of_checkPatchSpec hcheck
  rw [isRoundPatch_iff_eq_Icc (by omega) hd]
  exact ⟨by rw [List.length_map, length_of_checkPatchSpec hcheck],
    runMoves_of_checkPatchSpec hcheck hq⟩

/-- For every offset `c ∈ {2, 4, 5, 6, 7, 8, 9, 10, 11}` and every `2 ≤ q`, both 1-round and
2-round replacement patches exist. -/
theorem exists_isRoundPatch_other {q c : ℕ} (hq : 2 ≤ q)
    (hc : c ∈ ([2, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ)) :
    (∃ ms, IsRoundPatch q 1 c ms) ∧ (∃ ms, IsRoundPatch q 2 c ms) := by
  have hc15 : c ∈ ([2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto
  have hd1 : patchDeletedRounds c = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hcheck := hd1 ▸ List.all_eq_true.mp checkPatchSpec_all_nonOne c hc15
  have h1 := isRoundPatch_of_checked hcheck (q := q) (by exact_mod_cast hq)
  exact ⟨⟨_, h1⟩, ⟨_, h1.to_two hq⟩⟩

/-- For every `2 ≤ q`, a 2-round replacement patch exists for offset `c = 15`. -/
theorem exists_isRoundPatch_two_fifteen {q : ℕ} (hq : 2 ≤ q) :
    ∃ ms, IsRoundPatch q 2 15 ms := by
  have hcheck := patchDeletedRounds_fifteen ▸
    List.all_eq_true.mp checkPatchSpec_all_nonOne 15 (by decide)
  exact ⟨_, isRoundPatch_of_checked hcheck (q := q) (by exact_mod_cast hq)⟩

private theorem runMoves_two_one_q2 :
    runMoves 1 0 (triplingState 10 3)
      [(3, 7), (23, 1), (22, 2), (30, 1), (3, 6), (18, 1), (24, 2), (18, 1), (4, 5)] =
      some (Finset.Icc (1 : ℤ) 31) := by decide

/-- For every `2 ≤ q`, a 2-round replacement patch exists for offset `c = 1`. -/
theorem exists_isRoundPatch_two_one {q : ℕ} (hq : 2 ≤ q) :
    ∃ ms, IsRoundPatch q 2 1 ms := by
  by_cases hq3 : 3 ≤ q
  · exact ⟨_, isRoundPatch_of_checked (patchDeletedRounds_one ▸ checkPatchSpec_one)
      (q := q) (by exact_mod_cast hq3)⟩
  · obtain rfl : q = 2 := by omega
    exact ⟨[(3, 7), (23, 1), (22, 2), (30, 1), (3, 6), (18, 1), (24, 2), (18, 1), (4, 5)],
      (isRoundPatch_iff_eq_Icc (by omega) (Or.inr rfl)).mpr ⟨by decide, runMoves_two_one_q2⟩⟩

private lemma divCount_le_missing_half {q d c : ℕ} {M : ℤ} (hq : 2 ≤ q) (hd : d = 1 ∨ d = 2)
    (hM : M = 12 * (q : ℤ) + 6 + (c : ℤ)) {ms : List (ℤ × ℤ)} (hpatch : IsRoundPatch q d c ms) :
    divCount 1 0 (4 * d + c) ≤
      ((Finset.Icc (1 : ℤ) M \ triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)).filter
        (fun x => 2 * x ≤ M)).card := by
  obtain ⟨hlen, hrun⟩ := (isRoundPatch_iff_eq_Icc hq hd).mp hpatch
  rw [← hM] at hrun
  obtain ⟨hs0_sub_base, hs0_card, _⟩ := triplingState_drop_props hq hd
  have hs0_sub := hs0_sub_base.trans (Finset.Icc_subset_Icc_right (b₂ := M) (by omega))
  have hcard : (triplingState (4 * q + 2) ((4 * q + 2) / 2 - d)).card + ms.length =
      (Finset.Icc (1 : ℤ) M).card := by rw [Int.card_Icc, hlen]; omega
  exact hlen ▸ divCount_le_card_tight (M := M) hs0_sub hcard hrun Finset.Subset.rfl
    (fun _ hx => (Finset.mem_Icc.mp hx).1) (fun _ hx => (Finset.mem_Icc.mp hx).2)

/-- For every `2 ≤ q` and `d ∈ {1, 2}`, no `d`-round replacement patch exists for offset `c = 3`,
because `4 * d + 3` extension moves force `d + 1` divisions while only `d` missing targets lie at
or below `(12 * q + 9) / 2`. -/
theorem not_exists_isRoundPatch_three {q d : ℕ} (hq : 2 ≤ q) (hd : d = 1 ∨ d = 2) :
    ¬ ∃ ms, IsRoundPatch q d 3 ms := by
  rintro ⟨ms, hpatch⟩
  have hdiv := divCount_le_missing_half (M := 12 * (q : ℤ) + 9) hq hd (by omega) hpatch
  rw [divCount_extPhase] at hdiv
  rcases hd with rfl | rfl
  · have hsub : (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 9) \
        triplingState (4 * q + 2) ((4 * q + 2) / 2 - 1)).filter
        (fun x => 2 * x ≤ 12 * (q : ℤ) + 9) ⊆ {4 * (q : ℤ) + 3} := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_sdiff, triplingState_drop_one rfl hq,
        Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      push_cast at hx; omega
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _); omega
  · have hsub : (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 9) \
        triplingState (4 * q + 2) ((4 * q + 2) / 2 - 2)).filter
        (fun x => 2 * x ≤ 12 * (q : ℤ) + 9) ⊆ {4 * (q : ℤ) + 3, 4 * (q : ℤ) + 4} := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_sdiff, triplingState_drop_two rfl hq,
        Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      push_cast at hx; omega
    have hle := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_singleton]))
    omega

/-- For every `2 ≤ q`, no 1-round replacement patch exists for offset `c = 15`, because `19`
extension moves force `5` divisions while only `4` missing targets lie at or below
`(12 * q + 21) / 2`. -/
theorem not_exists_isRoundPatch_one_fifteen {q : ℕ} (hq : 2 ≤ q) :
    ¬ ∃ ms, IsRoundPatch q 1 15 ms := by
  rintro ⟨ms, hpatch⟩
  have hdiv := divCount_le_missing_half (M := 12 * (q : ℤ) + 21) hq (Or.inl rfl) (by omega) hpatch
  rw [divCount_extPhase] at hdiv
  have hsub : (Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 21) \
      triplingState (4 * q + 2) ((4 * q + 2) / 2 - 1)).filter
      (fun x => 2 * x ≤ 12 * (q : ℤ) + 21) ⊆
      {4 * (q : ℤ) + 3, 6 * (q : ℤ) + 5, 6 * (q : ℤ) + 6, 6 * (q : ℤ) + 7} := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_sdiff, triplingState_drop_one rfl hq,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    push_cast at hx; omega
  have hc1 := Finset.card_insert_le (4 * (q : ℤ) + 3)
    {6 * (q : ℤ) + 5, 6 * (q : ℤ) + 6, 6 * (q : ℤ) + 7}
  have hc2 := Finset.card_insert_le (6 * (q : ℤ) + 5) {6 * (q : ℤ) + 6, 6 * (q : ℤ) + 7}
  have hc3 := Finset.card_insert_le (6 * (q : ℤ) + 6) {6 * (q : ℤ) + 7}
  rw [Finset.card_singleton] at hc3
  have hle := Finset.card_le_card hsub; omega

private lemma not_int_mul_of_prime {p : ℕ} (hp : p.Prime) :
    ¬ ∃ u v : ℤ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = (p : ℤ) := by
  rintro ⟨u, v, hu, hv, huv⟩
  have hcast : ((u.toNat * v.toNat : ℕ) : ℤ) = (p : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), huv]
  have hmul : u.toNat * v.toNat = p := Nat.cast_inj.mp hcast
  have heq : u.toNat = p := (Nat.dvd_prime_two_le hp (by omega)).mp ⟨v.toNat, hmul.symm⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hge : p * 2 ≤ u.toNat * v.toNat := by rw [heq]; exact Nat.mul_le_mul_left p (by omega)
  omega

private lemma odd_composite_factors {q n : ℕ} (hn2 : 2 ≤ n) (hodd : n % 2 = 1)
    (hnp : ¬ n.Prime) (hle : n ≤ 12 * q + 7) :
    ∃ u v : ℕ, 1 ≤ u ∧ u ≤ 4 * q + 2 ∧ 1 ≤ v ∧ v ≤ 4 * q + 2 ∧ u * v = n := by
  let u := n.minFac; let v := n / u
  have huv : u * v = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hu2 : 2 ≤ u := (Nat.minFac_prime (by omega)).two_le
  have hu_ne2 : u ≠ 2 := fun h2 => by rw [h2] at huv; omega
  have huv_le : u ≤ v := Nat.minFac_le_div (by omega) hnp
  have h3v : 3 * v ≤ u * v := Nat.mul_le_mul_right v (by omega)
  exact ⟨u, v, by omega, by omega, by omega, by omega, huv⟩

private lemma mem_drop_one_of_bounds {q : ℕ} (hq : 2 ≤ q) {x : ℤ}
    (h : 1 ≤ x ∧ x ≤ 12 * (q : ℤ) + 6 ∧ x ≠ 4 * (q : ℤ) + 3 ∧
      x ≠ 6 * (q : ℤ) + 5 ∧ x ≠ 6 * (q : ℤ) + 6 ∧ x ≠ 6 * (q : ℤ) + 7) :
    x ∈ triplingState (4 * q + 2) ((4 * q + 2) / 2 - 1) := by
  rw [triplingState_drop_one rfl hq]
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, not_or]
  push_cast; exact ⟨⟨h.1, by omega⟩, by omega, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private lemma runMoves_one_one_five {q : ℕ} (hq : 2 ≤ q) {s1 a1 u v : ℤ}
    (hs1 : s1 ∈ insert (6 * (q : ℤ) + 6) (triplingState (4 * q + 2) ((4 * q + 2) / 2 - 1)))
    (ha1 : a1 ∈ insert (6 * (q : ℤ) + 6) (triplingState (4 * q + 2) ((4 * q + 2) / 2 - 1)))
    (hu : 1 ≤ u ∧ u ≤ 4 * (q : ℤ) + 2) (hv : 1 ≤ v ∧ v ≤ 4 * (q : ℤ) + 2)
    (hmiss : ∀ x : ℤ, (x = u * v ∨ x = a1 + 1 ∨ x = s1 - 1) ↔
      (x = 6 * (q : ℤ) + 5 ∨ x = 6 * (q : ℤ) + 7 ∨ x = 12 * (q : ℤ) + 7)) :
    IsRoundPatch q 1 1
      [(3, 2 * (q : ℤ) + 2), (s1, 1), (8 * (q : ℤ) + 6, 2), (a1, 1), (u, v)] := by
  rw [isRoundPatch_iff_eq_Icc hq (Or.inl rfl)]
  refine ⟨by simp, ?_⟩
  let s0 := triplingState (4 * q + 2) ((4 * q + 2) / 2 - 1)
  have h1 : (1 : ℤ) ∈ s0 := mem_drop_one_of_bounds hq (by omega)
  have h2 : (2 : ℤ) ∈ s0 := mem_drop_one_of_bounds hq (by omega)
  have h3 : (3 : ℤ) ∈ s0 := mem_drop_one_of_bounds hq (by omega)
  have h2q2 : 2 * (q : ℤ) + 2 ∈ s0 := mem_drop_one_of_bounds hq (by omega)
  have h8q6 : 8 * (q : ℤ) + 6 ∈ s0 := mem_drop_one_of_bounds hq (by omega)
  have hu0 : u ∈ s0 := mem_drop_one_of_bounds hq (by omega)
  have hv0 : v ∈ s0 := mem_drop_one_of_bounds hq (by omega)
  let t1 := insert (6 * (q : ℤ) + 6) s0; let t2 := insert (s1 - 1) t1
  let t3 := insert (4 * (q : ℤ) + 3) t2; let t4 := insert (a1 + 1) t3
  have r1 : stepMove (Op.cycle 1 0) s0 (3, 2 * (q : ℤ) + 2) = some t1 := by
    rw [Op.cycle_eq_mul_of_mod (by decide)]
    simpa only [t1, show (3 : ℤ) * (2 * (q : ℤ) + 2) = 6 * (q : ℤ) + 6 by omega] using
      stepMove_mul_of_mem h3 h2q2
  have r2 : stepMove (Op.cycle 1 1) t1 (s1, 1) = some t2 := by
    rw [Op.cycle_eq_sub_of_mod (by decide)]; exact stepMove_sub_of_mem hs1 (by simp [t1, h1])
  have r3 : stepMove (Op.cycle 1 2) t2 (8 * (q : ℤ) + 6, 2) = some t3 := by
    rw [Op.cycle_eq_div_of_mod (by decide)]
    exact stepMove_div_exact_of_mem (by simp [t2, t1, h8q6]) (by simp [t2, t1, h2])
      (by omega) (by omega) (by omega)
  have r4 : stepMove (Op.cycle 1 3) t3 (a1, 1) = some t4 := by
    rw [Op.cycle_eq_add_of_mod (by decide)]
    exact stepMove_add_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1))
      (by simp [t3, t2, t1, h1])
  have r5 : stepMove (Op.cycle 1 4) t4 (u, v) = some (insert (u * v) t4) := by
    rw [Op.cycle_eq_mul_of_mod (by decide)]
    exact stepMove_mul_of_mem (by simp [t4, t3, t2, t1, hu0]) (by simp [t4, t3, t2, t1, hv0])
  change runMoves 1 0 s0 _ = _
  rw [runMoves_cons_of_step r1, runMoves_cons_of_step r2, runMoves_cons_of_step r3,
    runMoves_cons_of_step r4, runMoves_cons_of_step r5, runMoves_nil]
  congr 1; ext x
  simp only [t4, t3, t2, t1, s0, triplingState_drop_one rfl hq, Finset.mem_insert,
    Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
  have hx := hmiss x; push_cast; omega

private lemma isRoundPatch_one_one_of_not_prime {q n : ℕ} (hq : 2 ≤ q)
    (hn : n = 6 * q + 5 ∨ n = 6 * q + 7 ∨ n = 12 * q + 7) (hnp : ¬ n.Prime) :
    ∃ ms, IsRoundPatch q 1 1 ms := by
  obtain ⟨u, v, hu1, hu2, hv1, hv2, huv⟩ := odd_composite_factors (q := q) (n := n)
    (by rcases hn with rfl | rfl | rfl <;> omega) (by rcases hn with rfl | rfl | rfl <;> omega)
    hnp (by rcases hn with rfl | rfl | rfl <;> omega)
  have h6q8 := mem_drop_one_of_bounds (x := 6 * (q : ℤ) + 8) hq (by omega)
  have h12q6 := mem_drop_one_of_bounds (x := 12 * (q : ℤ) + 6) hq (by omega)
  have hu : 1 ≤ (u : ℤ) ∧ (u : ℤ) ≤ 4 * (q : ℤ) + 2 := ⟨by omega, by omega⟩
  have hv : 1 ≤ (v : ℤ) ∧ (v : ℤ) ≤ 4 * (q : ℤ) + 2 := ⟨by omega, by omega⟩
  rcases hn with rfl | rfl | rfl
  · have huv' : (u : ℤ) * (v : ℤ) = 6 * (q : ℤ) + 5 := by exact_mod_cast huv
    exact ⟨_, runMoves_one_one_five hq (Finset.mem_insert_of_mem h6q8)
      (Finset.mem_insert_of_mem h12q6) hu hv (fun x => by rw [huv']; omega)⟩
  · have huv' : (u : ℤ) * (v : ℤ) = 6 * (q : ℤ) + 7 := by exact_mod_cast huv
    exact ⟨_, runMoves_one_one_five hq (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem h12q6) hu hv (fun x => by rw [huv']; omega)⟩
  · have huv' : (u : ℤ) * (v : ℤ) = 12 * (q : ℤ) + 7 := by exact_mod_cast huv
    exact ⟨_, runMoves_one_one_five hq (Finset.mem_insert_self _ _)
      (Finset.mem_insert_self _ _) hu hv (fun x => by rw [huv']; omega)⟩

/-- Exact prime-triple characterization for `c = 1, d = 1` across all `2 ≤ q`: a 1-round
replacement patch of offset `1` exists if and only if `6 * q + 5`, `6 * q + 7`, and `12 * q + 7`
are not simultaneously prime. -/
theorem exists_isRoundPatch_one_one_iff {q : ℕ} (hq : 2 ≤ q) :
    (∃ ms, IsRoundPatch q 1 1 ms) ↔
      ¬ (Nat.Prime (6 * q + 5) ∧ Nat.Prime (6 * q + 7) ∧ Nat.Prime (12 * q + 7)) := by
  constructor
  · rintro ⟨ms, hpatch⟩ ⟨hp1, hp2, hp3⟩
    obtain ⟨hlen, hrun⟩ := (isRoundPatch_iff_eq_Icc hq (Or.inl rfl)).mp hpatch
    let s0 := triplingState (4 * q + 2) ((4 * q + 2) / 2 - 1)
    let target := Finset.Icc (1 : ℤ) (12 * (q : ℤ) + 6 + (1 : ℤ))
    obtain ⟨hs0_sub_base, hs0_card, _⟩ := triplingState_drop_props hq (Or.inl rfl)
    have hs0_sub : s0 ⊆ target := hs0_sub_base.trans (Finset.Icc_subset_Icc_right (by omega))
    have hcard : s0.card + ms.length = target.card := by
      dsimp only [s0, target]; rw [Int.card_Icc, hlen]; omega
    have hsat : ((target \ s0).filter (fun x => 2 * x ≤ 12 * (q : ℤ) + 7)).card ≤
        divCount 1 0 ms.length := by
      have hdiv5 : divCount 1 0 ms.length = 1 := by rw [hlen]; decide
      have hsub_filt :
          (target \ s0).filter (fun x => 2 * x ≤ 12 * (q : ℤ) + 7) ⊆ {4 * (q : ℤ) + 3} :=
        fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_sdiff, target, s0,
            triplingState_drop_one rfl hq, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          push_cast at hx; omega
      have hle1 := (Finset.card_le_card hsub_filt).trans_eq (Finset.card_singleton _); omega
    have hmul_le := mulCount_le_card_of_div_saturated (U := {6 * (q : ℤ) + 6})
      (M := 12 * (q : ℤ) + 7) hs0_sub hcard hrun Finset.Subset.rfl
      (fun _ hx => (Finset.mem_Icc.mp hx).1)
      (fun _ hx => by have h := (Finset.mem_Icc.mp hx).2; omega) hsat ?_
    · have hmul5 : mulCount 1 0 ms.length = 2 := by rw [hlen]; decide
      rw [hmul5, Finset.card_singleton] at hmul_le; omega
    · intro x hx h2x hcomp
      simp only [Finset.mem_sdiff, target, s0, triplingState_drop_one rfl hq,
        Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx
      push_cast at hx
      have hcases : x = 6 * (q : ℤ) + 5 ∨ x = 6 * (q : ℤ) + 6 ∨
          x = 6 * (q : ℤ) + 7 ∨ x = 12 * (q : ℤ) + 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact False.elim (not_int_mul_of_prime hp1 (by push_cast; exact hcomp))
      · exact Finset.mem_singleton_self _
      · exact False.elim (not_int_mul_of_prime hp2 (by push_cast; exact hcomp))
      · exact False.elim (not_int_mul_of_prime hp3 (by push_cast; exact hcomp))
  · intro hnot
    have hor : ¬ Nat.Prime (6 * q + 5) ∨ ¬ Nat.Prime (6 * q + 7) ∨ ¬ Nat.Prime (12 * q + 7) := by
      tauto
    rcases hor with h1 | h2 | h3
    · exact isRoundPatch_one_one_of_not_prime hq (Or.inl rfl) h1
    · exact isRoundPatch_one_one_of_not_prime hq (Or.inr (Or.inl rfl)) h2
    · exact isRoundPatch_one_one_of_not_prime hq (Or.inr (Or.inr rfl)) h3

private def hasSmallOddFactor (n : ℕ) : Bool :=
  ([3, 5, 7, 11, 13, 17, 19] : List ℕ).any (fun p => decide (p < n ∧ p ∣ n))

private lemma not_prime_of_hasSmallOddFactor {n : ℕ} (h : hasSmallOddFactor n = true) :
    ¬ n.Prime := by
  simp only [hasSmallOddFactor, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp_mem, hlt, hdvd⟩ := h
  have hp2 : 2 ≤ p := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem; omega
  exact fun hn => by have := (Nat.dvd_prime_two_le hn hp2).mp hdvd; omega

private theorem non_exception_hasSmallOddFactor :
    ∀ q ∈ Finset.Icc 2 40, q ∈ ({2, 6, 11, 16, 17, 22, 31} : Finset ℕ) ∨
      hasSmallOddFactor (6 * q + 5) = true ∨ hasSmallOddFactor (6 * q + 7) = true ∨
      hasSmallOddFactor (12 * q + 7) = true := by decide

/-- On `2 ≤ q ≤ 40`, all three integers `6 * q + 5`, `6 * q + 7`, and `12 * q + 7` are
simultaneously prime if and only if `q ∈ {2, 6, 11, 16, 17, 22, 31}`. -/
theorem prime_triple_iff_mem_exceptions {q : ℕ} (hq : q ∈ Finset.Icc 2 40) :
    (Nat.Prime (6 * q + 5) ∧ Nat.Prime (6 * q + 7) ∧ Nat.Prime (12 * q + 7)) ↔
      q ∈ ({2, 6, 11, 16, 17, 22, 31} : Finset ℕ) := by
  refine ⟨fun ⟨hp1, hp2, hp3⟩ => ?_, fun hmem => ?_⟩
  · rcases non_exception_hasSmallOddFactor q hq with hmem | hf1 | hf2 | hf3
    · exact hmem
    · exact False.elim (not_prime_of_hasSmallOddFactor hf1 hp1)
    · exact False.elim (not_prime_of_hasSmallOddFactor hf2 hp2)
    · exact False.elim (not_prime_of_hasSmallOddFactor hf3 hp3)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- On `2 ≤ q ≤ 40`, a 1-round replacement patch for `c = 1` exists if and only if
`q ∉ {2, 6, 11, 16, 17, 22, 31}`. -/
theorem exists_isRoundPatch_one_one_iff_not_mem {q : ℕ} (hq2 : 2 ≤ q) (hq40 : q ≤ 40) :
    (∃ ms, IsRoundPatch q 1 1 ms) ↔ q ∉ ({2, 6, 11, 16, 17, 22, 31} : Finset ℕ) := by
  rw [exists_isRoundPatch_one_one_iff hq2,
    prime_triple_iff_mem_exceptions (Finset.mem_Icc.mpr ⟨hq2, hq40⟩)]

/-- Total number of tested parameters `2 ≤ q ≤ 40` is `39`. -/
theorem card_Icc_two_forty : (Finset.Icc 2 40).card = 39 := by rw [Nat.card_Icc]

/-- Exactly `32` values of `q` in `2 ≤ q ≤ 40` admit a 1-round replacement patch for `c = 1`. -/
theorem card_hasRoundPatch_one_one :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 1)).card = 32 := by
  have hcongr : (Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 1) =
      Finset.Icc 2 40 \ ({2, 6, 11, 16, 17, 22, 31} : Finset ℕ) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    exact and_congr_right fun ⟨hq2, hq40⟩ => (hasRoundPatchBool_iff hq2 (Or.inl rfl)).trans
      (exists_isRoundPatch_one_one_iff_not_mem hq2 hq40)
  rw [hcongr]; decide

private lemma card_hasRoundPatch_eq_thirtyNine {d c : ℕ} (hd : d = 1 ∨ d = 2)
    (h : ∀ {q : ℕ}, 2 ≤ q → ∃ ms, IsRoundPatch q d c ms) :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q d c)).card = 39 := by
  rw [Finset.filter_true_of_mem fun q hq =>
    (hasRoundPatchBool_iff (Finset.mem_Icc.mp hq).1 hd).mpr (h (Finset.mem_Icc.mp hq).1),
    card_Icc_two_forty]

private lemma card_hasRoundPatch_eq_zero {d c : ℕ} (hd : d = 1 ∨ d = 2)
    (h : ∀ {q : ℕ}, 2 ≤ q → ¬ ∃ ms, IsRoundPatch q d c ms) :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q d c)).card = 0 := by
  rw [Finset.filter_false_of_mem fun q hq => by
    rw [hasRoundPatchBool_iff (Finset.mem_Icc.mp hq).1 hd]
    exact h (Finset.mem_Icc.mp hq).1, Finset.card_empty]

/-- All `39` values of `q` in `2 ≤ q ≤ 40` admit a 2-round replacement patch for `c = 1`. -/
theorem card_hasRoundPatch_two_one :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 2 1)).card = 39 :=
  card_hasRoundPatch_eq_thirtyNine (Or.inr rfl) exists_isRoundPatch_two_one

/-- Zero values of `q` in `2 ≤ q ≤ 40` admit a 1-round replacement patch for `c = 3`. -/
theorem card_hasRoundPatch_one_three :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 3)).card = 0 :=
  card_hasRoundPatch_eq_zero (Or.inl rfl) fun hq => not_exists_isRoundPatch_three hq (Or.inl rfl)

/-- Zero values of `q` in `2 ≤ q ≤ 40` admit a 2-round replacement patch for `c = 3`. -/
theorem card_hasRoundPatch_two_three :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 2 3)).card = 0 :=
  card_hasRoundPatch_eq_zero (Or.inr rfl) fun hq => not_exists_isRoundPatch_three hq (Or.inr rfl)

/-- Zero values of `q` in `2 ≤ q ≤ 40` admit a 1-round replacement patch for `c = 15`. -/
theorem card_hasRoundPatch_one_fifteen :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 15)).card = 0 :=
  card_hasRoundPatch_eq_zero (Or.inl rfl) not_exists_isRoundPatch_one_fifteen

/-- All `39` values of `q` in `2 ≤ q ≤ 40` admit a 2-round replacement patch for `c = 15`. -/
theorem card_hasRoundPatch_two_fifteen :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 2 15)).card = 39 :=
  card_hasRoundPatch_eq_thirtyNine (Or.inr rfl) exists_isRoundPatch_two_fifteen

/-- For every remaining offset `c ∈ {2, 4, 5, 6, 7, 8, 9, 10, 11}`, all `39` values of `q` in
`2 ≤ q ≤ 40` admit both 1-round and 2-round replacement patches. -/
theorem card_hasRoundPatch_other {c : ℕ}
    (hc : c ∈ ([2, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ)) :
    ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 c)).card = 39 ∧
      ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 2 c)).card = 39 :=
  ⟨card_hasRoundPatch_eq_thirtyNine (Or.inl rfl) fun hq => (exists_isRoundPatch_other hq hc).1,
   card_hasRoundPatch_eq_thirtyNine (Or.inr rfl) fun hq => (exists_isRoundPatch_other hq hc).2⟩

/-- Complete summary of `d`-round patch existence counts across `2 ≤ q ≤ 40` (`39` parameters)
for all offsets `c ∈ {1, ..., 11, 15}` and `d ∈ {1, 2}`. -/
theorem roundPatch_counts_summary :
    (Finset.Icc 2 40).card = 39 ∧
      ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 1)).card = 32 ∧
      ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 2 1)).card = 39 ∧
      ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 3)).card = 0 ∧
      ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 2 3)).card = 0 ∧
      ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 15)).card = 0 ∧
      ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 2 15)).card = 39 ∧
      ∀ c ∈ ([2, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ),
        ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 1 c)).card = 39 ∧
          ((Finset.Icc 2 40).filter (fun q => hasRoundPatchBool q 2 c)).card = 39 :=
  ⟨card_Icc_two_forty, card_hasRoundPatch_one_one, card_hasRoundPatch_two_one,
    card_hasRoundPatch_one_three, card_hasRoundPatch_two_three,
    card_hasRoundPatch_one_fifteen, card_hasRoundPatch_two_fifteen,
    fun _ hc => card_hasRoundPatch_other hc⟩

end Papers.arxiv_2610_10095

end
