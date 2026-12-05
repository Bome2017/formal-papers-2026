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

public import Papers.arxiv_2610_10095.PatchEngine
import Papers.arxiv_2610_10095.SmallCases

/-!
# Residue-Offset Patches and Soundness for All `q`

Formalizes the eleven residue-offset patches (`c ∈ {1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15}`) from
`amsd_v2_revised.tex` (`arXiv:2610.10095v2`, Section 7.2,
Tables 2–3, Table 6, Appendix B, and Appendix C) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_10095.patchDeletedRounds`, `patchSpec`, `patchMoves`,
  `patchMoves_length`, `patchMoves_two`, `patchMoves_four`, `patch_lengths_table`: explicit patch
  specifications and evaluations.
- `Papers.arxiv_2610_10095.triplingWithPatchMoves_append`, `patch_append`, `patch_append_eq`,
  `patch_perfect`, `triplingWithPatchMoves_append_from`, `patch_append_from`,
  `patch_perfect_from`: extending a perfect sequence for `P = 4 * q + 2` to `3 * P + c`.
- `Papers.arxiv_2610_10095.patch_one_q2_fails`, `patch_fifteen_q2_works`,
  `patch_fifteen_q2_isPerfect`: boundary verification at `q = 2` for `c = 1` and `c = 15`.

## Source correspondence

- Section 7.2 (, Tables `tab:c2`, `tab:c4`): `patchMoves_two`,
  `patchMoves_four`.
- Section 8 (`tab:lengths`): `patchDeletedRounds`, `patchMoves_length`, `patch_lengths_table`.
- Appendix B: `patchSpec`, `patchMoves`, `patch_one_q2_fails`,
  `patch_fifteen_q2_works`.
- Appendix C & Section 12:
  `triplingWithPatchMoves_append`, `patch_append`, `patch_append_eq`, `patch_perfect`,
  `triplingWithPatchMoves_append_from`, `patch_append_from`, `patch_perfect_from`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10095

/-- Number of final tripling rounds deleted by the parametric patch for residue offset `c` (`0`
outside the eleven tabulated offsets). -/
def patchDeletedRounds (c : ℕ) : ℕ :=
  match c with
  | 1 | 15 => 2
  | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => 1
  | _ => 0

@[simp]
theorem patchDeletedRounds_one : patchDeletedRounds 1 = 2 := rfl

@[simp]
theorem patchDeletedRounds_two : patchDeletedRounds 2 = 1 := rfl

@[simp]
theorem patchDeletedRounds_four : patchDeletedRounds 4 = 1 := rfl

@[simp]
theorem patchDeletedRounds_five : patchDeletedRounds 5 = 1 := rfl

@[simp]
theorem patchDeletedRounds_six : patchDeletedRounds 6 = 1 := rfl

@[simp]
theorem patchDeletedRounds_seven : patchDeletedRounds 7 = 1 := rfl

@[simp]
theorem patchDeletedRounds_eight : patchDeletedRounds 8 = 1 := rfl

@[simp]
theorem patchDeletedRounds_nine : patchDeletedRounds 9 = 1 := rfl

@[simp]
theorem patchDeletedRounds_ten : patchDeletedRounds 10 = 1 := rfl

@[simp]
theorem patchDeletedRounds_eleven : patchDeletedRounds 11 = 1 := rfl

@[simp]
theorem patchDeletedRounds_fifteen : patchDeletedRounds 15 = 2 := rfl

/-- Symbolic parametric patch steps for each residue offset
`c ∈ {1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15}` (empty otherwise). -/
def patchSpec (c : ℕ) : List PatchStep :=
  match c with
  | 1 =>
    [ ⟨⟨0, 3⟩, ⟨2, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨6, 6⟩, ⟨0, 1⟩, ⟨6, 5⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨6, 6⟩, ⟨0, 1⟩, ⟨6, 7⟩⟩
    , ⟨⟨0, 2⟩, ⟨3, 4⟩, ⟨6, 8⟩⟩
    , ⟨⟨6, 11⟩, ⟨0, 2⟩, ⟨6, 9⟩⟩
    , ⟨⟨8, 8⟩, ⟨0, 2⟩, ⟨4, 4⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨0, 2⟩, ⟨3, 5⟩, ⟨6, 10⟩⟩
    ]
  | 2 =>
    [ ⟨⟨0, 3⟩, ⟨2, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨6, 6⟩, ⟨0, 1⟩, ⟨6, 5⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨6, 6⟩, ⟨0, 1⟩, ⟨6, 7⟩⟩
    , ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨12, 8⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    ]
  | 4 =>
    [ ⟨⟨0, 3⟩, ⟨2, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨6, 8⟩, ⟨0, 1⟩, ⟨6, 7⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 4⟩, ⟨12, 10⟩⟩
    , ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨12, 8⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨12, 10⟩, ⟨0, 2⟩, ⟨6, 5⟩⟩
    , ⟨⟨12, 8⟩, ⟨0, 1⟩, ⟨12, 9⟩⟩
    ]
  | 5 =>
    [ ⟨⟨0, 3⟩, ⟨2, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨6, 8⟩, ⟨0, 1⟩, ⟨6, 7⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 4⟩, ⟨12, 10⟩⟩
    , ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨12, 8⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨12, 10⟩, ⟨0, 2⟩, ⟨6, 5⟩⟩
    , ⟨⟨12, 10⟩, ⟨0, 1⟩, ⟨12, 11⟩⟩
    , ⟨⟨0, 3⟩, ⟨4, 3⟩, ⟨12, 9⟩⟩
    ]
  | 6 =>
    [ ⟨⟨0, 3⟩, ⟨2, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨6, 8⟩, ⟨0, 1⟩, ⟨6, 7⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨0, 6⟩, ⟨2, 2⟩, ⟨12, 12⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨12, 10⟩⟩
    , ⟨⟨12, 10⟩, ⟨0, 2⟩, ⟨6, 5⟩⟩
    , ⟨⟨12, 7⟩, ⟨0, 1⟩, ⟨12, 8⟩⟩
    , ⟨⟨0, 3⟩, ⟨4, 3⟩, ⟨12, 9⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 1⟩, ⟨12, 11⟩⟩
    ]
  | 7 =>
    [ ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨6, 8⟩, ⟨0, 1⟩, ⟨6, 7⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨0, 6⟩, ⟨2, 2⟩, ⟨12, 12⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨12, 10⟩⟩
    , ⟨⟨12, 10⟩, ⟨0, 2⟩, ⟨6, 5⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 1⟩, ⟨12, 13⟩⟩
    , ⟨⟨0, 3⟩, ⟨4, 3⟩, ⟨12, 9⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 1⟩, ⟨12, 11⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨6, 6⟩⟩
    ]
  | 8 =>
    [ ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨6, 8⟩, ⟨0, 3⟩, ⟨6, 5⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨0, 6⟩, ⟨2, 2⟩, ⟨12, 12⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 3⟩, ⟨12, 9⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨12, 14⟩⟩
    , ⟨⟨0, 2⟩, ⟨6, 5⟩, ⟨12, 10⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 1⟩, ⟨12, 11⟩⟩
    , ⟨⟨12, 14⟩, ⟨0, 2⟩, ⟨6, 7⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 1⟩, ⟨12, 13⟩⟩
    ]
  | 9 =>
    [ ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨6, 8⟩, ⟨0, 3⟩, ⟨6, 5⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨0, 6⟩, ⟨2, 2⟩, ⟨12, 12⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 3⟩, ⟨12, 9⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨12, 9⟩, ⟨0, 2⟩, ⟨12, 11⟩⟩
    , ⟨⟨0, 3⟩, ⟨4, 5⟩, ⟨12, 15⟩⟩
    , ⟨⟨12, 15⟩, ⟨0, 1⟩, ⟨12, 14⟩⟩
    , ⟨⟨12, 14⟩, ⟨0, 2⟩, ⟨6, 7⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 1⟩, ⟨12, 13⟩⟩
    , ⟨⟨0, 2⟩, ⟨6, 5⟩, ⟨12, 10⟩⟩
    ]
  | 10 =>
    [ ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨6, 8⟩, ⟨0, 3⟩, ⟨6, 5⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨0, 6⟩, ⟨2, 2⟩, ⟨12, 12⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 3⟩, ⟨12, 9⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨12, 9⟩, ⟨0, 1⟩, ⟨12, 10⟩⟩
    , ⟨⟨0, 3⟩, ⟨4, 5⟩, ⟨12, 15⟩⟩
    , ⟨⟨12, 15⟩, ⟨0, 1⟩, ⟨12, 14⟩⟩
    , ⟨⟨12, 14⟩, ⟨0, 2⟩, ⟨6, 7⟩⟩
    , ⟨⟨12, 10⟩, ⟨0, 1⟩, ⟨12, 11⟩⟩
    , ⟨⟨0, 4⟩, ⟨3, 4⟩, ⟨12, 16⟩⟩
    , ⟨⟨12, 14⟩, ⟨0, 1⟩, ⟨12, 13⟩⟩
    ]
  | 11 =>
    [ ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨12, 8⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    , ⟨⟨12, 8⟩, ⟨0, 1⟩, ⟨12, 9⟩⟩
    , ⟨⟨0, 6⟩, ⟨2, 2⟩, ⟨12, 12⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨12, 10⟩⟩
    , ⟨⟨12, 10⟩, ⟨0, 2⟩, ⟨6, 5⟩⟩
    , ⟨⟨12, 10⟩, ⟨0, 1⟩, ⟨12, 11⟩⟩
    , ⟨⟨0, 3⟩, ⟨4, 5⟩, ⟨12, 15⟩⟩
    , ⟨⟨12, 15⟩, ⟨0, 2⟩, ⟨12, 13⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨12, 15⟩, ⟨0, 2⟩, ⟨12, 17⟩⟩
    , ⟨⟨0, 4⟩, ⟨3, 4⟩, ⟨12, 16⟩⟩
    , ⟨⟨12, 15⟩, ⟨0, 1⟩, ⟨12, 14⟩⟩
    , ⟨⟨12, 14⟩, ⟨0, 2⟩, ⟨6, 7⟩⟩
    ]
  | 15 =>
    [ ⟨⟨0, 3⟩, ⟨4, 7⟩, ⟨12, 21⟩⟩
    , ⟨⟨12, 21⟩, ⟨0, 1⟩, ⟨12, 20⟩⟩
    , ⟨⟨12, 20⟩, ⟨0, 2⟩, ⟨6, 10⟩⟩
    , ⟨⟨6, 4⟩, ⟨0, 3⟩, ⟨6, 7⟩⟩
    , ⟨⟨0, 6⟩, ⟨2, 3⟩, ⟨12, 18⟩⟩
    , ⟨⟨12, 18⟩, ⟨0, 2⟩, ⟨12, 16⟩⟩
    , ⟨⟨12, 18⟩, ⟨0, 2⟩, ⟨6, 9⟩⟩
    , ⟨⟨6, 4⟩, ⟨0, 1⟩, ⟨6, 5⟩⟩
    , ⟨⟨0, 3⟩, ⟨4, 5⟩, ⟨12, 15⟩⟩
    , ⟨⟨12, 15⟩, ⟨0, 3⟩, ⟨12, 12⟩⟩
    , ⟨⟨12, 16⟩, ⟨0, 2⟩, ⟨6, 8⟩⟩
    , ⟨⟨12, 18⟩, ⟨0, 1⟩, ⟨12, 19⟩⟩
    , ⟨⟨0, 2⟩, ⟨6, 7⟩, ⟨12, 14⟩⟩
    , ⟨⟨12, 18⟩, ⟨0, 1⟩, ⟨12, 17⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 2⟩, ⟨6, 6⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 1⟩, ⟨12, 13⟩⟩
    , ⟨⟨0, 2⟩, ⟨6, 5⟩, ⟨12, 10⟩⟩
    , ⟨⟨12, 12⟩, ⟨0, 1⟩, ⟨12, 11⟩⟩
    , ⟨⟨8, 8⟩, ⟨0, 2⟩, ⟨4, 4⟩⟩
    , ⟨⟨12, 6⟩, ⟨0, 3⟩, ⟨12, 9⟩⟩
    , ⟨⟨0, 4⟩, ⟨3, 2⟩, ⟨12, 8⟩⟩
    , ⟨⟨12, 8⟩, ⟨0, 1⟩, ⟨12, 7⟩⟩
    , ⟨⟨8, 6⟩, ⟨0, 2⟩, ⟨4, 3⟩⟩
    ]
  | _ => []

/-- Concrete move list obtained by evaluating `patchSpec c` at parameter `q`. -/
def patchMoves (c : ℕ) (q : ℤ) : List (ℤ × ℤ) :=
  (patchSpec c).map (fun s => (s.a.eval q, s.b.eval q))

private theorem patchSpec_lengths_all :
    ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ).all
      (fun c => (patchSpec c).length == 4 * patchDeletedRounds c + c) = true := by
  decide

/-- Length of `patchMoves c q` equals `4 * patchDeletedRounds c + c` for every tabulated
offset `c`. -/
theorem patchMoves_length {c : ℕ}
    (hc : c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ)) (q : ℤ) :
    (patchMoves c q).length = 4 * patchDeletedRounds c + c := by
  have h := List.all_eq_true.mp patchSpec_lengths_all c hc
  rw [beq_iff_eq] at h
  simpa [patchMoves, List.length_map] using h

/-- Explicit moves of the representative `c = 2` patch. -/
theorem patchMoves_two (q : ℤ) :
    patchMoves 2 q =
      [ (3, 2 * q + 2), (6 * q + 6, 1), (8 * q + 6, 2), (6 * q + 6, 1),
        (4, 3 * q + 2), (12 * q + 8, 1) ] := by
  simp [patchMoves, patchSpec]

/-- Explicit moves of the `c = 4` patch. -/
theorem patchMoves_four (q : ℤ) :
    patchMoves 4 q =
      [ (3, 2 * q + 2), (6 * q + 8, 1), (8 * q + 6, 2), (12 * q + 6, 4),
        (4, 3 * q + 2), (12 * q + 8, 1), (12 * q + 10, 2), (12 * q + 8, 1) ] := by
  simp [patchMoves, patchSpec]

/-- Tabulated deleted round counts and patch lengths for all eleven offsets. -/
theorem patch_lengths_table :
    ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ).map
      (fun c => (patchDeletedRounds c, (patchSpec c).length)) =
      [ (2, 9), (1, 6), (1, 8), (1, 9), (1, 10), (1, 11),
        (1, 12), (1, 13), (1, 14), (1, 15), (2, 23) ] := by
  decide

/-- Symbolic verification of all ten non-`1` residue-offset patches for `q ≥ 2`. -/
theorem checkPatchSpec_all_nonOne :
    ([2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ).all
      (fun c => checkPatchSpec 2 c (patchDeletedRounds c) (patchSpec c)) = true := by
  decide

/-- Symbolic verification of the `c = 1` residue-offset patch for `q ≥ 3`. -/
theorem checkPatchSpec_one :
    checkPatchSpec 3 1 (patchDeletedRounds 1) (patchSpec 1) = true := by
  decide

/-- General extension lemma: appending the kept `P / 2 - d` tripling rounds and a verified
symbolic patch to a perfect sequence `base` for `P = 4 * q + 2` from any starting integer `s`
yields a perfect sequence from `s` for `3 * P + c`. -/
theorem triplingWithPatchMoves_append_from {s : ℤ} {P q c d : ℕ} {qMin : ℤ}
    {specs : List PatchStep} (hP : P = 4 * q + 2)
    (hcheck : checkPatchSpec qMin c d specs = true) (hq : qMin ≤ (q : ℤ))
    {base : List (ℤ × ℤ)} (hbase : IsPerfect s P base) :
    IsPerfect s (3 * P + c)
      (base ++ triplingPrefix P (P / 2 - d) ++
        specs.map (fun st => (st.a.eval q, st.b.eval q))) := by
  have hd : d = 1 ∨ d = 2 := deletedRounds_of_checkPatchSpec hcheck
  have hslen : specs.length = 4 * d + c := length_of_checkPatchSpec hcheck
  have hqMin2 : 2 ≤ qMin := qMin_le_of_checkPatchSpec hcheck
  have hq2 : 2 ≤ q := by omega
  rw [isPerfect_eq, isPerfectCycle_iff_eq_Icc] at hbase ⊢
  rcases hbase with ⟨hs1, hsP, hlen, hrun⟩
  refine ⟨hs1, by omega, ?_, ?_⟩
  · rw [List.length_append, List.length_append, hlen, triplingPrefix_length, List.length_map, hslen]
    omega
  · rw [List.append_assoc, runMoves_append, hrun, Option.bind_some, Nat.zero_add, hlen]
    rw [← Nat.zero_add (P - 1), ← runMoves_shift_add]
    rw [runMoves_shift_mod4 (show (0 + (P - 1)) % 4 = 1 % 4 by omega)]
    rw [runMoves_append]
    have htri := runMoves_triplingPrefix (P := P) (k := P / 2 - d) (by omega) (by omega)
      (by omega) (by omega)
    rw [htri, Option.bind_some, Nat.zero_add, triplingPrefix_length]
    rw [← Nat.zero_add (4 * (P / 2 - d)), ← runMoves_shift_add,
      runMoves_shift_mod4 (show (1 + 4 * (P / 2 - d)) % 4 = 1 % 4 by omega)]
    subst hP
    rw [runMoves_of_checkPatchSpec hcheck hq]
    congr 2
    push_cast
    omega

/-- Specialization of `triplingWithPatchMoves_append_from` to starting integer `s = 2`. -/
theorem triplingWithPatchMoves_append {P q c d : ℕ} {qMin : ℤ} {specs : List PatchStep}
    (hP : P = 4 * q + 2) (hcheck : checkPatchSpec qMin c d specs = true)
    (hq : qMin ≤ (q : ℤ)) {base : List (ℤ × ℤ)} (hbase : IsPerfect 2 P base) :
    IsPerfect 2 (3 * P + c)
      (base ++ triplingPrefix P (P / 2 - d) ++
        specs.map (fun st => (st.a.eval q, st.b.eval q))) :=
  triplingWithPatchMoves_append_from hP hcheck hq hbase

/-- Constructive patch extension from any starting integer `s`: extending any perfect sequence
`base` for `4 * q + 2` from `s` by the kept tripling prefix and `patchMoves c q` yields a perfect
sequence from `s` for `3 * (4 * q + 2) + c`. -/
theorem patch_append_from {s : ℤ} {q c : ℕ}
    (hc : c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ))
    (hq : (if c = 1 then 3 else 2) ≤ q) {base : List (ℤ × ℤ)}
    (hbase : IsPerfect s (4 * q + 2) base) :
    IsPerfect s (3 * (4 * q + 2) + c)
      (base ++ triplingPrefix (4 * q + 2) ((4 * q + 2) / 2 - patchDeletedRounds c) ++
        patchMoves c q) := by
  by_cases h1 : c = 1
  · subst h1
    simp only [↓reduceIte] at hq
    exact triplingWithPatchMoves_append_from rfl checkPatchSpec_one (by exact_mod_cast hq) hbase
  · have hmem : c ∈ ([2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with rfl | hc'
      · exact False.elim (h1 rfl)
      · exact hc'
    simp only [h1, ↓reduceIte] at hq
    have hcheck := List.all_eq_true.mp checkPatchSpec_all_nonOne c hmem
    exact triplingWithPatchMoves_append_from rfl hcheck (by exact_mod_cast hq) hbase

/-- Constructive patch extension from `2`: extending any perfect sequence `base` for `4 * q + 2`
by the kept tripling prefix and `patchMoves c q` yields a perfect sequence for
`3 * (4 * q + 2) + c`. -/
theorem patch_append {q c : ℕ}
    (hc : c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ))
    (hq : (if c = 1 then 3 else 2) ≤ q) {base : List (ℤ × ℤ)}
    (hbase : IsPerfect 2 (4 * q + 2) base) :
    IsPerfect 2 (3 * (4 * q + 2) + c)
      (base ++ triplingPrefix (4 * q + 2) ((4 * q + 2) / 2 - patchDeletedRounds c) ++
        patchMoves c q) :=
  patch_append_from hc hq hbase

/-- Constructive patch extension phrased directly with parameter `P = 4 * q + 2`: replacing the
final `patchDeletedRounds c` rounds of tripling for `P` by `patchMoves c q` extends a perfect
sequence `base` from `2` for `P` to a perfect sequence for `3 * P + c`. -/
theorem patch_append_eq {P q c : ℕ} (hP : P = 4 * q + 2)
    (hc : c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ))
    (hq : (if c = 1 then 3 else 2) ≤ q) {base : List (ℤ × ℤ)}
    (hbase : IsPerfect 2 P base) :
    IsPerfect 2 (3 * P + c)
      (base ++ triplingPrefix P (P / 2 - patchDeletedRounds c) ++ patchMoves c q) := by
  subst hP
  exact patch_append hc hq hbase

/-- Existence form of patch extension from any starting integer `s`. -/
theorem patch_perfect_from {s : ℤ} {P q c : ℕ} (hP : P = 4 * q + 2)
    (hc : c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ))
    (hq : (if c = 1 then 3 else 2) ≤ q) (hex : ∃ moves, IsPerfect s P moves) :
    ∃ moves, IsPerfect s (3 * P + c) moves := by
  subst hP
  obtain ⟨base, hbase⟩ := hex
  exact ⟨_, patch_append_from hc hq hbase⟩

/-- Existence form of patch extension from `2`: for `P = 4 * q + 2`, any tabulated offset `c`,
and `q ≥ 3` (when `c = 1`) or `q ≥ 2` (otherwise), if `P` has a perfect sequence from `2`, then
so does `3 * P + c`. -/
theorem patch_perfect {P q c : ℕ} (hP : P = 4 * q + 2)
    (hc : c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15] : List ℕ))
    (hq : (if c = 1 then 3 else 2) ≤ q) (hex : ∃ moves, IsPerfect 2 P moves) :
    ∃ moves, IsPerfect 2 (3 * P + c) moves :=
  patch_perfect_from hP hc hq hex

/-- Sharpness of the `q ≥ 3` bound for `c = 1`: at `q = 2` (`P = 10`), move 3 of `patchMoves 1 2`
tries to divide `8 * 2 + 6 = 22 = H + 7`, which was removed by deleting two tripling rounds. -/
theorem patch_one_q2_fails :
    runMoves 1 0 (triplingState 10 3) (patchMoves 1 2) = none := by
  have hst : triplingState 10 3 =
      Finset.Icc (1 : ℤ) 30 \ {11, 12, 17, 18, 19, 20, 21, 22} :=
    triplingState_drop_two (P := 10) (q := 2) rfl (by omega)
  let s0 := triplingState 10 3
  have h1 : (1 : ℤ) ∈ s0 := by simp [s0, hst]
  have h3 : (3 : ℤ) ∈ s0 := by simp [s0, hst]
  have h6 : (6 : ℤ) ∈ s0 := by simp [s0, hst]
  have h22 : (22 : ℤ) ∉ s0 := by simp [s0, hst]
  have hr1 : stepMove (Op.cycle 1 0) s0 (3, 6) = some (insert 18 s0) := by
    rw [Op.cycle_eq_mul_of_mod (by decide)]
    exact stepMove_mul_of_mem h3 h6
  let s1 := insert (18 : ℤ) s0
  have hr2 : stepMove (Op.cycle 1 1) s1 (18, 1) = some (insert 17 s1) := by
    rw [Op.cycle_eq_sub_of_mod (by decide)]
    exact stepMove_sub_of_mem (Finset.mem_insert_self 18 s0) (Finset.mem_insert_of_mem h1)
  let s2 := insert (17 : ℤ) s1
  have hr3 : stepMove (Op.cycle 1 2) s2 (22, 2) = none := by
    cases h : stepMove (Op.cycle 1 2) s2 (22, 2) with
    | none => rfl
    | some s3 =>
      exfalso
      obtain ⟨h22_mem, _⟩ := stepMove_eq_some_iff.mp h
      simp only [s2, s1, Finset.mem_insert] at h22_mem
      rcases h22_mem with h17 | h18 | hmem
      · omega
      · omega
      · exact h22 hmem
  have hmoves : patchMoves 1 2 =
      [(3, 6), (18, 1), (22, 2), (18, 1), (2, 10), (23, 2), (24, 2), (30, 1), (2, 11)] := by
    simp [patchMoves, patchSpec]
  change runMoves 1 0 s0 (patchMoves 1 2) = none
  rw [hmoves, runMoves_cons_of_step hr1, runMoves_cons_of_step hr2, runMoves_cons, hr3]
  rfl

/-- At `q = 2` (`P = 10`), `patchMoves 15 2` succeeds from `triplingState 10 3`, because line 3
constructs `H + 7 = 22` before line 23 divides `22 / 2`. -/
theorem patch_fifteen_q2_works :
    runMoves 1 0 (triplingState 10 3) (patchMoves 15 2) = some (Finset.Icc 1 45) := by
  have hcheck := List.all_eq_true.mp checkPatchSpec_all_nonOne 15 (by decide)
  have hrun := runMoves_of_checkPatchSpec hcheck (q := 2) (by omega)
  simpa [patchMoves] using hrun

/-- Explicit `IsPerfect 2 45` witness via `P = 10` (`q = 2`) and the `c = 15` patch. -/
theorem patch_fifteen_q2_isPerfect : ∃ moves, IsPerfect 2 45 moves :=
  ⟨_, patch_append (q := 2) (c := 15) (by decide) (by decide) isPerfect_ten⟩

end Papers.arxiv_2610_10095

end
