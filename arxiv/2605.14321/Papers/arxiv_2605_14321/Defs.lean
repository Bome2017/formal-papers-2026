module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Hikaru Manabe, Ryohei
   Miyadera, "A Subtraction Nim with a Pass", arXiv:2605.14321,
   https://arxiv.org/abs/2605.14321. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Subtraction

/-!
# Subtraction Nim with a Pass: Definitions, Recurrences, and Word Blocks

This module sets up the definitions, Grundy-number recurrences, P/N-position equivalences, and
pattern words for *A Subtraction Nim with a Pass* (`arXiv:2605.14321`) inside
`namespace Papers.arxiv_2605_14321`, built directly on `Digraph.subtraction`, `Digraph.withPass`,
and `Digraph.IsReverseMex` from `PaperLib.Combinatorics.ImpartialGame.Subtraction`.

## Main declarations

- `subtractionSet`, `subtractionNim`, `grundyNoPass`, `hasReverseMex`,
  `grundyNoPass_eq_zero_iff_isPPosition`
- `subtractionNimPass`, `grundyWithPass`, `grundyWithPass_zero`, `grundyWithPass_one_zero`,
  `grundyWithPass_one_eq_mex`, `grundyWithPass_one_four_n_add_two_le`,
  `subtractionNimPassSink`, `grundyWithPassSink`
- `wordA`, `wordB`, `wordC`, `wordD`, `wordE`, `wordF`, `wordG`, `wordP`, `wordQ`, `wordR`,
  `wordS`, `wordPow`, `initialPatternWord`, `periodicPatternWord`

## Source correspondence

- `subtraction.tex`:
  - `\label{defofgame}` (L121–126) & `\label{defofmove}` (L183–187): `subtractionSet`,
    `subtractionNim`.
  - `\label{NPpositions}` (L152–155), `\label{defofmexgrundy}` (L163–168),
    `\label{theoremofsumg}` (L170–173), `\label{defofgrundy}` (L189–201): `grundyNoPass`,
    `grundy_eq_zero_iff_isPPosition_general`, `grundyNoPass_eq_zero_iff_isPPosition`.
  - `\label{inversemex}` (L209–212): `hasReverseMex`.
  - `\label{subtractionsmallpass}` (L501–503) & `\label{calgrundy1}` (L511):
    `subtractionNimPass`, `grundyWithPass`, `grundyWithPass_one_four_n_add_two_le`.
  - `\label{defofabcdedfg11}` (L611–613) & Example (L615–618): `wordA`, `wordB`, `wordC`, `wordD`,
    `wordE`, `wordF`, `wordG`, `wordPow`, `initialPatternWord`.
  - `\label{defofabcdedfg}` (L896–898): `wordP`, `wordQ`, `wordR`, `wordS`,
    `periodicPatternWord`.

## Formalization Notes

- `subtraction.tex:103, 498` describes the one-time pass as unavailable from "terminal positions",
  whereas `subtraction.tex:511, 539, 641-642` uses the pass-eligibility rule `0 < x` (allowing
  a pass at `x = 1` where `G(1, 1) = mex({G(1, 0)}) = 1` despite `1` having no subtraction
  move). We define `subtractionNimPass` with `0 < ·` and also provide `subtractionNimPassSink`
  for the literal sink-forbidden witness in `PassInitial.lean`.
-/

public section

namespace Papers.arxiv_2605_14321

/-! ### 1. General impartial-game theorem and subtraction Nim without pass -/

/-- General Sprague–Grundy zero characterization on any well-founded out-locally finite game
digraph `G : Digraph V`. -/
theorem grundy_eq_zero_iff_isPPosition_general {V : Type*} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (g : V) :
    G.grundy hwf hfin g = 0 ↔ G.IsPPosition hwf g :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- The three-element subtraction set `{2, 4 * n, 4 * n + 2}`. -/
def subtractionSet (n : ℕ) : Finset ℕ :=
  {2, 4 * n, 4 * n + 2}

/-- Definitional unfolding of `subtractionSet`. -/
lemma subtractionSet_def (n : ℕ) : subtractionSet n = {2, 4 * n, 4 * n + 2} := by rfl

/-- Membership characterization for `subtractionSet n`. -/
@[simp, grind =]
theorem mem_subtractionSet {n s : ℕ} :
    s ∈ subtractionSet n ↔ s = 2 ∨ s = 4 * n ∨ s = 4 * n + 2 := by
  simp only [subtractionSet_def, Finset.mem_insert, Finset.mem_singleton]

/-- Every element of `subtractionSet n` is positive when `1 ≤ n`. -/
@[simp]
theorem filter_pos_subtractionSet {n : ℕ} (hn : 1 ≤ n) :
    (subtractionSet n).filter (0 < ·) = subtractionSet n := by
  ext s
  simp only [Finset.mem_filter, mem_subtractionSet, and_iff_left_iff_imp]
  rintro (rfl | rfl | rfl) <;> omega

/-- Filtered move sizes when `x < 2` (and `1 ≤ n`). -/
theorem filter_subtractionSet_lt_two {n x : ℕ} (hn : 1 ≤ n) (hx : x < 2) :
    (subtractionSet n).filter (fun s ↦ 0 < s ∧ s ≤ x) = ∅ := by
  ext s
  simp only [Finset.mem_filter, mem_subtractionSet, Finset.notMem_empty, iff_false, not_and]
  rintro (rfl | rfl | rfl) _ <;> omega

/-- Filtered move sizes when `2 ≤ x < 4 * n`. -/
theorem filter_subtractionSet_two_le_lt {n x : ℕ} (hx2 : 2 ≤ x) (hx4n : x < 4 * n) :
    (subtractionSet n).filter (fun s ↦ 0 < s ∧ s ≤ x) = {2} := by
  ext s
  simp only [Finset.mem_filter, mem_subtractionSet, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, _, hsle⟩
    · rfl
    · omega
    · omega
  · rintro rfl
    exact ⟨.inl rfl, by omega, hx2⟩

/-- Filtered move sizes when `4 * n ≤ x < 4 * n + 2` (and `1 ≤ n`). -/
theorem filter_subtractionSet_four_n_le_lt {n x : ℕ} (hn : 1 ≤ n)
    (hx4n : 4 * n ≤ x) (hx4n2 : x < 4 * n + 2) :
    (subtractionSet n).filter (fun s ↦ 0 < s ∧ s ≤ x) = {2, 4 * n} := by
  ext s
  simp only [Finset.mem_filter, mem_subtractionSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, _, hsle⟩
    · exact .inl rfl
    · exact .inr rfl
    · omega
  · rintro (rfl | rfl)
    · exact ⟨.inl rfl, by omega, by omega⟩
    · exact ⟨.inr (.inl rfl), by omega, hx4n⟩

/-- Filtered move sizes when `4 * n + 2 ≤ x` (and `1 ≤ n`). -/
theorem filter_subtractionSet_four_n_add_two_le {n x : ℕ} (hn : 1 ≤ n) (hx : 4 * n + 2 ≤ x) :
    (subtractionSet n).filter (fun s ↦ 0 < s ∧ s ≤ x) = {2, 4 * n, 4 * n + 2} := by
  ext s
  simp only [Finset.mem_filter, mem_subtractionSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, _, _⟩; exact h
  · rintro (rfl | rfl | rfl) <;> exact ⟨by simp, by omega, by omega⟩

/-- The subtraction Nim digraph on `ℕ` with subtraction set `{2, 4 * n, 4 * n + 2}`. -/
def subtractionNim (n : ℕ) : Digraph ℕ :=
  Digraph.subtraction (subtractionSet n)

/-- Definitional unfolding of `subtractionNim`. -/
lemma subtractionNim_def (n : ℕ) :
    subtractionNim n = Digraph.subtraction (subtractionSet n) := by rfl

/-- Reverse-move well-foundedness of `subtractionNim n`. -/
theorem subtractionNim_wellFounded_flip (n : ℕ) : WellFounded (flip (subtractionNim n).Adj) := by
  rw [subtractionNim_def]
  exact Digraph.subtraction_wellFounded_flip _

/-- Out-local finiteness of `subtractionNim n`. -/
theorem subtractionNim_isOutLocallyFinite (n : ℕ) : (subtractionNim n).IsOutLocallyFinite := by
  rw [subtractionNim_def]
  exact Digraph.subtraction_isOutLocallyFinite _

/-- Adjacency characterization in `subtractionNim n`. -/
@[simp, grind =]
theorem subtractionNim_adj_iff {n x y : ℕ} :
    (subtractionNim n).Adj x y ↔
      (2 ≤ x ∧ y = x - 2) ∨ (1 ≤ n ∧ 4 * n ≤ x ∧ y = x - 4 * n) ∨
        (4 * n + 2 ≤ x ∧ y = x - (4 * n + 2)) := by
  rw [subtractionNim_def, Digraph.subtraction_adj_iff]
  constructor
  · rintro ⟨s, hs, hspos, hsle, rfl⟩
    rcases mem_subtractionSet.mp hs with rfl | rfl | rfl
    · exact .inl ⟨hsle, rfl⟩
    · exact .inr (.inl ⟨by omega, hsle, rfl⟩)
    · exact .inr (.inr ⟨hsle, rfl⟩)
  · rintro (⟨h2, rfl⟩ | ⟨hn, h4n, rfl⟩ | ⟨h4n2, rfl⟩)
    · exact ⟨2, by simp, by omega, h2, rfl⟩
    · exact ⟨4 * n, by simp, by omega, h4n, rfl⟩
    · exact ⟨4 * n + 2, by simp, by omega, h4n2, rfl⟩

/-- The Grundy function `G(x)` of `subtractionNim n`. -/
noncomputable def grundyNoPass (n x : ℕ) : ℕ :=
  (subtractionNim n).grundy (subtractionNim_wellFounded_flip n)
    (subtractionNim_isOutLocallyFinite n) x

/-- Definitional unfolding of `grundyNoPass`. -/
lemma grundyNoPass_def (n x : ℕ) :
    grundyNoPass n x =
      (subtractionNim n).grundy (subtractionNim_wellFounded_flip n)
        (subtractionNim_isOutLocallyFinite n) x := by rfl

/-- At `x = 0`, `grundyNoPass n 0 = 0`. -/
@[simp, grind =]
theorem grundyNoPass_zero (n : ℕ) : grundyNoPass n 0 = 0 := by
  rw [grundyNoPass_def]
  change (Digraph.subtraction (subtractionSet n)).grundy _ _ 0 = 0
  exact Digraph.grundy_subtraction_zero _

/-- General `Finset.mex` recurrence for `grundyNoPass n x`. -/
theorem grundyNoPass_eq_mex (n x : ℕ) :
    grundyNoPass n x =
      (((subtractionSet n).filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
        grundyNoPass n (x - s)).mex := by
  rw [grundyNoPass_def]
  change (Digraph.subtraction (subtractionSet n)).grundy _ _ x =
    (((subtractionSet n).filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
      (Digraph.subtraction (subtractionSet n)).grundy _ _ (x - s)).mex
  exact Digraph.grundy_subtraction_eq_mex (subtractionSet n) x

/-- When `1 ≤ n` and `x < 2`, `grundyNoPass n x = 0`. -/
theorem grundyNoPass_lt_two {n x : ℕ} (hn : 1 ≤ n) (hx : x < 2) :
    grundyNoPass n x = 0 := by
  rw [grundyNoPass_eq_mex, filter_subtractionSet_lt_two hn hx, Finset.image_empty]
  exact Finset.mex_empty

/-- When `2 ≤ x < 4 * n`, `grundyNoPass n x = mex {grundyNoPass n (x - 2)}`. -/
theorem grundyNoPass_two_le_lt {n x : ℕ} (hx2 : 2 ≤ x) (hx4n : x < 4 * n) :
    grundyNoPass n x = ({grundyNoPass n (x - 2)} : Finset ℕ).mex := by
  rw [grundyNoPass_eq_mex, filter_subtractionSet_two_le_lt hx2 hx4n, Finset.image_singleton]

/-- When `1 ≤ n` and `4 * n ≤ x < 4 * n + 2`,
`grundyNoPass n x = mex {grundyNoPass n (x - 2), grundyNoPass n (x - 4 * n)}`. -/
theorem grundyNoPass_four_n_le_lt {n x : ℕ} (hn : 1 ≤ n)
    (hx4n : 4 * n ≤ x) (hx4n2 : x < 4 * n + 2) :
    grundyNoPass n x =
      ({grundyNoPass n (x - 2), grundyNoPass n (x - 4 * n)} : Finset ℕ).mex := by
  rw [grundyNoPass_eq_mex, filter_subtractionSet_four_n_le_lt hn hx4n hx4n2]
  simp only [Finset.image_insert, Finset.image_singleton]

/-- When `1 ≤ n` and `4 * n + 2 ≤ x`,
`grundyNoPass n x = mex {grundyNoPass n (x - 2), grundyNoPass n (x - 4 * n),
  grundyNoPass n (x - (4 * n + 2))}`. -/
theorem grundyNoPass_four_n_add_two_le {n x : ℕ} (hn : 1 ≤ n) (hx : 4 * n + 2 ≤ x) :
    grundyNoPass n x =
      ({grundyNoPass n (x - 2), grundyNoPass n (x - 4 * n),
        grundyNoPass n (x - (4 * n + 2))} : Finset ℕ).mex := by
  rw [grundyNoPass_eq_mex, filter_subtractionSet_four_n_add_two_le hn hx]
  simp only [Finset.image_insert, Finset.image_singleton]

/-- `grundyNoPass n x = 0` if and only if `x` is a P-position of `subtractionNim n`. -/
theorem grundyNoPass_eq_zero_iff_isPPosition (n x : ℕ) :
    grundyNoPass n x = 0 ↔
      (subtractionNim n).IsPPosition (subtractionNim_wellFounded_flip n) x :=
  grundy_eq_zero_iff_isPPosition_general _ _ x

/-- The global reverse-mex property for `subtractionNim n`. -/
def hasReverseMex (n : ℕ) : Prop :=
  Digraph.IsReverseMex (subtractionSet n) (grundyNoPass n)

/-- Definitional unfolding of `hasReverseMex`. -/
lemma hasReverseMex_def (n : ℕ) :
    hasReverseMex n = Digraph.IsReverseMex (subtractionSet n) (grundyNoPass n) := by rfl

/-- Concrete three-term `Finset.mex` characterization of `hasReverseMex n` when `1 ≤ n`. -/
theorem hasReverseMex_iff {n : ℕ} (hn : 1 ≤ n) :
    hasReverseMex n ↔
      ∀ x : ℕ, grundyNoPass n x =
        ({grundyNoPass n (x + 2), grundyNoPass n (x + 4 * n),
          grundyNoPass n (x + 4 * n + 2)} : Finset ℕ).mex := by
  rw [hasReverseMex_def, Digraph.isReverseMex_def]
  refine forall_congr' fun x ↦ ?_
  rw [Digraph.isReverseMexAt_def, filter_pos_subtractionSet hn, subtractionSet_def]
  simp only [Finset.image_insert, Finset.image_singleton, add_assoc]

/-! ### 2. Subtraction Nim with a one-time pass -/

/-- The subtraction Nim digraph with a one-time pass: positions `(x, b)` with `b : Bool`
indicating whether the pass is available, where passing `(x, true) → (x, false)` is available
for all nonempty piles `0 < x`. -/
def subtractionNimPass (n : ℕ) : Digraph (ℕ × Bool) :=
  (subtractionNim n).withPass (0 < ·)

/-- Definitional unfolding of `subtractionNimPass`. -/
lemma subtractionNimPass_def (n : ℕ) :
    subtractionNimPass n = (subtractionNim n).withPass (0 < ·) := by rfl

/-- Reverse-move well-foundedness of `subtractionNimPass n`. -/
theorem subtractionNimPass_wellFounded_flip (n : ℕ) :
    WellFounded (flip (subtractionNimPass n).Adj) := by
  rw [subtractionNimPass_def]
  exact Digraph.withPass_wellFounded_flip (0 < ·) (subtractionNim_wellFounded_flip n)

/-- Out-local finiteness of `subtractionNimPass n`. -/
theorem subtractionNimPass_isOutLocallyFinite (n : ℕ) :
    (subtractionNimPass n).IsOutLocallyFinite := by
  rw [subtractionNimPass_def]
  exact (subtractionNim_isOutLocallyFinite n).withPass (0 < ·)

/-- The Grundy function `G(x, p)` of `subtractionNimPass n` for `x : ℕ` and `p : Fin 2`
(`p = 0` when the pass is already spent, `p = 1` when the pass is available). -/
noncomputable def grundyWithPass (n x : ℕ) (p : Fin 2) : ℕ :=
  (subtractionNimPass n).grundy
    (subtractionNimPass_wellFounded_flip n)
    (subtractionNimPass_isOutLocallyFinite n)
    (x, decide (p = 1))

/-- Definitional unfolding of `grundyWithPass`. -/
lemma grundyWithPass_def (n x : ℕ) (p : Fin 2) :
    grundyWithPass n x p =
      (subtractionNimPass n).grundy
        (subtractionNimPass_wellFounded_flip n)
        (subtractionNimPass_isOutLocallyFinite n)
        (x, decide (p = 1)) := by rfl

/-- When `p = 0` (pass unavailable), `grundyWithPass n x 0` coincides with `grundyNoPass n x`. -/
@[simp, grind =]
theorem grundyWithPass_zero (n x : ℕ) : grundyWithPass n x 0 = grundyNoPass n x := by
  rw [grundyWithPass_def, grundyNoPass_def]
  change ((subtractionNim n).withPass (0 < ·)).grundy _ _ (x, false) =
    (subtractionNim n).grundy _ _ x
  exact Digraph.grundy_withPass_false x

/-- At `x = 0` with pass flag `1`, no pass or subtraction move is possible, so
`grundyWithPass n 0 1 = 0`. -/
@[simp, grind =]
theorem grundyWithPass_one_zero (n : ℕ) : grundyWithPass n 0 1 = 0 := by
  rw [grundyWithPass_def]
  change ((Digraph.subtraction (subtractionSet n)).withPass (0 < ·)).grundy _ _ (0, true) = 0
  rw [Digraph.grundy_subtraction_withPass_true_eq_mex_of_not_canPass (subtractionSet n) (0 < ·)
    (Nat.lt_irrefl 0)]
  have hfilt : (subtractionSet n).filter (fun s ↦ 0 < s ∧ s ≤ 0) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; omega
  rw [hfilt, Finset.image_empty]
  exact Finset.mex_empty

/-- General `Finset.mex` recurrence for `grundyWithPass n x 1` when `0 < x`. -/
theorem grundyWithPass_one_eq_mex {n x : ℕ} (hx : 0 < x) :
    grundyWithPass n x 1 =
      (insert (grundyNoPass n x)
        (((subtractionSet n).filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
          grundyWithPass n (x - s) 1)).mex := by
  rw [grundyWithPass_def, grundyNoPass_def]
  change ((Digraph.subtraction (subtractionSet n)).withPass (0 < ·)).grundy _ _ (x, true) =
    (insert ((Digraph.subtraction (subtractionSet n)).grundy _ _ x)
      (((subtractionSet n).filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦
        ((Digraph.subtraction (subtractionSet n)).withPass (0 < ·)).grundy _ _
          (x - s, true))).mex
  exact Digraph.grundy_subtraction_withPass_true_eq_mex_of_canPass (subtractionSet n) (0 < ·) hx

/-- At `x = 1` with `1 ≤ n`, `grundyWithPass n 1 1 = 1` (passing to `(1, 0)`). -/
theorem grundyWithPass_one_one {n : ℕ} (hn : 1 ≤ n) : grundyWithPass n 1 1 = 1 := by
  rw [grundyWithPass_one_eq_mex Nat.one_pos, filter_subtractionSet_lt_two hn (by omega),
    Finset.image_empty, grundyNoPass_lt_two hn (by omega)]
  exact Finset.mex_singleton_zero

/-- For `2 ≤ x < 4 * n`,
`grundyWithPass n x 1 = mex {grundyNoPass n x, grundyWithPass n (x - 2) 1}`. -/
theorem grundyWithPass_one_two_le_lt {n x : ℕ} (hx2 : 2 ≤ x) (hx4n : x < 4 * n) :
    grundyWithPass n x 1 = ({grundyNoPass n x, grundyWithPass n (x - 2) 1} : Finset ℕ).mex := by
  rw [grundyWithPass_one_eq_mex (by omega), filter_subtractionSet_two_le_lt hx2 hx4n,
    Finset.image_singleton]

/-- For `1 ≤ n` and `4 * n ≤ x < 4 * n + 2`,
`grundyWithPass n x 1 = mex {grundyNoPass n x, grundyWithPass n (x - 2) 1,
  grundyWithPass n (x - 4 * n) 1}`. -/
theorem grundyWithPass_one_four_n_le_lt {n x : ℕ} (hn : 1 ≤ n)
    (hx4n : 4 * n ≤ x) (hx4n2 : x < 4 * n + 2) :
    grundyWithPass n x 1 =
      ({grundyNoPass n x, grundyWithPass n (x - 2) 1,
        grundyWithPass n (x - 4 * n) 1} : Finset ℕ).mex := by
  rw [grundyWithPass_one_eq_mex (by omega), filter_subtractionSet_four_n_le_lt hn hx4n hx4n2]
  simp only [Finset.image_insert, Finset.image_singleton]

/-- For `1 ≤ n` and `4 * n + 2 ≤ x`,
`grundyWithPass n x 1 = mex {grundyNoPass n x, grundyWithPass n (x - 2) 1,
  grundyWithPass n (x - 4 * n) 1, grundyWithPass n (x - (4 * n + 2)) 1}`. -/
theorem grundyWithPass_one_four_n_add_two_le {n x : ℕ} (hn : 1 ≤ n) (hx : 4 * n + 2 ≤ x) :
    grundyWithPass n x 1 =
      ({grundyNoPass n x, grundyWithPass n (x - 2) 1,
        grundyWithPass n (x - 4 * n) 1,
        grundyWithPass n (x - (4 * n + 2)) 1} : Finset ℕ).mex := by
  rw [grundyWithPass_one_eq_mex (by omega), filter_subtractionSet_four_n_add_two_le hn hx]
  simp only [Finset.image_insert, Finset.image_singleton]

/-- `grundyWithPass n x p = 0` if and only if `(x, decide (p = 1))` is a P-position of
`subtractionNimPass n`. -/
theorem grundyWithPass_eq_zero_iff_isPPosition (n x : ℕ) (p : Fin 2) :
    grundyWithPass n x p = 0 ↔
      (subtractionNimPass n).IsPPosition
        (subtractionNimPass_wellFounded_flip n)
        (x, decide (p = 1)) :=
  grundy_eq_zero_iff_isPPosition_general _ _ (x, decide (p = 1))

/-- Alternative pass-move digraph forbidding passes at all underlying sinks `x < 2` (rather than
only at `x = 0`), witnessing the sink-forbidden vs positive-heap pass convention. -/
def subtractionNimPassSink (n : ℕ) : Digraph (ℕ × Bool) :=
  (subtractionNim n).withPass (fun x ↦ ¬ (subtractionNim n).IsSink x)

/-- Definitional unfolding of `subtractionNimPassSink`. -/
lemma subtractionNimPassSink_def (n : ℕ) :
    subtractionNimPassSink n =
      (subtractionNim n).withPass (fun x ↦ ¬ (subtractionNim n).IsSink x) := by rfl

/-- Reverse-move well-foundedness of `subtractionNimPassSink n`. -/
theorem subtractionNimPassSink_wellFounded_flip (n : ℕ) :
    WellFounded (flip (subtractionNimPassSink n).Adj) := by
  rw [subtractionNimPassSink_def]
  exact Digraph.withPass_wellFounded_flip _ (subtractionNim_wellFounded_flip n)

/-- Out-local finiteness of `subtractionNimPassSink n`. -/
theorem subtractionNimPassSink_isOutLocallyFinite (n : ℕ) :
    (subtractionNimPassSink n).IsOutLocallyFinite := by
  rw [subtractionNimPassSink_def]
  exact (subtractionNim_isOutLocallyFinite n).withPass _

/-- Grundy function for the sink-forbidden pass variant `subtractionNimPassSink n`. -/
noncomputable def grundyWithPassSink (n x : ℕ) (p : Fin 2) : ℕ :=
  (subtractionNimPassSink n).grundy
    (subtractionNimPassSink_wellFounded_flip n)
    (subtractionNimPassSink_isOutLocallyFinite n)
    (x, decide (p = 1))

/-- Definitional unfolding of `grundyWithPassSink`. -/
lemma grundyWithPassSink_def (n x : ℕ) (p : Fin 2) :
    grundyWithPassSink n x p =
      (subtractionNimPassSink n).grundy
        (subtractionNimPassSink_wellFounded_flip n)
        (subtractionNimPassSink_isOutLocallyFinite n)
        (x, decide (p = 1)) := by rfl

/-! ### 3. Pattern blocks and word concatenation -/

/-- Pattern block `A = [0, 1, 2, 0]`. -/
def wordA : List ℕ := [0, 1, 2, 0]

/-- Definitional unfolding of `wordA`. -/
lemma wordA_def : wordA = [0, 1, 2, 0] := by rfl

/-- Pattern block `B = [1, 1, 0, 0]`. -/
def wordB : List ℕ := [1, 1, 0, 0]

/-- Definitional unfolding of `wordB`. -/
lemma wordB_def : wordB = [1, 1, 0, 0] := by rfl

/-- Pattern block `C = [1, 3, 4, 2]`. -/
def wordC : List ℕ := [1, 3, 4, 2]

/-- Definitional unfolding of `wordC`. -/
lemma wordC_def : wordC = [1, 3, 4, 2] := by rfl

/-- Pattern block `D = [0, 3, 2, 2]`. -/
def wordD : List ℕ := [0, 3, 2, 2]

/-- Definitional unfolding of `wordD`. -/
lemma wordD_def : wordD = [0, 3, 2, 2] := by rfl

/-- Pattern block `E = [3, 3, 2, 2]`. -/
def wordE : List ℕ := [3, 3, 2, 2]

/-- Definitional unfolding of `wordE`. -/
lemma wordE_def : wordE = [3, 3, 2, 2] := by rfl

/-- Pattern block `F = [3, 1, 0, 0, 1, 1, 3, 0]`. -/
def wordF : List ℕ := [3, 1, 0, 0, 1, 1, 3, 0]

/-- Definitional unfolding of `wordF`. -/
lemma wordF_def : wordF = [3, 1, 0, 0, 1, 1, 3, 0] := by rfl

/-- Pattern block `G = [1, 3, 2, 2, 3, 3, 0, 2, 4]`. -/
def wordG : List ℕ := [1, 3, 2, 2, 3, 3, 0, 2, 4]

/-- Definitional unfolding of `wordG`. -/
lemma wordG_def : wordG = [1, 3, 2, 2, 3, 3, 0, 2, 4] := by rfl

/-- Pattern block `P = [3, 2, 2, 3]`. -/
def wordP : List ℕ := [3, 2, 2, 3]

/-- Definitional unfolding of `wordP`. -/
lemma wordP_def : wordP = [3, 2, 2, 3] := by rfl

/-- Pattern block `Q = [1, 0, 0, 1]`. -/
def wordQ : List ℕ := [1, 0, 0, 1]

/-- Definitional unfolding of `wordQ`. -/
lemma wordQ_def : wordQ = [1, 0, 0, 1] := by rfl

/-- Pattern block `R = [1, 2, 0, 1]`. -/
def wordR : List ℕ := [1, 2, 0, 1]

/-- Definitional unfolding of `wordR`. -/
lemma wordR_def : wordR = [1, 2, 0, 1] := by rfl

/-- Pattern block `S = [3, 0, 2, 3]`. -/
def wordS : List ℕ := [3, 0, 2, 3]

/-- Definitional unfolding of `wordS`. -/
lemma wordS_def : wordS = [3, 0, 2, 3] := by rfl

/-- Concatenation power `w^k` of a finite sequence `w : List ℕ`. -/
def wordPow (k : ℕ) (w : List ℕ) : List ℕ :=
  (List.replicate k w).flatten

/-- Definitional unfolding of `wordPow`. -/
lemma wordPow_def (k : ℕ) (w : List ℕ) : wordPow k w = (List.replicate k w).flatten := by rfl

@[simp, grind =]
theorem wordPow_zero (w : List ℕ) : wordPow 0 w = [] := by
  rw [wordPow_def, List.replicate_zero, List.flatten_nil]

@[simp, grind =]
theorem wordPow_succ (k : ℕ) (w : List ℕ) : wordPow (k + 1) w = w ++ wordPow k w := by
  rw [wordPow_def, List.replicate_succ, List.flatten_cons, wordPow_def]

@[simp, grind =]
theorem length_wordPow (k : ℕ) (w : List ℕ) : (wordPow k w).length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Periodic indexing into `wordPow k w` when `w` has length `4`: for `i < 4 * k`,
`(wordPow k w)[i] = w[i % 4]`. -/
theorem getElem_wordPow_four {k : ℕ} {w : List ℕ} (hw : w.length = 4) {i : ℕ}
    (hi : i < (wordPow k w).length) :
    (wordPow k w)[i] = w[i % 4]'(by omega) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [length_wordPow, hw] at hi
    have hlt4 : i < 4 ∨ 4 ≤ i := lt_or_ge i 4
    rcases hlt4 with h | h
    · have hmod : i % 4 = i := Nat.mod_eq_of_lt h
      simp only [wordPow_succ]
      rw [List.getElem_append_left (by omega)]
      congr 1; omega
    · have hsub : i - 4 < (wordPow k w).length := by rw [length_wordPow, hw]; omega
      simp only [wordPow_succ]
      have hle : w.length ≤ i := by omega
      rw [List.getElem_append_right hle]
      simp only [hw]
      rw [ih hsub]
      congr 1
      omega

/-- Concrete block concatenation check: `wordA ++ wordB = [0,1,2,0,1,1,0,0]` and
`wordPow 2 wordB = [1,1,0,0,1,1,0,0]`. -/
theorem word_example_concat :
    wordA ++ wordB = [0, 1, 2, 0, 1, 1, 0, 0] ∧
      wordPow 2 wordB = [1, 1, 0, 0, 1, 1, 0, 0] := by
  decide

/-- The pre-periodic pattern word `A B^{n-1} C D E^{n-2} F B^{n-2} G` of length `12 * n + 9`. -/
def initialPatternWord (n : ℕ) : List ℕ :=
  wordA ++ wordPow (n - 1) wordB ++ wordC ++ wordD ++ wordPow (n - 2) wordE ++
    wordF ++ wordPow (n - 2) wordB ++ wordG

/-- Definitional unfolding of `initialPatternWord`. -/
lemma initialPatternWord_def (n : ℕ) :
    initialPatternWord n =
      wordA ++ wordPow (n - 1) wordB ++ wordC ++ wordD ++ wordPow (n - 2) wordE ++
        wordF ++ wordPow (n - 2) wordB ++ wordG := by rfl

/-- For `3 ≤ n`, `initialPatternWord n` has length `12 * n + 9`. -/
@[simp, grind =]
theorem length_initialPatternWord {n : ℕ} (hn : 3 ≤ n) :
    (initialPatternWord n).length = 12 * n + 9 := by
  rw [initialPatternWord_def]
  simp only [List.length_append, length_wordPow]
  have ha : wordA.length = 4 := by decide
  have hb : wordB.length = 4 := by decide
  have hc : wordC.length = 4 := by decide
  have hd : wordD.length = 4 := by decide
  have he : wordE.length = 4 := by decide
  have hf : wordF.length = 8 := by decide
  have hg : wordG.length = 9 := by decide
  rw [ha, hb, hc, hd, he, hf, hg]
  omega

/-- The periodic pattern word `P^{n-2} Q R Q^{n-2} P S` of length `8 * n`. -/
def periodicPatternWord (n : ℕ) : List ℕ :=
  wordPow (n - 2) wordP ++ wordQ ++ wordR ++ wordPow (n - 2) wordQ ++ wordP ++ wordS

/-- Definitional unfolding of `periodicPatternWord`. -/
lemma periodicPatternWord_def (n : ℕ) :
    periodicPatternWord n =
      wordPow (n - 2) wordP ++ wordQ ++ wordR ++ wordPow (n - 2) wordQ ++ wordP ++ wordS := by
  rfl

/-- For `3 ≤ n`, `periodicPatternWord n` has length `8 * n`. -/
@[simp, grind =]
theorem length_periodicPatternWord {n : ℕ} (hn : 3 ≤ n) :
    (periodicPatternWord n).length = 8 * n := by
  rw [periodicPatternWord_def]
  simp only [List.length_append, length_wordPow]
  have hp : wordP.length = 4 := by decide
  have hq : wordQ.length = 4 := by decide
  have hr : wordR.length = 4 := by decide
  have hs : wordS.length = 4 := by decide
  rw [hp, hq, hr, hs]
  omega

/-- Splitting `(List.range (m + k)).map f` into prefix `m` and shifted suffix `k`. -/
theorem map_range_add (m k : ℕ) (f : ℕ → ℕ) :
    (List.range (m + k)).map f =
      (List.range m).map f ++ (List.range k).map (fun i ↦ f (m + i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- Matching `(List.range (4 * k)).map f` against a 4-block power `wordPow k w`. -/
theorem map_range_wordPow_four {k : ℕ} {w : List ℕ} (hw : w.length = 4) {f : ℕ → ℕ}
    (h : ∀ m < k, ∀ t (ht : t < 4), f (4 * m + t) = w[t]'(hw ▸ ht)) :
    (List.range (4 * k)).map f = wordPow k w := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range, length_wordPow, hw]; omega)
    fun i h1 h2 ↦ ?_
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, getElem_wordPow_four hw h2]
  have hq : i / 4 < k := Nat.div_lt_of_lt_mul h1
  have hr : i % 4 < 4 := Nat.mod_lt i (by omega)
  have hdiv : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
  simpa only [hdiv] using h (i / 4) hq (i % 4) hr

/-- Pointwise characterization of `(List.range m).map f = w`. -/
theorem map_range_eq_iff {m : ℕ} {f : ℕ → ℕ} {w : List ℕ} (hlen : w.length = m) :
    (List.range m).map f = w ↔ ∀ i (hi : i < m), f i = w[i]'(hlen ▸ hi) := by
  constructor
  · intro heq i hi
    subst heq
    simp
  · intro h
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simpa [List.getElem_map, List.getElem_range] using h i h1

end Papers.arxiv_2605_14321
