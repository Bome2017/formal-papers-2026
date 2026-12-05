module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Inagaki, Tanya Khovanova,
   and Austin Luo, "Chip-firing on the Lattice of Nonnegative Integer Points",
   arXiv:2601.09125, https://arxiv.org/abs/2601.09125. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   for Formal Papers; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2601_09125.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional Stabilization, Terminal Configuration, and Example 2

This module completes Section 2.2 of `arXiv:2601.09125v2`:

1. **Row chip-transfer conservation and leftmost-parity stabilization** (`Lemma 2.2`,
   , L173-180): formalizes the parity and leftmost-vertex halving proof
   showing that starting from $2^n$ chips at `(0, 0)`, some row `firstZeroRow n` receives zero
   chips (`exists_zero_chipsEnteringRow`) and the chip-firing game terminates
   (`lemma_2_2_terminate`).
2. **Canonical terminal invariants and lattice confluence** (`Lemma 2.3`,
   , L184-194; `stableConfig`, `totalFirings`): proves that the
   row-by-row firing sequence reaches a stable configuration in `totalFirings n` moves, and by
   global confluence (`Theorem 2.1`) every legal firing sequence terminates in at most
   `totalFirings n` moves and every stabilizing legal sequence ends at `stableConfig n` with the
   same vertex firing counts (`quadrant_chip_firing_stabilizes`,
   `lemma_2_3_lattice_confluence`).
3. **Concrete verification of `Example 2`** (, L154-170): verifies all
   intermediate stages and the final stable configuration for $4 = 2^2$ chips
   (`example_2_four_chips`).

## Main declarations

- `Papers.arxiv_2601_09125.chipsEnteringRow`, `Papers.arxiv_2601_09125.firstZeroRow`
- `Papers.arxiv_2601_09125.exists_zero_chipsEnteringRow`
- `Papers.arxiv_2601_09125.stableFiringSeq`, `Papers.arxiv_2601_09125.stableConfig`
- `Papers.arxiv_2601_09125.totalFirings`, `Papers.arxiv_2601_09125.totalFiringsUpTo`
- `Papers.arxiv_2601_09125.quadrant_chip_firing_stabilizes`
- `Papers.arxiv_2601_09125.lemma_2_2_terminate`
- `Papers.arxiv_2601_09125.lemma_2_3_lattice_confluence`
- `Papers.arxiv_2601_09125.example_2_four_chips`

## Source correspondence

- `5_Unlabeled_Chip_Firing_on_Grid.tex`:
  - `Example 2` (, L154-170): `example_2_four_chips`.
  - `Lemma 2.2` (, L173-175): `lemma_2_2_terminate`,
    `exists_zero_chipsEnteringRow`.
  - `Lemma 2.3` (, L184-191): `lemma_2_3_lattice_confluence`,
    `quadrant_chip_firing_stabilizes`.
  - Section 3 total firings carrier (L199): `totalFirings`, `totalFirings_eq_totalFiringsUpTo`.
-/

@[expose] public section

namespace Papers.arxiv_2601_09125

/-- Total number of chips entering row `i` in `intermedConfig n`. -/
noncomputable def chipsEnteringRow (n i : ℕ) : ℕ :=
  ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y

theorem chipsEnteringRow_def (n i : ℕ) :
    chipsEnteringRow n i =
      ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y :=
  rfl

@[simp]
theorem chipsEnteringRow_zero (n : ℕ) : chipsEnteringRow n 0 = 2 ^ n := by
  simp [chipsEnteringRow]

/-- Conservation identity between row `i` and row `i + 1`: chips entering row `i + 1` plus chips
retained as odd remainders in row `i` equals chips entering row `i`. -/
theorem chipsEnteringRow_succ_add_mod (n i : ℕ) :
    chipsEnteringRow n (i + 1) +
      ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y % 2 =
      chipsEnteringRow n i := by
  unfold chipsEnteringRow
  have hrec : ∑ y ∈ Finset.range (i + 2), intermedConfig n (((i + 1 : ℕ) : ℤ) - y) y =
      ∑ y ∈ Finset.range (i + 2), intermedConfig n ((i : ℤ) - y) y / 2 +
      ∑ y ∈ Finset.range (i + 2), intermedConfig n (((i + 1 : ℕ) : ℤ) - y) ((y : ℤ) - 1) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsum1 : 1 ≤ ((i + 1 : ℕ) : ℤ) - y + y := by omega
    rw [intermedConfig_recurrence n hsum1]
    have harg : (((i + 1 : ℕ) : ℤ) - y - 1) = (i : ℤ) - y := by omega
    rw [harg]
  have hs1 : ∑ y ∈ Finset.range (i + 2), intermedConfig n ((i : ℤ) - y) y / 2 =
      ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y / 2 := by
    rw [Finset.sum_range_succ]
    have hxneg : (i : ℤ) - ((i + 1 : ℕ) : ℤ) < 0 := by omega
    rw [intermedConfig_of_neg_left n hxneg]
    simp
  have hs2 : ∑ y ∈ Finset.range (i + 2),
        intermedConfig n (((i + 1 : ℕ) : ℤ) - y) ((y : ℤ) - 1) / 2 =
      ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y / 2 := by
    rw [Finset.sum_range_succ']
    have hyneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
    rw [intermedConfig_of_neg_right n _ hyneg]
    simp only [Nat.zero_div, add_zero]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hx : (((i + 1 : ℕ) : ℤ) - ((y + 1 : ℕ) : ℤ)) = (i : ℤ) - y := by omega
    have hy : (((y + 1 : ℕ) : ℤ) - 1) = y := by omega
    rw [hx, hy]
  rw [hrec, hs1, hs2]
  have hcomb : (∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y / 2 +
        ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y / 2) +
      ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y % 2 =
      ∑ y ∈ Finset.range (i + 1),
        (2 * (intermedConfig n ((i : ℤ) - y) y / 2) +
          intermedConfig n ((i : ℤ) - y) y % 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    omega
  rw [hcomb]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact Nat.div_add_mod (intermedConfig n ((i : ℤ) - y) y) 2

/-- The sequence `i ↦ chipsEnteringRow n i` is antitone. -/
theorem chipsEnteringRow_antitone (n : ℕ) : Antitone (chipsEnteringRow n) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have h := chipsEnteringRow_succ_add_mod n i
  omega

/-- Finite-row termination proof of `Lemma 2.2` (, L176-180): starting
with $2^n$ chips at the root, there exists a row `N` into which zero chips enter
(`chipsEnteringRow n N = 0`), because if row chip counts stabilized at a positive constant from
row `N₀` onward, every vertex on rows `≥ N₀` would receive an even number of chips while the
leftmost nonzero entry halves at each row until becoming odd. -/
theorem exists_zero_chipsEnteringRow (n : ℕ) : ∃ N : ℕ, chipsEnteringRow n N = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  have hex_min : ∃ m : ℕ, ∃ N : ℕ, chipsEnteringRow n N = m := ⟨chipsEnteringRow n 0, 0, rfl⟩
  let m₀ := Nat.find hex_min
  obtain ⟨N₀, hN₀⟩ := Nat.find_spec hex_min
  have hconst : ∀ i : ℕ, N₀ ≤ i → chipsEnteringRow n i = m₀ := by
    intro i hi
    have hle : chipsEnteringRow n i ≤ m₀ := by
      dsimp [m₀]
      rw [← hN₀]
      exact chipsEnteringRow_antitone n hi
    have hge : m₀ ≤ chipsEnteringRow n i := Nat.find_min' hex_min ⟨i, rfl⟩
    omega
  have hm₀_pos : 0 < m₀ := by
    dsimp [m₀]
    rw [← hN₀]
    exact Nat.pos_of_ne_zero (hnot N₀)
  have hall_even : ∀ i : ℕ, N₀ ≤ i → ∀ y ≤ i, Even (intermedConfig n ((i : ℤ) - y) y) := by
    intro i hi y hy
    have hsum_zero : ∑ z ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - z) z % 2 = 0 := by
      have hbal := chipsEnteringRow_succ_add_mod n i
      have h1 := hconst i hi
      have h2 := hconst (i + 1) (by omega)
      omega
    have hz_zero : intermedConfig n ((i : ℤ) - y) y % 2 = 0 := by
      exact (Finset.sum_eq_zero_iff.mp hsum_zero) y (Finset.mem_range.mpr (by omega))
    exact Nat.even_iff.mpr hz_zero
  have hno_leftmost : ∀ a : ℕ, ∀ i : ℕ, N₀ ≤ i →
      ∀ y₀ ≤ i, intermedConfig n ((i : ℤ) - y₀) y₀ = a → 0 < a →
        (∀ y < y₀, intermedConfig n ((i : ℤ) - y) y = 0) → False := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a iha =>
      intro i hi y₀ hy₀ ha hapos hleft
      have hev : Even a := by
        rw [← ha]
        exact hall_even i hi y₀ hy₀
      have ha_ge_two : 2 ≤ a := by
        rcases hev with ⟨k, rfl⟩
        omega
      have hnext_val : intermedConfig n (((i + 1 : ℕ) : ℤ) - y₀) y₀ = a / 2 := by
        have hsum1 : 1 ≤ ((i + 1 : ℕ) : ℤ) - y₀ + y₀ := by omega
        rw [intermedConfig_recurrence n hsum1]
        have hx1 : (((i + 1 : ℕ) : ℤ) - y₀ - 1) = (i : ℤ) - y₀ := by omega
        rw [hx1, ha]
        have hz2 : intermedConfig n (((i + 1 : ℕ) : ℤ) - y₀) ((y₀ : ℤ) - 1) = 0 := by
          by_cases hy0 : y₀ = 0
          · subst hy0
            have hyneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
            exact intermedConfig_of_neg_right n _ hyneg
          · have hx2 : (((i + 1 : ℕ) : ℤ) - y₀) = (i : ℤ) - ((y₀ - 1 : ℕ) : ℤ) := by omega
            have hy2 : ((y₀ : ℤ) - 1) = ((y₀ - 1 : ℕ) : ℤ) := by omega
            rw [hx2, hy2]
            exact hleft (y₀ - 1) (by omega)
        rw [hz2]
        simp
      have hnext_left : ∀ y < y₀, intermedConfig n (((i + 1 : ℕ) : ℤ) - y) y = 0 := by
        intro y hy
        have hsum1 : 1 ≤ ((i + 1 : ℕ) : ℤ) - y + y := by omega
        rw [intermedConfig_recurrence n hsum1]
        have hx1 : (((i + 1 : ℕ) : ℤ) - y - 1) = (i : ℤ) - y := by omega
        rw [hx1, hleft y hy]
        have hz2 : intermedConfig n (((i + 1 : ℕ) : ℤ) - y) ((y : ℤ) - 1) = 0 := by
          by_cases hy0 : y = 0
          · subst hy0
            have hyneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
            exact intermedConfig_of_neg_right n _ hyneg
          · have hx2 : (((i + 1 : ℕ) : ℤ) - y) = (i : ℤ) - ((y - 1 : ℕ) : ℤ) := by omega
            have hy2 : ((y : ℤ) - 1) = ((y - 1 : ℕ) : ℤ) := by omega
            rw [hx2, hy2]
            exact hleft (y - 1) (by omega)
        rw [hz2]
      exact iha (a / 2) (by omega) (i + 1) (by omega) y₀ (by omega)
        hnext_val (by omega) hnext_left
  have hex_pos : ∃ y : ℕ, y ≤ N₀ ∧ 0 < intermedConfig n ((N₀ : ℤ) - y) y := by
    by_contra hall0
    push Not at hall0
    have hsum0 : chipsEnteringRow n N₀ = 0 := by
      unfold chipsEnteringRow
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hyle : y ≤ N₀ := by
        rw [Finset.mem_range] at hy
        omega
      have h0 := hall0 y hyle
      omega
    omega
  let y_min := Nat.find hex_pos
  obtain ⟨hy_le, hy_pos⟩ := Nat.find_spec hex_pos
  refine hno_leftmost (intermedConfig n ((N₀ : ℤ) - y_min) y_min) N₀ le_rfl y_min hy_le rfl
    hy_pos fun y hy ↦ ?_
  have hnot_y := Nat.find_min hex_pos hy
  push Not at hnot_y
  have h0 := hnot_y (by omega)
  omega

/-- Smallest row index `N` at which `chipsEnteringRow n N = 0` (equivalently, the number of
nonzero rows in `intermedConfig n`). -/
noncomputable def firstZeroRow (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_zero_chipsEnteringRow n)

theorem chipsEnteringRow_firstZeroRow (n : ℕ) :
    chipsEnteringRow n (firstZeroRow n) = 0 := by
  unfold firstZeroRow
  classical
  exact Nat.find_spec (exists_zero_chipsEnteringRow n)

theorem firstZeroRow_pos (n : ℕ) : 0 < firstZeroRow n := by
  by_contra h0
  have heq : firstZeroRow n = 0 := by omega
  have hz := chipsEnteringRow_firstZeroRow n
  rw [heq, chipsEnteringRow_zero] at hz
  exact absurd hz (by positivity)

theorem chipsEnteringRow_pos_of_lt_firstZeroRow {n i : ℕ} (hi : i < firstZeroRow n) :
    0 < chipsEnteringRow n i := by
  by_contra hle
  have hz : chipsEnteringRow n i = 0 := by omega
  unfold firstZeroRow at hi
  classical
  exact Nat.find_min (exists_zero_chipsEnteringRow n) hi hz

theorem chipsEnteringRow_eq_zero_of_ge_firstZeroRow {n i : ℕ} (hi : firstZeroRow n ≤ i) :
    chipsEnteringRow n i = 0 := by
  have hle := chipsEnteringRow_antitone n hi
  rw [chipsEnteringRow_firstZeroRow] at hle
  omega

theorem intermedConfig_eq_zero_of_ge_firstZeroRow {n : ℕ} {x y : ℤ}
    (hge : (firstZeroRow n : ℤ) ≤ x + y) :
    intermedConfig n x y = 0 := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      have hz := chipsEnteringRow_eq_zero_of_ge_firstZeroRow (n := n) (i := a + b) (by omega)
      unfold chipsEnteringRow at hz
      have hmem : b ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
      have hterm := (Finset.sum_eq_zero_iff.mp hz) b hmem
      have hx_eq : (((a + b : ℕ) : ℤ) - b) = a := by omega
      rwa [hx_eq] at hterm
    · push Not at hy
      exact intermedConfig_of_neg_right n x hy
  · push Not at hx
    exact intermedConfig_of_neg_left n hx y

/-- Canonical stabilizing firing sequence for $2^n$ chips at the root of `quadrantDigraph`. -/
noncomputable def stableFiringSeq (n : ℕ) : List (ℕ × ℕ) :=
  rowStageSeq n (firstZeroRow n)

/-- The unique terminal stable configuration reached from $2^n$ chips at `(0, 0)`. -/
noncomputable def stableConfig (n : ℕ) : ℕ × ℕ → ℕ :=
  cfgAfterRows n (firstZeroRow n)

/-- Total number of firings $T(n)$ when starting with $2^n$ chips at the origin (`Section 3`,
L199, OEIS A389565). -/
noncomputable def totalFirings (n : ℕ) : ℕ :=
  (stableFiringSeq n).length

theorem stableFiringSeq_legal (n : ℕ) :
    quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite
      (initialConfig n) (stableFiringSeq n) :=
  rowStageSeq_legal n (firstZeroRow n)

theorem stableConfig_eq_fireSeq (n : ℕ) :
    quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) (stableFiringSeq n) =
      stableConfig n :=
  rfl

/-- At every vertex `(x, y)`, `stableConfig n (x, y)` equals `intermedConfig n x y % 2`. -/
@[simp]
theorem stableConfig_apply (n : ℕ) (v : ℕ × ℕ) :
    stableConfig n v = intermedConfig n v.1 v.2 % 2 := by
  unfold stableConfig
  by_cases hlt : v.1 + v.2 < firstZeroRow n
  · rw [cfgAfterRows_eq_mod_of_lt n (firstZeroRow n) hlt, intermedConfig_natCast]
  · by_cases heq : v.1 + v.2 = firstZeroRow n
    · have hz : intermedConfig n v.1 v.2 = 0 :=
        intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)
      rw [intermedConfig_natCast] at hz
      rw [← heq, hz]
      simp [intermedConfig_natCast, hz]
    · have hgt : firstZeroRow n < v.1 + v.2 := by omega
      rw [cfgAfterRows_eq_zero_of_gt n (firstZeroRow n) hgt]
      rw [intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)]

theorem stableConfig_eq_zero_of_ge_firstZeroRow {n : ℕ} {v : ℕ × ℕ}
    (hge : firstZeroRow n ≤ v.1 + v.2) :
    stableConfig n v = 0 := by
  rw [stableConfig_apply, intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)]

theorem stableConfig_isStable (n : ℕ) :
    quadrantDigraph.IsStableUnlabeledConfig quadrantOutFinite (stableConfig n) := by
  rw [quadrantIsStable_iff]
  intro u
  rw [stableConfig_apply]
  omega

@[simp]
theorem stableFiringSeq_count (n : ℕ) (v : ℕ × ℕ) :
    (stableFiringSeq n).count v = intermedConfig n v.1 v.2 / 2 := by
  unfold stableFiringSeq
  rw [rowStageSeq_count]
  by_cases hlt : v.1 + v.2 < firstZeroRow n
  · simp [hlt, intermedConfig_natCast]
  · simp only [hlt, ↓reduceIte]
    rw [intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)]

/-- Stabilization and global confluence on the quadrant lattice graph (`Section 2.2`, L173-194,
`Lemma 2.2`, `Lemma 2.3`): starting from $2^n$ chips at `(0, 0)`, the chip-firing game never runs
forever, every legal firing sequence has length at most `totalFirings n`, and every stabilizing
legal firing sequence ends in `totalFirings n` moves at `stableConfig n` while firing each vertex
`(x, y)` `⌊F(x,y)/2⌋` times. -/
theorem quadrant_chip_firing_stabilizes (n : ℕ) :
    ¬ HasInfiniteUnlabeledRun quadrantDigraph quadrantOutFinite (initialConfig n) ∧
      quadrantDigraph.IsStableUnlabeledConfig quadrantOutFinite (stableConfig n) ∧
      (∃ L : List (ℕ × ℕ),
        quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite (initialConfig n) L ∧
          quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) L =
            stableConfig n) ∧
      (∀ L : List (ℕ × ℕ),
        quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite (initialConfig n) L →
          L.length ≤ totalFirings n) ∧
      ∀ L : List (ℕ × ℕ),
        quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite (initialConfig n) L →
        quadrantDigraph.IsStableUnlabeledConfig quadrantOutFinite
          (quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) L) →
          L.length = totalFirings n ∧
          quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) L =
            stableConfig n ∧
          ∀ v : ℕ × ℕ, L.count v = intermedConfig n v.1 v.2 / 2 := by
  have hleg0 := stableFiringSeq_legal n
  have hstab0 : quadrantDigraph.IsStableUnlabeledConfig quadrantOutFinite
      (quadrantDigraph.unlabeledFireSeq quadrantOutFinite
        (initialConfig n) (stableFiringSeq n)) :=
    stableConfig_isStable n
  refine ⟨?_, stableConfig_isStable n, ⟨stableFiringSeq n, hleg0, rfl⟩, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hlen := hleg0.length_le_of_isStable hstab0 (hf (totalFirings n + 1))
    simp only [List.length_map, List.length_range] at hlen
    unfold totalFirings at hlen
    omega
  · intro L hL
    exact hleg0.length_le_of_isStable hstab0 hL
  · intro L hL hstab
    refine ⟨hL.length_eq_of_isStable hstab hleg0 hstab0,
      hL.unlabeledFireSeq_eq_of_isStable hstab hleg0 hstab0, fun v ↦ ?_⟩
    rw [hL.count_eq_of_isStable hstab hleg0 hstab0 v, stableFiringSeq_count]

/-- Termination of quadrant chip-firing from $2^n$ chips (`Lemma 2.2`,
, L173-175). -/
theorem lemma_2_2_terminate (n : ℕ) :
    ¬ HasInfiniteUnlabeledRun quadrantDigraph quadrantOutFinite (initialConfig n) ∧
      ∃ L : List (ℕ × ℕ),
        quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite (initialConfig n) L ∧
          quadrantDigraph.IsStableUnlabeledConfig quadrantOutFinite
            (quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) L) := by
  obtain ⟨hnoinf, hstab, ⟨L, hL, hseq⟩, _⟩ := quadrant_chip_firing_stabilizes n
  exact ⟨hnoinf, L, hL, hseq ▸ hstab⟩

/-- Direct confluence on the infinite quadrant lattice (`Lemma 2.3`,
, L184-191): any two maximal legal firing processes from
`initialConfig n` reach the same stable configuration and fire every vertex the same number of
times. -/
theorem lemma_2_3_lattice_confluence (n : ℕ) {L₁ L₂ : List (ℕ × ℕ)}
    (hL₁ : quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite (initialConfig n) L₁)
    (hstab₁ : quadrantDigraph.IsStableUnlabeledConfig quadrantOutFinite
      (quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) L₁))
    (hL₂ : quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite (initialConfig n) L₂)
    (hstab₂ : quadrantDigraph.IsStableUnlabeledConfig quadrantOutFinite
      (quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) L₂)) :
    quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) L₁ =
      quadrantDigraph.unlabeledFireSeq quadrantOutFinite (initialConfig n) L₂ ∧
      (∀ v : ℕ × ℕ, L₁.count v = L₂.count v) ∧
      L₁.length = L₂.length := by
  obtain ⟨_, _, _, _, huniq⟩ := quadrant_chip_firing_stabilizes n
  obtain ⟨hlen₁, hcfg₁, hcnt₁⟩ := huniq L₁ hL₁ hstab₁
  obtain ⟨hlen₂, hcfg₂, hcnt₂⟩ := huniq L₂ hL₂ hstab₂
  exact ⟨hcfg₁.trans hcfg₂.symm, fun v ↦ (hcnt₁ v).trans (hcnt₂ v).symm, hlen₁.trans hlen₂.symm⟩

private lemma sum_map_range (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma rowStageSeq_length (n N : ℕ) :
    (rowStageSeq n N).length =
      ∑ i ∈ Finset.range N, ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y / 2 := by
  induction N with
  | zero =>
    simp [rowStageSeq_zero]
  | succ N ih =>
    rw [rowStageSeq_succ, List.length_append, ih, Finset.sum_range_succ, fireRowList_length]
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyle : y ≤ N := by
      rw [Finset.mem_range] at hy
      omega
    have hx : ((N : ℤ) - y) = ((N - y : ℕ) : ℤ) := by omega
    have hsum : N - y + y = N := by omega
    rw [hx, intermedConfig_natCast, hsum]

/-- Computable sum of firings across rows `0, ..., N - 1`. -/
def totalFiringsUpTo (n N : ℕ) : ℕ :=
  ((List.range N).map fun i ↦
    ((intermedRowList n i).map fun v ↦ v / 2).sum).sum

private lemma intermedRowList_div_two_sum (n i : ℕ) :
    ((intermedRowList n i).map fun v ↦ v / 2).sum =
      ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y / 2 := by
  have heq : intermedRowList n i =
      (List.range (i + 1)).map fun y ↦ (intermedRowList n i).getD y 0 := by
    apply List.ext_getElem
    · simp
    · intro y h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_lhs => rw [heq]
  rw [List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [Function.comp_apply, intermedConfig_eq_intermedRowList]

/-- Whenever row `N` of `intermedRowList n` consists entirely of zeros, `totalFirings n` equals
`totalFiringsUpTo n N` and `firstZeroRow n ≤ N`. -/
theorem totalFirings_eq_totalFiringsUpTo {n N : ℕ}
    (hz : ∀ v ∈ intermedRowList n N, v = 0) :
    firstZeroRow n ≤ N ∧ totalFirings n = totalFiringsUpTo n N := by
  have hzero_row : chipsEnteringRow n N = 0 := by
    unfold chipsEnteringRow
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hlt : y < (intermedRowList n N).length := by
      rw [intermedRowList_length]
      rw [Finset.mem_range] at hy
      exact hy
    rw [intermedConfig_eq_intermedRowList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]
    exact hz _ (List.getElem_mem hlt)
  have hle : firstZeroRow n ≤ N := by
    unfold firstZeroRow
    classical
    exact Nat.find_min' (exists_zero_chipsEnteringRow n) hzero_row
  refine ⟨hle, ?_⟩
  unfold totalFirings stableFiringSeq totalFiringsUpTo
  rw [rowStageSeq_length, sum_map_range]
  have hrhs : (∑ i ∈ Finset.range N, ((intermedRowList n i).map fun v ↦ v / 2).sum) =
      ∑ i ∈ Finset.range N, ∑ y ∈ Finset.range (i + 1), intermedConfig n ((i : ℤ) - y) y / 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact intermedRowList_div_two_sum n i
  rw [hrhs]
  refine Finset.sum_subset (Finset.range_mono hle) fun i _ hnot ↦ ?_
  have hige : firstZeroRow n ≤ i := by
    rw [Finset.mem_range] at hnot
    omega
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)]
  simp

/-- Concrete verification of `Example 2` (, L154-170): starting with
$4 = 2^2$ indistinguishable chips at `(0, 0)` on `quadrantDigraph`, firing `(0, 0)` once yields
`2` at `(0, 0)` and `1` at `(1, 0), (0, 1)`; firing `(0, 0)` twice yields `2` at `(1, 0), (0, 1)`;
firing `[(0, 0), (0, 0), (1, 0), (0, 1)]` (four firings) yields `1` at `(2, 0)`, `2` at `(1, 1)`,
and `1` at `(0, 2)`; and the fifth firing `(1, 1)` reaches `stableConfig 2`, which has `1` chip at
`(2, 0), (2, 1), (1, 2), (0, 2)` and `0` elsewhere (`totalFirings 2 = 5`). -/
theorem example_2_four_chips :
    let c₀ := initialConfig 2
    let c₁ := quadrantDigraph.unlabeledFireSeq quadrantOutFinite c₀ [(0, 0)]
    let c₂ := quadrantDigraph.unlabeledFireSeq quadrantOutFinite c₀ [(0, 0), (0, 0)]
    let c₄ := quadrantDigraph.unlabeledFireSeq quadrantOutFinite c₀
      [(0, 0), (0, 0), (1, 0), (0, 1)]
    c₀ (0, 0) = 4 ∧
      (c₁ (0, 0) = 2 ∧ c₁ (1, 0) = 1 ∧ c₁ (0, 1) = 1) ∧
      (c₂ (0, 0) = 0 ∧ c₂ (1, 0) = 2 ∧ c₂ (0, 1) = 2) ∧
      (c₄ (2, 0) = 1 ∧ c₄ (1, 1) = 2 ∧ c₄ (0, 2) = 1) ∧
      totalFirings 2 = 5 ∧
      (∀ v : ℕ × ℕ,
        stableConfig 2 v =
          if v = (2, 0) ∨ v = (2, 1) ∨ v = (1, 2) ∨ v = (0, 2) then 1 else 0) := by
  intro c₀ c₁ c₂ c₄
  have hc₀ : c₀ (0, 0) = 4 := by
    simp [c₀]
  have hc₁ : c₁ (0, 0) = 2 ∧ c₁ (1, 0) = 1 ∧ c₁ (0, 1) = 1 := by
    simp only [c₁, c₀, quadrantDigraph.unlabeledFireSeq_cons, quadrantDigraph.unlabeledFireSeq_nil]
    refine ⟨?_, ?_, ?_⟩
    · rw [quadrantFire_apply]
      simp [initialConfig_apply]
    · rw [quadrantFire_apply]
      simp [initialConfig_apply]
    · rw [quadrantFire_apply]
      simp [initialConfig_apply]
  have hc₂ : c₂ (0, 0) = 0 ∧ c₂ (1, 0) = 2 ∧ c₂ (0, 1) = 2 := by
    simp only [c₂, c₀, quadrantDigraph.unlabeledFireSeq_cons, quadrantDigraph.unlabeledFireSeq_nil]
    refine ⟨?_, ?_, ?_⟩
    · rw [quadrantFire_apply, quadrantFire_apply]
      simp [initialConfig_apply]
    · rw [quadrantFire_apply, quadrantFire_apply]
      simp [initialConfig_apply]
    · rw [quadrantFire_apply, quadrantFire_apply]
      simp [initialConfig_apply]
  have hc₄ : c₄ (2, 0) = 1 ∧ c₄ (1, 1) = 2 ∧ c₄ (0, 2) = 1 := by
    simp only [c₄, c₀, quadrantDigraph.unlabeledFireSeq_cons, quadrantDigraph.unlabeledFireSeq_nil]
    refine ⟨?_, ?_, ?_⟩
    · repeat rw [quadrantFire_apply]
      simp [initialConfig_apply]
    · repeat rw [quadrantFire_apply]
      simp [initialConfig_apply]
    · repeat rw [quadrantFire_apply]
      simp [initialConfig_apply]
  have hrow4 : ∀ v ∈ intermedRowList 2 4, v = 0 := by
    decide
  obtain ⟨hfzr_le, htf2_eq⟩ := totalFirings_eq_totalFiringsUpTo hrow4
  have htf2 : totalFirings 2 = 5 := by
    rw [htf2_eq]
    rfl
  refine ⟨hc₀, hc₁, hc₂, hc₄, htf2, fun v ↦ ?_⟩
  by_cases hsum : v.1 + v.2 < 4
  · rcases v with ⟨x, y⟩
    have hx_lt : x < 4 := by omega
    have hy_lt : y < 4 := by omega
    have hval : stableConfig 2 (x, y) = (intermedRowList 2 (x + y)).getD y 0 % 2 := by
      rw [stableConfig_apply]
      have hx_eq : ((x : ℤ)) = (((x + y : ℕ) : ℤ) - y) := by omega
      rw [hx_eq, intermedConfig_eq_intermedRowList]
    rw [hval]
    interval_cases x
    · interval_cases y
      · rfl
      · rfl
      · rfl
      · rfl
    · interval_cases y
      · rfl
      · rfl
      · rfl
      · omega
    · interval_cases y
      · rfl
      · rfl
      · omega
      · omega
    · interval_cases y
      · rfl
      · omega
      · omega
      · omega
  · have hzero := stableConfig_eq_zero_of_ge_firstZeroRow (n := 2) (v := v) (by omega)
    have hne : ¬ (v = (2, 0) ∨ v = (2, 1) ∨ v = (1, 2) ∨ v = (0, 2)) := by
      rintro (rfl | rfl | rfl | rfl)
      · omega
      · omega
      · omega
      · omega
    rw [hzero]
    simp only [hne, ↓reduceIte]

end Papers.arxiv_2601_09125
