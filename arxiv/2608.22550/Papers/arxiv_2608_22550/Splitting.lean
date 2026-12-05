module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "On the directions occurring
   in lattice-line coverings of the integer plane", arXiv:2608.22550,
   https://arxiv.org/abs/2608.22550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22550.Defs
public import Papers.arxiv_2608_22550.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-2 Cosets and the Splitting Lemmas

This module formalizes the rank-2 coset coordinate characterization, the splitting coset and
partition lemmas, and the worked example from *On the directions occurring in lattice-line
coverings of the integer plane* (`arXiv:2608.22550`), building on `Papers.arxiv-2608.22550.Defs`
and `Papers.arxiv-2608.22550.Basic` under standard Lean axioms.

## Main declarations

- `existsUnique_internalCoords`: uniqueness of internal coordinates `(u, w)` on
  `rank2Coset n₁ n₂ x₀ y₀` (`def:Rcoset`).
- `splitting_primitivity`, `splittingDir`, `splitting_coset_eq`, `subCoset_eq_rank2Coset`,
  `subCoset_subset_rank2Coset`: primitivity of `(n₁ * s, n₂ * t)` and identification of each
  sub-coset `R_{u₀, w₀}` with a union of parallel lattice lines (`lem:splitting-coset`).
- `splitting_worked_example`: verification of the worked example (`ex:splitting-worked`).
- `subCoset_disjoint_of_ne`, `splitting_partition_eq_iUnion`, `splitting_partition_unique`,
  `card_residueBox`, `four_le_card_residueBox`, `splitting_partition_floor_counterexample`:
  disjoint partition of `rank2Coset n₁ n₂ x₀ y₀` into `|s| * |t|` sub-cosets
  (`lem:splitting-partition`).

## Source correspondence

- `def:Rcoset`: `existsUnique_internalCoords`.
- `lem:splitting-coset`, `eq:splitting-hyps`, `eq:PQ-def`, `eq:Rsub-def`,
  `eq:splitting-coset-conclusion`: `splitting_primitivity`, `splittingDir`, `splitting_coset_eq`,
  `subCoset_eq_rank2Coset`, `subCoset_subset_rank2Coset`.
- `ex:splitting-worked`: `splitting_worked_example`.
- `lem:splitting-partition`, `eq:splitting-partition-conclusion`: `subCoset_disjoint_of_ne`,
  `splitting_partition_eq_iUnion`, `splitting_partition_unique`, `card_residueBox`,
  `four_le_card_residueBox`, `splitting_partition_floor_counterexample`.

## Formalization Notes

- In `arXiv:2608.22550`, proof of `lem:splitting-partition` (`L540-544`), the prose writes
  `u = s ⌊u/s⌋ + u₀` with `0 ≤ u₀ < |s|`. For `s < 0`, real floor division fails to keep
  `u - s * ⌊u / s⌋` in `[0, |s|)` (witnessed at `s = -2`, `u = 1` by
  `splitting_partition_floor_counterexample`), whereas Euclidean remainder modulo `|s|` makes the
  partition theorem itself hold unconditionally for all nonzero `s, t`.
-/

public section

namespace Papers.arxiv_2608_22550

/-! ### Internal coordinates on rank-2 cosets (`def:Rcoset`) -/

/-- Every lattice point in `rank2Coset n₁ n₂ x₀ y₀` (with `0 < n₁`, `0 < n₂`) has unique
internal coordinates `(u, w) ∈ ℤ × ℤ` satisfying `x = x₀ + n₁ * u` and `y = y₀ + n₂ * w`
(`def:Rcoset`). -/
theorem existsUnique_internalCoords {n₁ n₂ x₀ y₀ : ℤ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {z : ℤ × ℤ} (hz : z ∈ rank2Coset n₁ n₂ x₀ y₀) :
    ∃! p : ℤ × ℤ, z.1 = x₀ + n₁ * p.1 ∧ z.2 = y₀ + n₂ * p.2 := by
  rw [mem_rank2Coset_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd] at hz
  obtain ⟨u', hu'⟩ := hz.1
  obtain ⟨w', hw'⟩ := hz.2
  refine ⟨(-u', -w'), ⟨by linarith, by linarith⟩, ?_⟩
  rintro ⟨u, w⟩ ⟨hu, hw⟩
  ext
  · exact mul_left_cancel₀ hn₁.ne' (by linarith)
  · exact mul_left_cancel₀ hn₂.ne' (by linarith)

/-! ### Splitting: coset identity (`lem:splitting-coset`) -/

/-- Under `(H)`, the scaled direction `(P, Q) = (n₁ * s, n₂ * t)` is primitive
(`lem:splitting-coset`). -/
theorem splitting_primitivity {n₁ n₂ s t : ℤ} (hn : Int.gcd n₁ n₂ = 1)
    (hs₂ : Int.gcd s n₂ = 1) (ht₁ : Int.gcd t n₁ = 1) (hst : Int.gcd s t = 1) :
    Int.gcd (n₁ * s) (n₂ * t) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at hn hs₂ ht₁ hst ⊢
  exact (hn.mul_left hs₂).mul_right (ht₁.symm.mul_left hst)

/-- The primitive direction `(P, Q) = (n₁ * s, n₂ * t)` formed under `(H)` (`eq:PQ-def`). -/
def splittingDir {n₁ n₂ s t : ℤ} (hn : Int.gcd n₁ n₂ = 1) (hs₂ : Int.gcd s n₂ = 1)
    (ht₁ : Int.gcd t n₁ = 1) (hst : Int.gcd s t = 1) : PrimitiveDir :=
  ⟨n₁ * s, n₂ * t, splitting_primitivity hn hs₂ ht₁ hst⟩

theorem splittingDir_def {n₁ n₂ s t : ℤ} (hn : Int.gcd n₁ n₂ = 1)
    (hs₂ : Int.gcd s n₂ = 1) (ht₁ : Int.gcd t n₁ = 1) (hst : Int.gcd s t = 1) :
    splittingDir hn hs₂ ht₁ hst =
      ⟨n₁ * s, n₂ * t, splitting_primitivity hn hs₂ ht₁ hst⟩ := by rfl

@[simp]
theorem splittingDir_p {n₁ n₂ s t : ℤ} (hn : Int.gcd n₁ n₂ = 1)
    (hs₂ : Int.gcd s n₂ = 1) (ht₁ : Int.gcd t n₁ = 1) (hst : Int.gcd s t = 1) :
    (splittingDir hn hs₂ ht₁ hst).p = n₁ * s := by rfl

@[simp]
theorem splittingDir_q {n₁ n₂ s t : ℤ} (hn : Int.gcd n₁ n₂ = 1)
    (hs₂ : Int.gcd s n₂ = 1) (ht₁ : Int.gcd t n₁ = 1) (hst : Int.gcd s t = 1) :
    (splittingDir hn hs₂ ht₁ hst).q = n₂ * t := by rfl

/-- Each sub-coset `R_{u₀, w₀}` is itself a rank-2 coset
`R(n₁ * |s|, n₂ * |t|, x₀ + n₁ * u₀, y₀ + n₂ * w₀)` (`lem:splitting-coset`). -/
theorem subCoset_eq_rank2Coset (n₁ n₂ x₀ y₀ s t u₀ w₀ : ℤ) :
    subCoset n₁ n₂ x₀ y₀ s t u₀ w₀ =
      rank2Coset (n₁ * |s|) (n₂ * |t|) (x₀ + n₁ * u₀) (y₀ + n₂ * w₀) := by
  ext z
  simp only [mem_subCoset_iff, mem_rank2Coset_iff, Int.modEq_iff_dvd, Int.natCast_natAbs]
  constructor
  · rintro ⟨u, w, hx, hy, hu, hw⟩
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hw
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · calc x₀ + n₁ * u₀ - z.1 = n₁ * (u₀ - u) := by rw [hx]; ring
        _ = n₁ * |s| * a := by rw [ha]; ring
    · calc y₀ + n₂ * w₀ - z.2 = n₂ * (w₀ - w) := by rw [hy]; ring
        _ = n₂ * |t| * b := by rw [hb]; ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨u₀ - |s| * a, w₀ - |t| * b, ?_, ?_, ⟨a, by ring⟩, ⟨b, by ring⟩⟩
    · calc z.1 = (x₀ + n₁ * u₀) - (x₀ + n₁ * u₀ - z.1) := by ring
        _ = (x₀ + n₁ * u₀) - n₁ * |s| * a := by rw [ha]
        _ = x₀ + n₁ * (u₀ - |s| * a) := by ring
    · calc z.2 = (y₀ + n₂ * w₀) - (y₀ + n₂ * w₀ - z.2) := by ring
        _ = (y₀ + n₂ * w₀) - n₂ * |t| * b := by rw [hb]
        _ = y₀ + n₂ * (w₀ - |t| * b) := by ring

/-- Every sub-coset `R_{u₀, w₀}` is contained in the ambient rank-2 coset
`R(n₁, n₂, x₀, y₀)` (`eq:Rsub-def`). -/
theorem subCoset_subset_rank2Coset (n₁ n₂ x₀ y₀ s t u₀ w₀ : ℤ) :
    subCoset n₁ n₂ x₀ y₀ s t u₀ w₀ ⊆ rank2Coset n₁ n₂ x₀ y₀ := by
  intro z hz
  rw [mem_subCoset_iff] at hz
  rw [mem_rank2Coset_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  obtain ⟨u, w, hx, hy, -, -⟩ := hz
  exact ⟨⟨-u, by linarith⟩, ⟨-w, by linarith⟩⟩

/-- **Splitting coset identity (`lem:splitting-coset`, `eq:splitting-coset-conclusion`)**:
under `0 < n₁`, `0 < n₂`, and `(H)`, the union of parallel lattice lines
`ℓ_{(P,Q), c₀ + P * Q * k}` (`k ∈ ℤ`) with `P = n₁ * s`, `Q = n₂ * t`, and
`c₀ = Q * (x₀ + n₁ * u₀) - P * (y₀ + n₂ * w₀)` equals `subCoset n₁ n₂ x₀ y₀ s t u₀ w₀`
(holding in fact even without `s ≠ 0` or `t ≠ 0`). -/
theorem splitting_coset_eq {n₁ n₂ s t : ℤ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : Int.gcd n₁ n₂ = 1) (hs₂ : Int.gcd s n₂ = 1)
    (ht₁ : Int.gcd t n₁ = 1) (hst : Int.gcd s t = 1) (x₀ y₀ u₀ w₀ : ℤ) :
    (⋃ k : ℤ,
      (LatticeLine.mk (splittingDir hn hs₂ ht₁ hst)
        (((n₂ * t) * (x₀ + n₁ * u₀) - (n₁ * s) * (y₀ + n₂ * w₀)) +
          (n₁ * s) * (n₂ * t) * k)).lineSet) =
      subCoset n₁ n₂ x₀ y₀ s t u₀ w₀ := by
  rw [splittingDir_def, coset_union_latticeLines (splitting_primitivity hn hs₂ ht₁ hst)
    (x₀ + n₁ * u₀) (y₀ + n₂ * w₀), subCoset_eq_rank2Coset]
  ext z
  rw [mem_rank2Coset_iff]
  simp only [Set.mem_ofPred_eq, Int.ModEq, Int.natCast_natAbs, abs_mul, abs_of_pos hn₁,
    abs_of_pos hn₂]

/-! ### Worked example (`ex:splitting-worked`) -/

/-- Verification of the worked splitting example (`ex:splitting-worked`) for `n₁ = 2`, `n₂ = 3`,
`x₀ = y₀ = 1`, `s = 2`, `t = 3`, `(u₀, w₀) = (1, 2)`, and `(P, Q) = (4, 9)`. -/
theorem splitting_worked_example :
    let d : PrimitiveDir := ⟨4, 9, by decide⟩
    let c₀ : ℤ := 9 * (1 + 2 * 1) - 4 * (1 + 3 * 2)
    (Int.gcd 2 3 = 1 ∧ Int.gcd 3 2 = 1 ∧ Int.gcd 2 3 = 1) ∧
    (2 * 2 = (4 : ℤ) ∧ 3 * 3 = (9 : ℤ) ∧ Int.gcd 4 9 = 1) ∧
    (c₀ = -1 ∧ 4 * 9 = (36 : ℤ)) ∧
    ((3, 7) ∈ subCoset 2 3 1 1 2 3 1 2 ∧
      (3, 7) ∈ (LatticeLine.mk d (-1)).lineSet ∧ dirHom d (3, 7) = c₀ + 36 * 0) ∧
    ((7, 7) ∈ subCoset 2 3 1 1 2 3 1 2 ∧
      (7, 7) ∈ (LatticeLine.mk d 35).lineSet ∧ dirHom d (7, 7) = c₀ + 36 * 1) ∧
    ((3, 16) ∈ subCoset 2 3 1 1 2 3 1 2 ∧
      (3, 16) ∈ (LatticeLine.mk d (-37)).lineSet ∧ dirHom d (3, 16) = c₀ + 36 * (-1)) ∧
    subCoset 2 3 1 1 2 3 1 2 = rank2Coset 4 9 3 7 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [mem_subCoset_iff]
      exact ⟨1, 2, rfl, rfl, Int.ModEq.refl _, Int.ModEq.refl _⟩
    · rw [LatticeLine.mem_lineSet_iff]
      norm_num
    · rw [dirHom_apply]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [mem_subCoset_iff]
      exact ⟨3, 2, rfl, rfl, by decide, Int.ModEq.refl _⟩
    · rw [LatticeLine.mem_lineSet_iff]
      norm_num
    · rw [dirHom_apply]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [mem_subCoset_iff]
      exact ⟨1, 5, rfl, rfl, Int.ModEq.refl _, by decide⟩
    · rw [LatticeLine.mem_lineSet_iff]
      norm_num
    · rw [dirHom_apply]
      norm_num
  · rw [subCoset_eq_rank2Coset]
    norm_num

/-! ### Splitting: partition (`lem:splitting-partition`) -/

/-- Distinct residue pairs in `residueBox s t` yield disjoint sub-cosets
(`lem:splitting-partition`). -/
theorem subCoset_disjoint_of_ne {n₁ n₂ s t : ℤ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (x₀ y₀ : ℤ) {p₁ p₂ : ℤ × ℤ}
    (hp₁ : p₁ ∈ residueBox s t) (hp₂ : p₂ ∈ residueBox s t) (hne : p₁ ≠ p₂) :
    Disjoint (subCoset n₁ n₂ x₀ y₀ s t p₁.1 p₁.2) (subCoset n₁ n₂ x₀ y₀ s t p₂.1 p₂.2) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_subCoset_iff] at hz₁ hz₂
  obtain ⟨u₁, w₁, hx₁, hy₁, hu₁, hw₁⟩ := hz₁
  obtain ⟨u₂, w₂, hx₂, hy₂, hu₂, hw₂⟩ := hz₂
  have hu_eq : u₁ = u₂ := mul_left_cancel₀ hn₁.ne' (by linarith)
  have hw_eq : w₁ = w₂ := mul_left_cancel₀ hn₂.ne' (by linarith)
  subst hu_eq
  subst hw_eq
  have hmod₁ : p₁.1 ≡ p₂.1 [ZMOD Int.natAbs s] := hu₁.symm.trans hu₂
  have hmod₂ : p₁.2 ≡ p₂.2 [ZMOD Int.natAbs t] := hw₁.symm.trans hw₂
  rw [mem_residueBox_iff] at hp₁ hp₂
  rw [Int.ModEq, Int.natCast_natAbs, Int.emod_eq_of_lt hp₁.1.1 hp₁.1.2,
    Int.emod_eq_of_lt hp₂.1.1 hp₂.1.2] at hmod₁
  rw [Int.ModEq, Int.natCast_natAbs, Int.emod_eq_of_lt hp₁.2.1 hp₁.2.2,
    Int.emod_eq_of_lt hp₂.2.1 hp₂.2.2] at hmod₂
  exact hne (Prod.ext hmod₁ hmod₂)

/-- **Splitting partition (`lem:splitting-partition`, `eq:splitting-partition-conclusion`)**:
`rank2Coset n₁ n₂ x₀ y₀` equals the union of the sub-cosets `subCoset n₁ n₂ x₀ y₀ s t p.1 p.2`
over `p ∈ residueBox s t`. -/
theorem splitting_partition_eq_iUnion {n₁ n₂ s t : ℤ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hs : s ≠ 0) (ht : t ≠ 0) (x₀ y₀ : ℤ) :
    (⋃ p ∈ residueBox s t, subCoset n₁ n₂ x₀ y₀ s t p.1 p.2) = rank2Coset n₁ n₂ x₀ y₀ := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, -, hz⟩
    exact subCoset_subset_rank2Coset n₁ n₂ x₀ y₀ s t p.1 p.2 hz
  · intro hz
    obtain ⟨⟨u, w⟩, ⟨hx, hy⟩, -⟩ := existsUnique_internalCoords hn₁ hn₂ hz
    refine ⟨(u % |s|, w % |t|), ?_, ?_⟩
    · rw [mem_residueBox_iff]
      have hs_pos : 0 < |s| := abs_pos.mpr hs
      have ht_pos : 0 < |t| := abs_pos.mpr ht
      exact ⟨⟨Int.emod_nonneg u hs_pos.ne', Int.emod_lt_of_pos u hs_pos⟩,
        ⟨Int.emod_nonneg w ht_pos.ne', Int.emod_lt_of_pos w ht_pos⟩⟩
    · rw [mem_subCoset_iff]
      refine ⟨u, w, hx, hy, ?_, ?_⟩
      · rw [Int.ModEq, Int.natCast_natAbs, Int.emod_emod]
      · rw [Int.ModEq, Int.natCast_natAbs, Int.emod_emod]

/-- Every point of `rank2Coset n₁ n₂ x₀ y₀` belongs to `subCoset n₁ n₂ x₀ y₀ s t p.1 p.2` for
a unique `p ∈ residueBox s t` (`lem:splitting-partition`). -/
theorem splitting_partition_unique {n₁ n₂ s t : ℤ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hs : s ≠ 0) (ht : t ≠ 0) (x₀ y₀ : ℤ) :
    ∀ z ∈ rank2Coset n₁ n₂ x₀ y₀,
      ∃! p : ℤ × ℤ, p ∈ residueBox s t ∧ z ∈ subCoset n₁ n₂ x₀ y₀ s t p.1 p.2 := by
  intro z hz
  rw [← splitting_partition_eq_iUnion hn₁ hn₂ hs ht x₀ y₀] at hz
  simp only [Set.mem_iUnion, exists_prop] at hz
  obtain ⟨p, hp, hzp⟩ := hz
  refine ⟨p, ⟨hp, hzp⟩, ?_⟩
  rintro q ⟨hq, hzq⟩
  by_contra hne
  exact Set.disjoint_left.mp
    (subCoset_disjoint_of_ne hn₁ hn₂ x₀ y₀ hq hp hne) hzq hzp

/-- The fundamental residue box `[0, |s|) × [0, |t|)` has cardinality `|s| * |t|`
(`lem:splitting-partition`). -/
theorem card_residueBox (s t : ℤ) :
    (residueBox s t).card = Int.natAbs s * Int.natAbs t := by
  rw [residueBox_def, Finset.card_product, Int.card_Ico, Int.card_Ico]
  simp only [sub_zero, ← Int.natCast_natAbs, Int.toNat_natCast]

/-- When `2 ≤ |s|` and `2 ≤ |t|`, `residueBox s t` contains at least `4` residue pairs. -/
theorem four_le_card_residueBox {s t : ℤ} (hs : 2 ≤ |s|) (ht : 2 ≤ |t|) :
    4 ≤ (residueBox s t).card := by
  rw [card_residueBox]
  rw [← Int.natCast_natAbs] at hs ht
  have hs_nat : 2 ≤ Int.natAbs s := Int.ofNat_le.mp hs
  have ht_nat : 2 ≤ Int.natAbs t := Int.ofNat_le.mp ht
  exact Nat.mul_le_mul hs_nat ht_nat

/-- The proof prose of `lem:splitting-partition` (`L540-544`) writes `u = s ⌊u/s⌋ + u₀` with
`0 ≤ u₀ < |s|`. At `s = -2`, `u = 1`, this gives `u₀ = -1 < 0`, violating `0 ≤ u₀ < |s|`, while
Euclidean remainder modulo `|s|` produces a valid residue in `[0, |s|)`. -/
theorem splitting_partition_floor_counterexample :
    let s : ℤ := -2
    let u : ℤ := 1
    let u₀ : ℤ := u - s * ⌊(u : ℝ) / (s : ℝ)⌋
    u₀ = -1 ∧ u₀ < 0 ∧ ¬ (0 ≤ u₀ ∧ u₀ < |s|) ∧
    (0 ≤ u % |s| ∧ u % |s| < |s| ∧ u ≡ u % |s| [ZMOD Int.natAbs s]) := by
  intro s u u₀
  have hfloor : ⌊((1 : ℤ) : ℝ) / ((-2 : ℤ) : ℝ)⌋ = -1 := by
    rw [Int.floor_eq_iff]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [u₀, u, s]
    rw [hfloor]
    norm_num
  · dsimp only [u₀, u, s]
    rw [hfloor]
    norm_num
  · dsimp only [u₀, u, s]
    rw [hfloor]
    norm_num
  · refine ⟨by decide, by decide, ?_⟩
    rw [Int.ModEq, Int.natCast_natAbs, Int.emod_emod]

end Papers.arxiv_2608_22550
